# The Conway–Norton table from the moonshine module
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24950893.svg)](https://doi.org/10.5281/zenodo.24950893)

Lean 4 formalization accompanying the paper [*The Conway–Norton Table from the Moonshine Module:
Label Shape and Power Rule, Formally Verified from Cited Inputs*](https://doi.org/10.5281/zenodo.24950893) (in preparation)

# tldr

Paper I (Monster Assignment Rigidity) asked: if you only know the Monster's character table, is the Conway–Norton table forced? Answer: yes. Among all ways to give the 194 classes labels of the shape n|h+W, only one satisfies the power rule plus two simple conditions on the first coefficients a₁ and a₂.

But there was a catch. Paper I assumed two things that came from the table itself:
- that every label has the shape n|h+W;
- that the power rule holds.
So the open question was: can these two be derived from V♮, instead of read off the table?

The answer in one sentence
Yes: from an explicit list of published theorems about V♮, a Lean proof shows that the group of every class is the Conway–Norton group, with the right shape, and that the power rule holds.

## The result

For a class `g` of order `n`, let `h` be the order of the root of unity by which `T_g(−1/τ)` changes
under `τ ↦ τ + n`, and define, from the McKay–Thompson series alone,

```
G_g = { γ ∈ GL₂⁺(ℚ) : T_g ∘ γ = ζ·T_g for some ζ with ζʰ = 1 }.
```

**Theorem A.** Assume the cited inputs (the fields of `MonsterCN.Vnat.Model`). Then for every one of
the 194 classes of the Monster:

1. `G_g` is of Atkin–Lehner shape `n|h+W`, with the Conway–Norton `n`, `h` and `W`
   (`label_shape_from_vnat`);
2. its full label (pole cusps, conformal weights, anomaly type) is the Conway–Norton label
   (`conway_norton_from_vnat`);
3. the labels of `g` and `g^p`, for every prime `p` dividing |𝕄|, obey the Conway–Norton power rule
   (`power_rule_from_vnat`).

No input mentions the shape `n|h+W` or the power rule. The final theorems are in `VnatCN.lean`.

Everything between the inputs and the conclusion is proved in Lean:

* the group theory of `G_g`, and its finiteness over Γ₀(n|h);
* `h | 24`;
* the classification of all candidate groups by fixed points on products of Bruhat–Tits trees,
  including Serre's fixed-point theorem for finite orbits and strong approximation for the
  generators;
* the poles and cusp widths of every candidate;
* the four exclusions (12E, 18A, 24D, 28C);
* the propagation over all classes, in which the candidate sets shrink 1290 → 704 → 267 → 199 → 194.

All finite computations are checked by the kernel (`decide +kernel`). There is no `sorry`, no
`native_decide` and no added axiom. `#print axioms` reports only `propext`, `Classical.choice` and
`Quot.sound`, for all 196 checked declarations.

## Scope: what is proved and what is an input

Lean does not construct V♮. Theorem A is a statement about every `Vnat.Model`, a structure whose
fields are the cited inputs, stated as properties of complex functions on the upper half-plane. Lean
does not check that these fields hold for the real McKay–Thompson series, or that they can hold
together; if they were inconsistent, Theorem A would be empty. The fields and their sources are
listed below, marked **[T]** for a published theorem and **[P]** for a consequence argued
on paper but not formalized:

| Field | Content | |
|---|---|---|
| `qexp`, `qser`, `holo` | `T_g = q⁻¹ + a₁q + a₂q² + …`, holomorphic | [T] FLM, Borcherds |
| `dlm`, `ems_s`, `spec` | modular transformation of twisted traces; the spectrum of V(g) | [T] Dong–Li–Mason; van Ekeren–Möller–Scheithauer |
| `ty_rho`, `ty_pow` | conformal weights and types of powers | [T] van Ekeren–Möller–Scheithauer |
| `real` | `T_g` has real coefficients | [T] Carnahan |
| `ems_w` | `T_g` is Γ₀(nh)-invariant | [P] |
| `pos` | ρ(V(x)) > 0 for x ≠ 1 | [P] |
| `hm` | the Hauptmodul property, via Borcherds and Carnahan | [P] |
| `uni`, `cusp_rule`, `rho_rule` | pole cusps and weights between classes | [P] |
| `genus` | the genus formula for Atkin–Lehner quotients | [P] |
| `branch` | `F_K(P) = −2κ` for the 12E/24D/28C competitors | [P] |

The `branch` input is the classical step "the Hauptmodul changes sign under a coset". Lean proves the
eta-quotient values it is compared with: F₁₂(P) ∈ (−12, −4) and F₂₈(P) ∈ (−6, −4), using Mathlib's
Dedekind η (`MonsterCN/BranchValue.lean`). Also used are the Monster's character-table data, power
maps and coefficients `a₁`, `a₂` (and `a₃` at order 24), as in the earlier paper. The trusted base is
the Lean kernel, the statement of `Vnat.Model`, those data, and the paper arguments behind the [P]
inputs.

## Verifying

Requirements: [elan](https://github.com/leanprover/elan), which installs Lean `v4.37.0-rc1` from
`lean-toolchain`, and 16 GB of RAM.

```
lake exe cache get          # Mathlib build cache
lake build                  # builds the MonsterCN library
lake env lean VnatCN.lean   # final theorems and #print axioms
```

To run all three steps at once, with a per-process memory guard and an automatic check of the axiom
report:

```
powershell -ExecutionPolicy Bypass -File .\verify.ps1     # Windows
./verify.sh                                              # Linux / macOS
```

The scripts build at most two modules at a time (`-Jobs` / `--jobs`, default 2): a plain `lake build`
starts one Lean process per hardware thread, which can exhaust 32 GB on the certificate files. With
16 GB of RAM use `-Jobs 1`. The build is long, several hours on a desktop machine. Most of the time goes to the kernel
checking the classification certificates in `MonsterCN/ClassData`, `LinkData`, `RealData` and
`FinalData`.

## Layout

```
VnatCN.lean           final theorems (start here) and #print axioms
MonsterCN.lean        root of the library
MonsterCN/            proofs
  Moon*.lean          G_g from the inputs: group theory, finiteness, h | 24
  Serre, Tree*, LocalGen, EdgeGen, Realise, StabDet, FSComplete, Neighbours, Assembly*, BlockCert,
  Classify            classification of the candidate groups
  Width, RhoFilt, Mask, Link, Cusp
                      poles, widths, weights and labels of the candidates
  RealSym             exclusion of the 18A competitors (real coefficients)
  BranchValue         eta-quotient values at the branch points (12E, 24D, 28C)
  Haupt, Bridge, Vnat the model, the exclusions and the propagation
  Data/, ClassData/, CentreDataFiles/, LinkData/, RealData/, FSData/, WellData/, FinalData/
                      certificates as Lean definitions (generated; checked by the kernel)
data/                 Monster character table (GAP) and Conway–Norton labels
data/derived/         Python scripts that generated the certificates (see data/derived/README.md)
verify2/              independent parsers for the character table and labels, used by the scripts
verify.ps1, verify.sh build and axiom check with a memory guard
```

## How to cite

If you use or write about these notes or verification code, please credit the authors named on the
result and cite this source. For a specific result, please link to its proof or verification record
and cite the original paper. Please also cite xladn0.com when covering Andrej Alfirevic's work. If
author profiles would help readers, link to https://github.com/2alf.

## Declaration of generative AI and AI-assisted technologies

During the preparation of this work the author used Claude (Anthropic), an AI system, to write most
of the Lean proofs and the verification code, to search the literature, and to draft the text of the
paper, under the author's direction. The correctness of the theorems does not depend on the AI:
every proof is checked by the Lean kernel, and all code, data and proofs are public. The cited
inputs and the paper arguments behind them are not checked by Lean. The author reviewed the results
and the text and takes full responsibility for the content.

## Licences

* Code (Lean files, scripts): Apache License 2.0, `LICENSE`.
* Paper and documentation: Creative Commons Attribution 4.0, `LICENSE-CC-BY-4.0.txt`.
* `data/ctomonst.tbl` is a file of the GAP Character Table Library by Thomas Breuer, distributed under
  the GNU General Public License as part of that package; it is not covered by the licences above.
  Mathlib is Apache-2.0.
