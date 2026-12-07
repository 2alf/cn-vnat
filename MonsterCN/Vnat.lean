import MonsterCN.Moon6
import MonsterCN.Mask
import MonsterCN.Width
import MonsterCN.ALGroup
import MonsterCN.Haupt
import MonsterCN.RhoFilt
import MonsterCN.RealSym
import MonsterCN.BranchValue
import MonsterCN.Link
import MonsterCN.Derived3
import MonsterCN.Bridge

/-!
# From the moonshine module to the Conway–Norton table: the end-to-end theorem (paper II)

For every Monster class `c` the moonshine group `G_g = Moon.Gg f h` is **defined** from the
McKay–Thompson series `f = T_g`. The cited inputs `Moon.Inputs` give `MHyp` (`Moon.mhyp_of_inputs`),
hence the classification (`NnHh.classifyVnat`): the orbit of the base point under
`G' = D G_g D⁻¹` is a listed block `J` at a listed centre `d`. A `Block` records this block
together with its kernel-checked link certificate (`Link.linkCentre`, `LinkData`).

`Model` lists everything that is still cited, in three groups:

* **(V♮)** `inputs` — the analytic form of the theorems of Dong–Li–Mason, van Ekeren–Möller–
  Scheithauer, Borcherds and Carnahan (`Moon.Inputs`); `qser` — `T_g = q⁻¹ + a₁q + a₂q² + O(q³)` with
  `a_m = tr(g | V♮_{m+1})` the Conway–Norton coefficients (`coeff`); `ty_rho`, `ty_pow` — EMS
  Prop. 5.12 (the anomaly type of `g` is compatible with the conformal weights `ρ_k` of the twisted
  modules, and restricts / changes generator along `g ↦ g^p`); `cusp_rule` — DLM: at the cusp `1/k`,
  `T_g` is a multiple of a trace on `V(g^k)`, so it has a pole there iff `T_{g^k}` has one at `1/1`,
  with the same `ρ`; `holo` — `T_g` is holomorphic on the upper half plane; `rho_rule` — the
  conformal weight of `V(g^k)` at a pole cusp `1/k` is `ρ_k = 1 − 1/(h w_k)`, `w_k` the width of
  `G_g` at `1/k` (`Width.widthOf`); `real` — `T_g` has real `q`-coefficients (the traces are
  rational), i.e. `T_g(−z̄) = conj T_g(z)`.
* **(geometry of the block; classical, paper steps 10, 13)** `uni` — DLM: the pole status of the cusp
  `a/k` depends only on `k` (`T_g ∘ A` is a multiple of a trace on `V(g^k)`); `genus` — `X(G_g)` has
  genus zero (Hauptmodul), checked by the Atkin–Lehner genus formula
  when `J` is an Atkin–Lehner block.
* **(exclusions; classical)** `branch` — the branch-value bridge: if the block of `G_g` is
  `⟨Γ₀(m), T^{1/2}W_e⟩` (`Link.exclOK`), then `T_g` changes sign under `K ∖ G_g`, so it vanishes at the
  elliptic fixed point `P` and `T_g² = F_K + 2a₁` gives `F_K(P) = −2κ` (`κ = a₁`, resp. `a₁² + 2a₃`
  for the `h = 2` case `24|2`), with `F_K` the eta-quotient Hauptmodul of `K = ⟨G_g, T^{1/2}⟩`
  (`BranchValue.F12`, `BranchValue.F28`).

**Derived, not cited** (`Moon6`): the anomaly type `ty c = tyOf n h t ∈ [0, n)` is *defined* from `t`
and has order `h` (`Moon.tyOf_order`); the vanishing rule `a_m = 0` unless `h ∣ m + 1` is proved from
`T^{t/h} ∈ G_g` and the `q`-expansion (`Moon.van_of`); the pole cusps `poles c` are *defined*
analytically (`PoleQ`: `T_g` unbounded at `A∞`, `A ∈ SL₂(ℤ)` with first column `(1, k)`), and
`Moon.cusp_lemma` proves that `T_g` has a pole at `A∞` iff `A∞ ∈ G_g·∞`; **`Model.cusps`** proves that
the pole cusps computed by the link certificate (the bit mask of `Link.linkJ`) are exactly these
(`Mask.polesOf_maskJ`: ray description of `G'·∞`, base fibre, `Γ₀(n/h) ⊆ G'`, conjugation by
`diag(h, 1)`). **`Model.widths`** proves that the certificate's `ρ` list (`Link.rhoList`) is the
cited width rule: every width witness accepted by `Link.wOK` is the width of `G_g` at `1/k`
(`Width.width_of_wOK`, via the block–subgroup correspondence `Width.inX_iff`); the positivity and
lattice conditions on `ρ_k` are proved from `Moon.Inputs` (`Width.filt_of_width`). **`Model.excl`** proves
that no block is `⟨Γ₀(m), T^{1/2}W_e⟩`: the values `F_K(P) ∈ (−12, −4)` resp. `(−6, −4)` are proved
from Mathlib's Dedekind `η` (`BranchValue.F12_bounds`, `F28_bounds`) and no class of order 12, 24
or 28 has `−2κ` in these intervals (kernel). **`Model.galois`**
proves that no block carries a Galois witness: real coefficients make `G_g` stable under
`ε = diag(−1, 1)` (`RealSym.eps_mem`), and the kernel shows (`RealSym.epsCentre`) that for the
witnessed blocks (the `T^{1/3}`-conjugates of `18+2`) `x ∈ G'` but `εxε ∉ G'`. **`Model.coh`**
(coherence, `h = 1`, Atkin–Lehner blocks) is proved: equal labels give equal groups
(`ALGroup.al_mem`, `ALGroup.al_quot`), and two normalised Hauptmoduln of the same group have the
same `a₁` (`Moon.a1_unique`: their difference is a weight-0 modular form for `Γ₀(n)`, constant by
Mathlib's `ModularForm.eq_const_of_weight_zero`).

No hypothesis mentions the shape `n|h+W` of a label or the Conway–Norton power rule: the label of a
class is whatever group the classification returns. **`cn_of_model`** proves that these inputs force
the Conway–Norton label of every class; **`shape_of_model`** that every `G_g` is of Atkin–Lehner shape
`n|h+W` with the Conway–Norton `h` and `W`; **`powerRule_of_model`** that the labels obey the
Conway–Norton power rule.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace MonsterCN.Vnat

open MonsterCN MonsterCN.Tree MonsterCN.Classify MonsterCN.GZ MonsterCN.Derived MonsterCN.D2Data
  MonsterCN.Derived2 MonsterCN.Link MonsterCN.Assembly MonsterCN.TreeSpec

/-- A classified block of `G` (paper step 10): a centre `d` with its link certificate and the index
`b` of the block `J = d.L[b]` hit by `G' = D G D⁻¹`. -/
structure Block (n h : ℕ) (G : Set M2) where
  d : CD
  al : List (ℕ × Mat × ℕ)
  gws : List (Option GW)
  rss : List (List (ℕ × ℕ))
  b : ℕ
  link : linkCentre n h d al gws rss = true
  hb : b < d.L.length
  hit : ∀ o < d.O.length, ((∃ g ∈ conjD h G, Hit d g o) ↔ o ∈ d.L.getD b [])
  hall : ∀ g ∈ conjD h G, ∃ o < d.O.length, Hit d g o
  good : Good d
  sp : SPrime d
  bok : baseOK n h d = true
  hSm : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ n / h → ℓ ∈ d.S
  hB : chkB d = true
  hSn : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ n → ℓ ∈ d.S
  alok : chkAL (n / h) d al = true
  heps : RealSym.epsCentre d gws = true

namespace Block

variable {n h : ℕ} {G : Set M2} (B : Block n h G)

/-- the block `J` -/
def J : List ℕ := B.d.L.getD B.b []
def kps : List ℕ := B.d.S.map fun p => vpN p (n / h + 1) (n / h)
def base : List (V × V) := (List.range B.d.S.length).map fun j => B.d.base.getD j (dV, dV)
def pairs : List (List (V × V)) :=
  (pick B.d.O 0 B.J).map fun t =>
    (List.range B.d.S.length).map fun j => (B.d.loc.getD j []).getD (t.getD j 0) (dV, dV)
/-- the cusps some point of `J` points to (bit mask over `cuspList n`) -/
def mask : ℕ :=
  B.pairs.foldl (fun acc pt => acc ||| ptMask B.d.S B.kps h (cuspList n) (2 ^ (cuspList n).length - 1) pt) 0
/-- `J` consists of Atkin–Lehner images `W_e b₀` -/
def isAL : Bool := B.J.all fun o => B.al.any fun w => w.2.2 == o
def W : List ℕ := if B.isAL then (B.al.filter fun w => B.J.contains w.2.2).map Prod.fst else []
def gw : Option GW := B.gws.getD B.b none
def rs : List (ℕ × ℕ) := B.rss.getD B.b []

/-- The label of the block's group, given its pole cusps `P` and twisted weights `R`. -/
def lab (P : List ℕ) (R : List (ℕ × ℕ × ℕ)) : DLab := ⟨n, h, B.W, !B.isAL, P, R, typesOf n h R⟩

theorem linkJ_eq : linkJ n h B.d B.al B.gw B.rs B.J = true := by
  have hl := B.link
  unfold linkCentre at hl
  rw [Bool.and_eq_true, List.all_eq_true] at hl
  exact hl.2 B.b (List.mem_range.mpr B.hb)

theorem sorted_len : sortedLt B.J = true ∧ (pick B.d.O 0 B.J).length = B.J.length := by
  have hl := B.linkJ_eq
  unfold linkJ at hl
  simp only [Bool.and_eq_true, beq_iff_eq] at hl
  exact hl.1

/-- **The label of the classified block lies in the MAR-19 universe**, unless a cited filter
removes it (`Link.linkJ`, kernel-checked for every listed block). -/
theorem lab_mem {P : List ℕ} {R : List (ℕ × ℕ × ℕ)}
    (hgw : ∀ w, B.gw = some w → galOK n h B.d.S B.base B.pairs w = false)
    (hx : exclOK n h B.d.S B.base B.pairs B.J = false)
    (hP : polesOf n (cuspList n) B.mask = some P)
    (hg : B.isAL = true → genusZero (n / h) B.W = true)
    (hR : rhoList n h B.d.S B.base B.pairs B.rs P ≠ .bad →
      rhoList n h B.d.S B.base B.pairs B.rs P = .ok R)
    (ht : typesOf n h R ≠ []) :
    B.lab P R ∈ univ := by
  have hR : rhoList n h B.d.S B.base B.pairs B.rs P = .ok R := by
    apply hR
    intro hbad
    have hl := B.linkJ_eq
    unfold linkJ at hl
    simp only [Bool.and_eq_true] at hl
    obtain ⟨-, hm⟩ := hl
    simp only [base, pairs] at hx hbad
    simp only [mask, pairs, kps] at hP
    cases hgw' : B.gw with
    | some w =>
      rw [hgw'] at hm
      have := hgw w hgw'
      simp only [base, pairs] at this
      simp only [this] at hm
      exact absurd hm (by simp)
    | none =>
      rw [hgw'] at hm
      by_cases hal : B.isAL = true
      · have hg' := hg hal
        simp only [isAL] at hal
        simp only [W, isAL, hal, ite_true] at hg'
        simp only [hx, hP, hal, hbad, Bool.false_eq_true, ite_false, Bool.not_true,
          Bool.false_or] at hm
        all_goals (simp at hm hg' <;> simp_all)
      · have hal' : (B.J.all fun o => B.al.any fun w => w.2.2 == o) = false := by
          simpa [isAL] using hal
        simp only [hx, hP, hal', hbad, Bool.false_eq_true, ite_false, false_and,
          Bool.false_or] at hm
        all_goals simp at hm
  have hl := B.linkJ_eq
  unfold linkJ at hl
  simp only [Bool.and_eq_true] at hl
  obtain ⟨-, hm⟩ := hl
  have ht' : (typesOf n h R).isEmpty = false := by
    cases hts : typesOf n h R with
    | nil => exact absurd hts ht
    | cons _ _ => rfl
  simp only [base, pairs] at hx hR
  simp only [mask, pairs, kps] at hP
  cases hgw' : B.gw with
  | some w =>
    rw [hgw'] at hm
    have := hgw w hgw'
    simp only [base, pairs] at this
    simp only [this] at hm
    exact absurd hm (by simp)
  | none =>
    rw [hgw'] at hm
    by_cases hal : B.isAL = true
    · have hg' := hg hal
      simp only [isAL] at hal
      simp only [W, isAL, hal, ite_true] at hg'
      simp only [hx, hP, hal, hR, ht', Bool.false_eq_true, ite_false, Bool.not_true,
        Bool.false_or] at hm
      simp at hm hg'
      rcases hm with hm | hm
      · simp [hg'] at hm
      · simpa [lab, W, isAL, hal] using hm
    · have hal' : (B.J.all fun o => B.al.any fun w => w.2.2 == o) = false := by
        simpa [isAL] using hal
      simp only [hx, hP, hal', hR, ht', Bool.false_eq_true, ite_false, false_and,
        Bool.false_or, List.contains_iff_mem] at hm
      simpa [lab, W, isAL, hal'] using hm

end Block

/-- **The pole cusps** `1/k` (`k ∣ n`) of `f`, defined analytically (`Mask.PoleQ`: `f` is
unbounded at `A∞`, `A ∈ SL₂(ℤ)` with first column `(1, k)`). -/
noncomputable def polesF (f : ℂ → ℂ) (n : ℕ) : List ℕ :=
  (divisorsN n).filter fun (k : ℕ) => @decide (Mask.PoleQ f 1 (k : ℤ)) (Classical.propDecidable _)

/-- **The anomaly type** `t₀ ∈ [0, n)` of `g`, defined from `t` (`e(t/h) = e(t₀/n)`). -/
def tyF (n h : ℕ) (t : ℤ) : ℕ := Moon.tyOf n h t

/-- The coefficient `κ` of the branch-value bridge: `a₁`, resp. `a₁² + 2a₃` at order 24 (the
`h = 2` competitor `24|2`, whose `T_g² − 2a₁` is `F(2τ)` with `F = q⁻¹ + (a₁² + 2a₃)q + …`). -/
def kappa (c : ℕ) : ℤ := if ordOf c = 24 then coeff 1 c ^ 2 + 2 * coeff 3 c else coeff 1 c

/-- The branch value `F_K(P)` of the competitor at level `n` (`BranchValue`). -/
noncomputable def FK (n : ℕ) : ℂ := if n = 28 then BranchValue.F28 else BranchValue.F12

/-- **What is cited.** The moonshine-module data of every class `c < 194` and the cited facts about
them (see the module docstring). Nothing here mentions the shape of a label or the power rule. -/
structure Model where
  /-- `h(g)` -/
  H : ℕ → ℕ
  /-- the type `t` with `T_g(−1/τ)` of period `n` up to `e(t/h)` -/
  t : ℕ → ℤ
  /-- `T_g` -/
  f : ℕ → ℂ → ℂ
  /-- the twisted traces `Z(g^c, g^d)` -/
  Ztw : ℕ → ℤ → ℤ → ℂ → ℂ
  /-- the conformal weights `ρ(V(g^k)) = num/den` at the pole cusps `k < n` -/
  rho : ℕ → List (ℕ × ℕ × ℕ)
  inputs : ∀ c < 194, Moon.Inputs (ordOf c) (H c) (t c) (f c) (Ztw c)
  /-- the `q`-expansion of `T_g` to order `q²`: its coefficients are the traces of `g` on `V♮` -/
  qser : ∀ c < 194, Moon.QExp2 (f c) (coeff 1 c) (coeff 2 c)
  /-- `T_g` is holomorphic on the upper half plane -/
  holo : ∀ c < 194, DifferentiableOn ℂ (f c) {z | 0 < z.im}
  /-- `T_g` has real `q`-coefficients (the traces of `g` on `V♮` are rational) -/
  real : ∀ c < 194, RealSym.IsReal (f c)
  /-- the branch-value bridge (classical): if the block is `⟨Γ₀(m), T^{1/2}W_e⟩`, then
  `F_K(P) = −2κ` -/
  branch : ∀ c < 194, ∀ B : Block (ordOf c) (H c) (Moon.Gg (f c) (H c)),
    exclOK (ordOf c) (H c) B.d.S B.base B.pairs B.J = true → FK (ordOf c) = -2 * (kappa c : ℂ)
  /-- DLM: the pole status of the cusp `a/k` of `T_g` depends only on `k` -/
  uni : ∀ c < 194, ∀ k ∈ divisorsN (ordOf c), ∀ a : ℕ, Nat.gcd a k = 1 →
    (Mask.PoleQ (f c) a k ↔ Mask.PoleQ (f c) 1 k)
  genus : ∀ c < 194, ∀ B : Block (ordOf c) (H c) (Moon.Gg (f c) (H c)),
    B.isAL = true → genusZero (ordOf c / H c) B.W = true
  /-- the width–anomaly rule: `ρ_k = 1 − 1/(h w_k)` (reduced) at the pole cusps `k < n` -/
  rho_rule : ∀ c < 194, rho c = ((polesF (f c) (ordOf c)).filter fun k => decide (k < ordOf c)).map
    fun k => (k, Width.rhoN (H c) (Width.widthOf (f c) (H c) k), Width.rhoD (H c) (Width.widthOf (f c) (H c) k))
  ty_rho : ∀ c < 194, ∀ x ∈ rho c, ((x.2.1 : Int) * ordOf c * ordOf c -
    (x.2.2 : Int) * x.1 * x.1 * tyF (ordOf c) (H c) (t c)) % ((x.2.2 * ordOf c * x.1 : Nat) : Int) = 0
  ty_pow : ∀ c < 194, ∀ p ∈ monsterPrimes,
    typeOK (ordOf c) p (tyF (ordOf c) (H c) (t c)) (tyF (ordOf (pw p c)) (H (pw p c)) (t (pw p c))) = true
  cusp_rule : ∀ c < 194, ∀ k ∈ divisorsN (ordOf c), k < ordOf c →
    (k ∈ polesF (f c) (ordOf c) ↔ 1 ∈ polesF (f (powK c k)) (ordOf (powK c k))) ∧
    (k ∈ polesF (f c) (ordOf c) → ((rho c).find? fun r => r.1 == k).map (fun r => r.2) =
      ((rho (powK c k)).find? fun r => r.1 == 1).map (fun r => r.2))

/-- the anomaly type of class `c` -/
abbrev Model.ty (M : Model) (c : ℕ) : ℕ := tyF (ordOf c) (M.H c) (M.t c)
/-- the pole cusps of class `c` -/
noncomputable abbrev Model.poles (M : Model) (c : ℕ) : List ℕ := polesF (M.f c) (ordOf c)

/-- **The certificate's pole cusps are the poles of `T_g`** (`Mask.polesOf_maskJ`). -/
theorem Model.cusps (M : Model) (c : ℕ) (hc : c < 194)
    (B : Block (ordOf c) (M.H c) (Moon.Gg (M.f c) (M.H c))) :
    polesOf (ordOf c) (cuspList (ordOf c)) B.mask = some (polesF (M.f c) (ordOf c)) :=
  Mask.polesOf_maskJ (M.inputs c hc) B.d B.good B.sp B.bok B.hSm B.hall B.J B.hit
    B.sorted_len.1 B.sorted_len.2 (M.uni c hc)

theorem mem_polesF {f : ℂ → ℂ} {n k : ℕ} (hk : k ∈ polesF f n) :
    k ∣ n ∧ 0 < k ∧ Mask.PoleQ f 1 k := by
  unfold polesF divisorsN at hk
  simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq,
    decide_eq_true_eq] at hk
  obtain ⟨⟨-, hk0, hmod⟩, hp⟩ := hk
  exact ⟨Nat.dvd_of_mod_eq_zero hmod, Nat.pos_of_ne_zero hk0, hp⟩

/-- **The certificate's `ρ` list is the width rule** (`Width.width_of_wOK`: every width witness
accepted by the certificate is the width of `G_g` at `1/k`; the positivity and lattice conditions
hold by `Width.filt_of_width`). -/
theorem Model.widths (M : Model) (c : ℕ) (hc : c < 194)
    (B : Block (ordOf c) (M.H c) (Moon.Gg (M.f c) (M.H c))) :
    rhoList (ordOf c) (M.H c) B.d.S B.base B.pairs B.rs (polesF (M.f c) (ordOf c)) ≠ .bad →
    rhoList (ordOf c) (M.H c) B.d.S B.base B.pairs B.rs (polesF (M.f c) (ordOf c)) = .ok (M.rho c) := by
  intro hnb
  rw [M.rho_rule c hc]
  exact Width.rhoList_ok _ _ _ _ _ _ _ _
    (fun k _ _ r hr => Width.widthOf_eq (Width.width_of_wOK (M.inputs c hc) B.good B.sp B.hB B.bok
      B.hSn B.hall B.hit B.sorted_len.1 B.sorted_len.2 k r hr))
    (fun k hk hkn r hr => by
      have hW := Width.width_of_wOK (M.inputs c hc) B.good B.sp B.hB B.bok
        B.hSn B.hall B.hit B.sorted_len.1 B.sorted_len.2 k r hr
      rw [Width.widthOf_eq hW]
      obtain ⟨hkd, hk0, hp⟩ := mem_polesF hk
      exact Width.filt_of_width (M.inputs c hc) hkd hk0 hkn hp hW) hnb

/-- No class of order 12 or 24 has `κ ∈ (2, 6)` (kernel). -/
theorem kappa_ok : ∀ c < 194, ordOf c = 12 ∨ ordOf c = 24 → kappa c ≤ 2 ∨ 6 ≤ kappa c := by
  decide +kernel

theorem exclOK_n {n h : ℕ} {S : List ℕ} {base : List (V × V)} {pairs : List (List (V × V))}
    {J : List ℕ} (hx : exclOK n h S base pairs J = true) : n = 12 ∨ n = 24 ∨ n = 28 := by
  simp only [exclOK, exclX, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true,
    Bool.or_eq_true, beq_iff_eq] at hx
  rcases hx.2 with ((⟨⟨⟨h1, -⟩, -⟩, -⟩ | ⟨⟨⟨h1, -⟩, -⟩, -⟩) | ⟨⟨⟨h1, -⟩, -⟩, -⟩) <;> omega

/-- **No classified block of `G_g` is `⟨Γ₀(m), T^{1/2}W_e⟩`**: the bridge would give
`F_K(P) = −2κ`, but `F_K(P) ∈ (−12, −4)` (`m = 12`; `BranchValue.F12_bounds`) resp. `(−6, −4)`
(`m = 28`; `BranchValue.F28_bounds`), and no class of the relevant order has `−2κ` there. -/
theorem Model.excl (M : Model) : ∀ c < 194, ∀ B : Block (ordOf c) (M.H c) (Moon.Gg (M.f c) (M.H c)),
    exclOK (ordOf c) (M.H c) B.d.S B.base B.pairs B.J = false := by
  intro c hc B
  by_contra hx
  have hx' : exclOK (ordOf c) (M.H c) B.d.S B.base B.pairs B.J = true := by simpa using hx
  have hb := M.branch c hc B hx'
  have hn := exclOK_n hx'
  have hk : ((-2 * kappa c : ℤ) : ℝ) = -2 * (kappa c : ℝ) := by push_cast; ring
  by_cases h28 : ordOf c = 28
  · obtain ⟨v, hv, h1, h2⟩ := BranchValue.F28_bounds
    simp only [FK, h28, ↓reduceIte] at hb
    rw [hv] at hb
    have : v = -2 * (kappa c : ℝ) := by exact_mod_cast hb
    have a : (2 : ℝ) < kappa c := by linarith
    have b : (kappa c : ℝ) < 3 := by linarith
    have a' : 2 < kappa c := by exact_mod_cast a
    have b' : kappa c < 3 := by exact_mod_cast b
    omega
  · have h1224 : ordOf c = 12 ∨ ordOf c = 24 := by omega
    obtain ⟨v, hv, h1, h2⟩ := BranchValue.F12_bounds
    simp only [FK, h28, ↓reduceIte] at hb
    rw [hv] at hb
    have : v = -2 * (kappa c : ℝ) := by exact_mod_cast hb
    rcases kappa_ok c hc h1224 with hk2 | hk6
    · have : (kappa c : ℝ) ≤ 2 := by exact_mod_cast hk2
      linarith
    · have : (6 : ℝ) ≤ kappa c := by exact_mod_cast hk6
      linarith

/-- **No classified block of `G_g` carries a Galois witness** (`RealSym.eps_contra`): real
coefficients make `G_g` stable under `ε = diag(−1, 1)`, which the witnessed blocks are not. In
particular the former cited Galois input holds. -/
theorem Model.galois (M : Model) : ∀ c < 194, ∀ B : Block (ordOf c) (M.H c) (Moon.Gg (M.f c) (M.H c)),
    ∀ w, B.gw = some w → galOK (ordOf c) (M.H c) B.d.S B.base B.pairs w = false := by
  intro c hc B w hw
  exfalso
  exact RealSym.eps_contra (M.inputs c hc) (M.real c hc) B.good B.sp B.hB B.bok B.hSn B.hall B.hit
    B.sorted_len.1 B.sorted_len.2 w (RealSym.epsJ_of B.heps hw)

theorem conjD_one (G : Set M2) : conjD 1 G = G := by
  have h1 : Dh 1 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [Dh]
  ext g
  simp [conjD, h1]

/-- **The group of an Atkin–Lehner block is determined by `W`** (`ALGroup.al_mem`, `al_quot`). -/
theorem Block.conj_sub {n h : ℕ} {t t' : ℤ} {f f' : ℂ → ℂ} {Ztw Ztw' : ℤ → ℤ → ℂ → ℂ}
    (I : Moon.Inputs n h t f Ztw) (I' : Moon.Inputs n h t' f' Ztw')
    (B : Block n h (Moon.Gg f h)) (B' : Block n h (Moon.Gg f' h)) (hW : B.W = B'.W)
    (ha : B.isAL = true) (ha' : B'.isAL = true) :
    conjD h (Moon.Gg f h) ⊆ conjD h (Moon.Gg f' h) := by
  have hn := I.n_pos
  have hh := I.h_pos
  have hhn := I.h_dvd
  have hm : 0 < n / h := Nat.div_pos (Nat.le_of_dvd hn hhn) hh
  have hG := ghyp_of hn hh hhn (Moon.mhyp_of_inputs I)
  have hG' := ghyp_of hn hh hhn (Moon.mhyp_of_inputs I')
  have mem := fun g => ALGroup.al_mem B.sp B.hB B.bok hm B.hSm hG B.hall B.hit B.alok ha g
  have mem' := fun g => ALGroup.al_mem B'.sp B'.hB B'.bok hm B'.hSm hG' B'.hall B'.hit B'.alok ha' g
  intro g hg
  obtain ⟨w, hwal, hwJ, hγ⟩ := (mem g).mp hg
  have he : w.1 ∈ B'.W := by
    rw [← hW]
    simp only [Block.W, ha, ite_true, List.mem_map, List.mem_filter, List.contains_iff_mem]
    exact ⟨w, ⟨hwal, hwJ⟩, rfl⟩
  simp only [Block.W, ha', ite_true, List.mem_map, List.mem_filter, List.contains_iff_mem] at he
  obtain ⟨w', ⟨hw'al, hw'J⟩, hee⟩ := he
  have hal1 := B.alok
  have hal2 := B'.alok
  simp only [chkAL, List.all_eq_true, Bool.and_eq_true] at hal1 hal2
  have i1 := (hal1 w hwal).1.1
  have i2 := (hal2 w' hw'al).1.1
  rw [← hee] at i1
  have hq := ALGroup.al_quot hm i2 i1
  have hW' : matQ w.2.1 ∈ conjD h (Moon.Gg f' h) := (mem' _).mpr ⟨w', hw'al, hw'J, hq⟩
  have hdW : (matQ w.2.1).det ≠ 0 := (hG'.det_pos _ hW').ne'
  have := hG'.mul _ hW' _ (hG'.gamma0 hγ)
  rwa [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdW),
    Matrix.one_mul] at this

theorem coh_core {n h n' h' : ℕ} {t t' : ℤ} {f f' : ℂ → ℂ} {Ztw Ztw' : ℤ → ℤ → ℂ → ℂ}
    (I : Moon.Inputs n h t f Ztw) (I' : Moon.Inputs n' h' t' f' Ztw')
    (hf : DifferentiableOn ℂ f {z | 0 < z.im}) (hf' : DifferentiableOn ℂ f' {z | 0 < z.im})
    (B : Block n h (Moon.Gg f h)) (B' : Block n' h' (Moon.Gg f' h'))
    (hn : n = n') (hh : h = 1) (hh' : h' = 1) (hW : B.W = B'.W) (ha : B.isAL = true)
    (ha' : B'.isAL = true) {a1 a2 a1' a2' : ℂ} (hq : Moon.QExp2 f a1 a2)
    (hq' : Moon.QExp2 f' a1' a2') : a1 = a1' := by
  subst hn hh hh'
  have h1 := Block.conj_sub I I' B B' hW ha ha'
  have h2 := Block.conj_sub I' I B' B hW.symm ha' ha
  rw [conjD_one, conjD_one] at h1 h2
  exact Moon.a1_unique I.n_pos I I' hf hf' (Set.Subset.antisymm h1 h2) hq hq'

/-- **Coherence** (`h = 1`, Atkin–Lehner blocks): equal labels give equal `a₁`. -/
theorem Model.coh (M : Model) : ∀ c < 194, ∀ d < 194,
    ∀ (B : Block (ordOf c) (M.H c) (Moon.Gg (M.f c) (M.H c)))
    (B' : Block (ordOf d) (M.H d) (Moon.Gg (M.f d) (M.H d))),
    B.lab (polesF (M.f c) (ordOf c)) (M.rho c) = B'.lab (polesF (M.f d) (ordOf d)) (M.rho d) →
      M.H c = 1 → B.isAL = true → coeff 1 c = coeff 1 d := by
  intro c hc d hd B B' hl hh ha
  simp only [Block.lab, DLab.mk.injEq] at hl
  obtain ⟨hn, hH, hW, hx, -⟩ := hl
  have ha' : B'.isAL = true := by rw [← Bool.not_inj hx]; exact ha
  exact_mod_cast coh_core (M.inputs c hc) (M.inputs d hd) (M.holo c hc) (M.holo d hd) B B' hn hh
    (hH.symm.trans hh) hW ha ha' (M.qser c hc) (M.qser d hd)

/-- **The anomaly type is admissible**: it lies in `[0, n)`, has order `h` (`Moon.tyOf_order`,
proved from `Moon.Inputs`) and satisfies the cited congruences with the `ρ_k`. -/
theorem Model.ty_mem (M : Model) (c : ℕ) (hc : c < 194) :
    M.ty c ∈ typesOf (ordOf c) (M.H c) (M.rho c) := by
  have I := M.inputs c hc
  unfold typesOf
  rw [List.mem_filter, List.mem_range]
  refine ⟨Moon.tyOf_lt I.n_pos, ?_⟩
  rw [Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
  refine ⟨Moon.tyOf_order I, fun x hx => ?_⟩
  rw [beq_iff_eq]
  exact M.ty_rho c hc x hx

/-- **The vanishing rule** `a_m = 0` unless `h ∣ m + 1` (`m = 1, 2`), from `T^{t/h} ∈ G_g`
(`Moon.T_th`) and the `q`-expansion (`Moon.van_of`). -/
theorem Model.van (M : Model) (c : ℕ) (hc : c < 194) :
    ∀ m ∈ [1, 2], (m + 1) % M.H c ≠ 0 → coeff m c = 0 := by
  intro m hm hne'
  obtain ⟨v1, v2⟩ := Moon.van_of (M.inputs c hc) (M.qser c hc)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
  by_contra h0
  have h0' : ((coeff m c : ℤ) : ℂ) ≠ 0 := by exact_mod_cast h0
  rcases hm with rfl | rfl
  · have hd := v1 h0'
    have : M.H c ∣ 2 := by exact_mod_cast hd
    exact hne' (Nat.mod_eq_zero_of_dvd this)
  · have hd := v2 h0'
    have : M.H c ∣ 3 := by exact_mod_cast hd
    exact hne' (Nat.mod_eq_zero_of_dvd this)

/-- The per-centre facts used by `Block`, from the kernel-checked centre data. -/
theorem centre_facts {n h : ℕ} {fss : List FS} {d : CD} (hnh : nhOK n h fss = true)
    (hok : CentreOK n h fss d) :
    Good d ∧ SPrime d ∧ (∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ n / h → ℓ ∈ d.S) ∧ chkB d = true ∧
      (∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ n → ℓ ∈ d.S) := by
  simp only [nhOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    List.contains_iff_mem] at hnh
  obtain ⟨⟨⟨⟨⟨hn, hh⟩, hmod⟩, hmp⟩, -⟩, hsm⟩ := hnh
  have hhn : h ∣ n := Nat.dvd_of_mod_eq_zero hmod
  have hmn : n / h ∣ n := Nat.div_dvd_of_dvd hhn
  have hSp : ∀ q ∈ fss.map FS.p, q.Prime := fun q hq => (mp_all q (hmp q hq)).1
  have hext := hok.extra
  simp only [extraOK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hext
  obtain ⟨⟨hdS, -⟩, -⟩ := hext
  have hSn : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ n → ℓ ∈ d.S := fun ℓ hℓ hd => by
    rw [hdS]
    by_contra hS; exact smoothB_spec hSp hsm ℓ hℓ hS hd
  have hcb : chkB d = true := by
    have := hok.chk
    simp only [chkCentre, Bool.and_eq_true] at this
    exact this.1.1.1.1.2
  exact ⟨good_of d hok.chk hok.well, fun j hj => hSp _ (by rw [← hdS]; exact getD_mem_nat hj),
    fun ℓ hℓ hd => hSn ℓ hℓ (hd.trans hmn), hcb, hSn⟩

/-! ## Finite facts -/

theorem powK_lt : ∀ c, c < 194 → ∀ k ∈ divisorsN (ordOf c), powK c k < 194 := by
  intro c hc k hk
  have hs := powTbl_spec
  rw [List.all_eq_true] at hs
  have hcm : c ∈ classes := by simpa [classes, numClasses] using hc
  have := hs c hcm
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at this
  obtain ⟨hmap, hall⟩ := this
  rw [← hmap, List.mem_map] at hk
  obtain ⟨kc, hkc, rfl⟩ := hk
  obtain ⟨h1, h2⟩ := hall kc hkc
  rw [← h1]; exact h2

/-- The types `t` of `typesOf n h R` lie in `[0, n)` and have order `h`. -/
theorem typesOf_spec {n h t : ℕ} {R : List (ℕ × ℕ × ℕ)} (ht : t ∈ typesOf n h R) :
    t < n ∧ n / Nat.gcd n t = h := by
  unfold typesOf at ht
  rw [List.mem_filter, List.mem_range] at ht
  obtain ⟨h1, h2⟩ := ht
  rw [Bool.and_eq_true, beq_iff_eq] at h2
  exact ⟨h1, h2.1⟩

/-- **The h-rule from type propagation** (EMS Prop. 5.12; `Anomaly.restrict_identity`). -/
theorem h_rule {c p t t' h h' : ℕ} (hc : c < 194) (hp : p ∈ monsterPrimes)
    (ht : t < ordOf c ∧ ordOf c / Nat.gcd (ordOf c) t = h)
    (ht' : t' < ordOf (pw p c) ∧ ordOf (pw p c) / Nat.gcd (ordOf (pw p c)) t' = h')
    (hty : typeOK (ordOf c) p t t' = true) : h' = h / Nat.gcd h p := by
  obtain ⟨hn0, hn1⟩ := Bridge.ord_bounds c hc
  have hop := Bridge.ord_pw c hc p hp
  set n := ordOf c
  rw [hop] at ht'
  unfold typeOK at hty
  rcases Bridge.dvd_or_coprime c hc p hp with hpn | hpn
  · have hmod : n % p = 0 := Nat.mod_eq_zero_of_dvd hpn
    have hg : Nat.gcd n p = p := Nat.gcd_eq_right hpn
    rw [hg] at ht'
    simp only [hmod, beq_self_eq_true, if_true, beq_iff_eq] at hty
    have hp0 : 0 < n / p := Nat.div_pos (Nat.le_of_dvd hn0 hpn) (by
      simp only [monsterPrimes, List.mem_cons, List.mem_nil_iff, or_false] at hp; omega)
    have e1 : t' = t % (n / p) := by
      rw [hty, Nat.mod_eq_of_lt ht'.1]
    have e2 : Nat.gcd (n / p) t' = Nat.gcd (n / p) t := by
      rw [e1, Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm]
    rw [← ht'.2, e2, ← ht.2]
    exact Anomaly.restrict_identity n hn1 p hp hmod t ht.1
  · have hg : Nat.gcd n p = 1 := Nat.Coprime.symm hpn
    rw [hg, Nat.div_one] at ht'
    have hmod : n % p ≠ 0 := by
      intro h0
      have : p ∣ n := Nat.dvd_of_mod_eq_zero h0
      have h1 : p ∣ Nat.gcd p n := Nat.dvd_gcd dvd_rfl this
      rw [hpn] at h1
      simp only [monsterPrimes, List.mem_cons, List.mem_nil_iff, or_false] at hp
      have := Nat.le_of_dvd one_pos h1; omega
    simp only [hmod, beq_iff_eq, ite_false] at hty
    have e1 : t' = p * p * t % n := by rw [← hty, Nat.mod_eq_of_lt ht'.1]
    have e2 : Nat.gcd n t' = Nat.gcd n t := by
      have hpp : Nat.Coprime (p * p) n := Nat.coprime_mul_iff_left.mpr ⟨hpn, hpn⟩
      rw [e1, Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm n,
        Nat.Coprime.gcd_mul_left_cancel t hpp, Nat.gcd_comm]
    have hh : Nat.gcd h p = 1 := by
      rw [← ht.2]
      exact Nat.Coprime.symm (Nat.Coprime.coprime_dvd_right
        (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left n t)) hpn)
    rw [← ht'.2, e2, hh, Nat.div_one, ht.2]

/-! ## The end-to-end theorem -/

section Main

variable (M : Model)
  (hne : ∀ c (hc : c < 194), Nonempty (Block (ordOf c) (M.H c) (Moon.Gg (M.f c) (M.H c))))

/-- The classified block of class `c` (any one; the cited facts hold for every block). -/
noncomputable def blk (c : ℕ) (hc : c < 194) : Block (ordOf c) (M.H c) (Moon.Gg (M.f c) (M.H c)) :=
  Classical.choice (hne c hc)

/-- **The label of `G_g`**, read off from its classified block. -/
noncomputable def label (c : ℕ) : DLab :=
  if hc : c < 194 then (blk M hne c hc).lab (M.poles c) (M.rho c) else dflt

theorem label_mem (c : ℕ) (hc : c < 194) : label M hne c ∈ univ := by
  rw [label, dite_eq_left_of_eq_true (eq_true hc)]
  have hty := M.ty_mem c hc
  exact (blk M hne c hc).lab_mem (M.galois c hc _) (M.excl c hc _) (M.cusps c hc _)
    (M.genus c hc _) (M.widths c hc _) (List.ne_nil_of_mem hty)

theorem label_eq (c : ℕ) (hc : c < 194) :
    label M hne c = ⟨ordOf c, M.H c, (blk M hne c hc).W, !(blk M hne c hc).isAL, M.poles c,
      M.rho c, typesOf (ordOf c) (M.H c) (M.rho c)⟩ := by
  rw [label, dite_eq_left_of_eq_true (eq_true hc)]; rfl

/-- The universe index of the label. -/
noncomputable def Lab (c : ℕ) : ℕ := univ.idxOf (label M hne c)

theorem getD_Lab (c : ℕ) (hc : c < 194) : univ.getD (Lab M hne c) dflt = label M hne c := by
  have hm := label_mem M hne c hc
  have hlt : univ.idxOf (label M hne c) < univ.length := List.idxOf_lt_length_iff.mpr hm
  rw [Lab, List.getD_eq_getElem _ _ hlt, List.getElem_idxOf hlt]

theorem entry_eq (c : ℕ) (hc : c < 194) :
    entry (Lab M hne) M.ty c = ⟨Lab M hne c, ordOf c, M.H c, M.poles c, M.rho c, M.ty c⟩ := by
  simp only [entry, getD_Lab M hne c hc, label_eq M hne c hc]

/-- **The cited inputs imply the MAR-19′ rules.** -/
theorem hyp : Derived3.Hyp (Lab M hne) M.ty where
  adm c hc := by
    refine ⟨List.idxOf_lt_length_iff.mpr (label_mem M hne c hc), ?_, ?_⟩
    · rw [getD_Lab M hne c hc, label_eq M hne c hc]
    · rw [getD_Lab M hne c hc, label_eq M hne c hc]; exact M.ty_mem c hc
  van c hc m hm hne' := by
    rw [getD_Lab M hne c hc, label_eq M hne c hc] at hne'
    exact M.van c hc m hm hne'
  pow c hc p hp := by
    have hpc := pw_lt c hc p hp
    rw [entry_eq M hne c hc, entry_eq M hne _ hpc]
    unfold powOK
    have hty := M.ty_pow c hc p hp
    have hr := h_rule hc hp (typesOf_spec (M.ty_mem c hc)) (typesOf_spec (M.ty_mem _ hpc)) hty
    simp only [hr, beq_self_eq_true, Bool.true_and, hty]
  cusp c hc k hk hkn := by
    have hx := powK_lt c hc k hk
    rw [entry_eq M hne c hc, entry_eq M hne _ hx]
    obtain ⟨h1, h2⟩ := M.cusp_rule c hc k hk hkn
    unfold cuspOK rhoAt
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true',
      List.contains_iff_mem]
    refine ⟨?_, ?_⟩
    · exact Bool.eq_iff_iff.mpr (by simpa using h1)
    · by_cases hk' : k ∈ M.poles c
      · right; exact h2 hk'
      · left; simpa using hk'
  coh c hc d hd hLab hh hx := by
    have hl : label M hne c = label M hne d := by
      rw [← getD_Lab M hne c hc, ← getD_Lab M hne d hd, hLab]
    rw [getD_Lab M hne c hc, label_eq M hne c hc] at hh hx
    have hal : (blk M hne c hc).isAL = true := by simpa using hx
    rw [label, label, dite_eq_left_of_eq_true (eq_true hc), dite_eq_left_of_eq_true (eq_true hd)] at hl
    exact M.coh c hc d hd _ _ hl hh hal

/-- **The Conway–Norton table from the moonshine module.** For every class, the label of the
moonshine group `G_g` (read off from the classification) is the Conway–Norton label, and the anomaly
type is the Conway–Norton one. -/
theorem cn_of_model : ∀ c, c < 194 →
    label M hne c = univ.getD (cnIdx.getD c 0) dflt ∧ M.ty c = cnType.getD c 0 := by
  intro c hc
  obtain ⟨h1, h2⟩ := Derived3.cn_unique_derived3 (hyp M hne) c hc
  exact ⟨by rw [← getD_Lab M hne c hc, h1], h2⟩

/-- **Label shape.** Every `G_g` is of Atkin–Lehner shape (`extra = false`, the classified block
consists of Atkin–Lehner images), with the Conway–Norton `n`, `h` and `W`. -/
theorem shape_of_model : ∀ c, c < 194 →
    (label M hne c).extra = false ∧ ordOf c = (cn c).n ∧ M.H c = (cn c).h ∧
      (label M hne c).W = (cn c).W := by
  intro c hc
  obtain ⟨h1, -⟩ := cn_of_model M hne c hc
  obtain ⟨en, eh, eW, ex⟩ := cnIdx_spec c hc
  have hn : (label M hne c).n = ordOf c := by rw [label_eq M hne c hc]
  have hh : (label M hne c).h = M.H c := by rw [label_eq M hne c hc]
  rw [h1] at hn hh ⊢
  exact ⟨ex, hn.symm.trans en, hh.symm.trans eh, eW⟩

/-- The Conway–Norton-shaped label `n|h+W` of `G_g`. -/
noncomputable def cnLabel (c : ℕ) : CNLabel := ⟨ordOf c, M.H c, (label M hne c).W⟩

/-- **Power rule.** The labels of the moonshine groups obey the Conway–Norton power rule
`Γ_{g^p} = n'|h' + {e ∈ W : e ∣ n'/h'}`. -/
theorem powerRule_of_model : ∀ c, c < 194 → ∀ p ∈ monsterPrimes,
    cnLabel M hne (pw p c) = powRule (cnLabel M hne c) p := by
  have hcn : ∀ c, c < 194 → cnLabel M hne c = cn c := by
    intro c hc
    obtain ⟨-, hn, hh, hW⟩ := shape_of_model M hne c hc
    cases hcn : cn c
    rw [hcn] at hn hh hW
    simp only [cnLabel, hn, hh, hW]
  intro c hc p hp
  rw [hcn c hc, hcn _ (pw_lt c hc p hp)]
  exact (compat_cn c hc).2.2 p hp

end Main

end MonsterCN.Vnat
