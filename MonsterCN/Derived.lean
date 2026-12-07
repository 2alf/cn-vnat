import MonsterCN.GenusZero
import MonsterCN.Data.DerivedDomains

/-!
# The power rule, derived (MAR-18)

MAR-9 assumes the Conway–Norton **power rule** `L(g^p) = L(g)^p`. Here it is replaced by two
statements that are consequences of the structure of the moonshine module `V♮` (see the paper,
§"Deriving the power rule"), and the Conway–Norton table is still forced.

* **h-rule** (`HRule`): `h(g^p) = h(g) / gcd(h(g), p)`. The twist `h` is the order of the
  multiplier of `T_g` on `Γ₀(n)`, i.e. of the anomaly class of `⟨g⟩` in `H³(ℤ/n, U(1)) ≅ ℤ/n`;
  restriction to `⟨g^p⟩` divides its order by `gcd(h, p)` (`Anomaly.lean`, `restrict_order`).
* **cusp rule** (`CuspRule`): for every divisor `k` of `o(g)`,
  `T_g` has a pole at the cusps `a/k`  ⇔  `g^k` is Fricke.
  For `γ = (a b; k d) ∈ SL₂(ℤ)`, `T_g ∘ γ` is a non-zero multiple of the trace of `g^d` on the
  `g^k`-twisted module, whose `q`-expansion starts at `q^{ρ(V(g^k)) − 1}`; a Hauptmodul has poles
  exactly at the cusps equivalent to `∞`.

`pole l k` decides whether the cusp `a/k` is `Γ₀(n|h)+W`-equivalent to `∞`
(`Γ₀(n|h)+W = D⁻¹ (Γ₀(n/h)+W) D` with `D = diag(h, 1)`); `fricke l = pole l 1`.

**MAR-18 (`cn_unique_derived`).** Over the 385 genus-zero labels of MAR-9, element orders + h-rule +
cusp rule + `a₁, a₂`-vanishing + `a₁`-coherence force the Conway–Norton table. Neither new rule
can be dropped (`fakeH`, `fakeR`). Consequently the power rule itself is a theorem
(`powerRule_derived`).
-/

namespace MonsterCN.Derived

open MonsterCN MonsterCN.GZ

/-! ## Powers of a class -/

/-- `pwList ps c`: the class of `g^(∏ ps)` for `g ∈ c`, by successive ATLAS power maps. -/
def pwList : List Nat → Nat → Nat
  | [], c => c
  | p :: ps, c => pwList ps (pw p c)

/-- Monster-prime factors of `k`, with multiplicity. -/
def factorList (k : Nat) : List Nat :=
  monsterPrimes.flatMap fun p => List.replicate (vp p k) p

/-- The class of `g^k` for `g ∈ c`. -/
def powK (c k : Nat) : Nat := pwList (factorList k) c

/-- `factorList` is a factorisation of every divisor of every element order. -/
theorem factorList_prod :
    classes.all (fun c => (divisorsN (ordOf c)).all fun k => (factorList k).prod == k) = true := by
  decide +kernel

/-! ## Cusps -/

/-- The cusps `a/k` (`gcd(a, k) = 1`) are `Γ₀(n|h)+W`-equivalent to `∞`. With `m = n/h`, the cusp
`ha/k` of `Γ₀(m)+W` has reduced denominator `k / gcd(h, k)`, and is equivalent to `∞` iff
`gcd(k / gcd(h, k), m) = m/e` for some `e ∈ W`. -/
def pole (l : CNLabel) (k : Nat) : Bool :=
  l.W.any fun e => Nat.gcd (k / Nat.gcd l.h k) (l.n / l.h) == l.n / l.h / e

/-- The cusp `0` is equivalent to `∞`. -/
def fricke (l : CNLabel) : Bool := pole l 1

/-! ## Hypotheses -/

/-- Genus-zero Conway–Norton-shaped labels with the right element orders (no power rule). -/
def Adm (L : Nat → CNLabel) : Prop := ∀ c, c < 194 → IsGZ (L c) ∧ (L c).n = ordOf c

/-- h-rule. -/
def HRule (L : Nat → CNLabel) : Prop :=
  ∀ c, c < 194 → ∀ p ∈ monsterPrimes, (L (pw p c)).h = (L c).h / Nat.gcd (L c).h p

/-- Cusp rule. -/
def CuspRule (L : Nat → CNLabel) : Prop :=
  ∀ c, c < 194 → ∀ k ∈ divisorsN (ordOf c), pole (L c) k = fricke (L (powK c k))

/-! ## The power table -/

/-- `powTbl` lists, for each class, exactly the divisors `k` of the order, each with `powK c k`. -/
theorem powTbl_spec : classes.all (fun c =>
    ((DerivedDom.powTbl.getD c []).map Prod.fst == divisorsN (ordOf c)) &&
    (DerivedDom.powTbl.getD c []).all fun kc => kc.2 == powK c kc.1 && decide (kc.2 < 194)) =
    true := by
  decide +kernel

theorem powTbl_mem {c : Nat} {kc : Nat × Nat} (hc : c < 194)
    (h : kc ∈ DerivedDom.powTbl.getD c []) :
    kc.1 ∈ divisorsN (ordOf c) ∧ kc.2 = powK c kc.1 ∧ kc.2 < 194 := by
  have hs := powTbl_spec
  rw [List.all_eq_true] at hs
  have hcm : c ∈ classes := by simpa [classes, numClasses] using hc
  have := hs c hcm
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at this
  obtain ⟨hmap, hall⟩ := this
  obtain ⟨h2, h3⟩ := hall kc h
  refine ⟨?_, h2, h3⟩
  rw [← hmap]
  exact List.mem_map_of_mem h

/-! ## Propagation -/

/-- Arc-consistency test for candidate `l` at class `c` under the derived rules. -/
def keepD (D : Dom) (c : Nat) (l : CNLabel) : Bool :=
  (monsterPrimes.all fun p => (D.getD (pw p c) []).any fun l' => l'.h == l.h / Nat.gcd l.h p) &&
  ((parentsTbl.getD c []).all fun dp =>
      !(decide (dp.1 < 194) && monsterPrimes.contains dp.2 && pw dp.2 dp.1 == c) ||
      (D.getD dp.1 []).any fun l' => l.h == l'.h / Nat.gcd l'.h dp.2) &&
  ((DerivedDom.powTbl.getD c []).all fun kc =>
      (D.getD kc.2 []).any fun l' => pole l kc.1 == fricke l') &&
  ((DerivedDom.crParents.getD c []).all fun dk =>
      !(decide (dk.1 < 194) && (DerivedDom.powTbl.getD dk.1 []).contains (dk.2, c)) ||
      (D.getD dk.1 []).any fun l' => pole l' dk.2 == fricke l) &&
  (classes.all fun d =>
    !(D.getD d [] == [l]) || ([1] : List Nat).all fun m => coeff m c == coeff m d)

def stepD (D : Dom) : Dom :=
  classes.map fun c => (D.getD c []).filter (keepD D c)

theorem initD_sound {L} (hA : Adm L) (hV : Van [1, 2] L) : Inv (gzInit [1, 2]) L := by
  intro c hc
  obtain ⟨hgz, hn⟩ := hA c hc
  rw [gzInit, getD_classes_map hc, List.mem_filter]
  constructor
  · have hm := mem_candidates (L c) hgz
    rw [hn] at hm
    have spec := gz_table_spec.1
    simp only [List.all_eq_true, List.contains_iff_mem] at spec
    exact spec _ (ordOf_mem c hc) _ hm
  · simp only [vanOK, List.all_eq_true, Bool.or_eq_true, beq_iff_eq]
    intro m hm
    by_cases h : (m + 1) % (L c).h = 0
    · exact Or.inl h
    · exact Or.inr (hV c hc m hm h)

theorem stepD_sound {L D} (hH : HRule L) (hR : CuspRule L) (hCoh : Coh [1] L) (hI : Inv D L) :
    Inv (stepD D) L := by
  intro c hc
  rw [stepD, getD_classes_map hc, List.mem_filter]
  refine ⟨hI c hc, ?_⟩
  simp only [keepD, Bool.and_eq_true, List.all_eq_true]
  refine ⟨⟨⟨⟨fun p hp => ?_, fun dp _ => ?_⟩, fun kc hkc => ?_⟩, fun dk _ => ?_⟩, fun d hd => ?_⟩
  · -- h-rule, forward
    simp only [List.any_eq_true, beq_iff_eq]
    exact ⟨L (pw p c), hI _ (pw_lt c hc p hp), hH c hc p hp⟩
  · -- h-rule, backward
    by_cases h : (decide (dp.1 < 194) && monsterPrimes.contains dp.2 && pw dp.2 dp.1 == c) = true
    · simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem, beq_iff_eq] at h
      obtain ⟨⟨hd, hp⟩, he⟩ := h
      simp only [Bool.or_eq_true, Bool.not_eq_true', List.any_eq_true, beq_iff_eq]
      refine Or.inr ⟨L dp.1, hI _ hd, ?_⟩
      rw [← he]
      exact hH dp.1 hd dp.2 hp
    · simp only [Bool.not_eq_true] at h
      rw [h]; rfl
  · -- cusp rule, forward
    obtain ⟨hk, he, hlt⟩ := powTbl_mem hc hkc
    simp only [List.any_eq_true, beq_iff_eq]
    refine ⟨L kc.2, hI _ hlt, ?_⟩
    rw [he]
    exact hR c hc _ hk
  · -- cusp rule, backward
    by_cases h : (decide (dk.1 < 194) && (DerivedDom.powTbl.getD dk.1 []).contains (dk.2, c)) = true
    · simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at h
      obtain ⟨hd, hmem⟩ := h
      obtain ⟨hk, he, -⟩ := powTbl_mem hd hmem
      simp only [Bool.or_eq_true, Bool.not_eq_true', List.any_eq_true, beq_iff_eq]
      refine Or.inr ⟨L dk.1, hI _ hd, ?_⟩
      rw [hR dk.1 hd dk.2 hk]
      exact congrArg (fun x => fricke (L x)) he.symm
    · simp only [Bool.not_eq_true] at h
      rw [h]; rfl
  · -- coherence
    have hd' : d < 194 := by simpa [classes, numClasses] using hd
    by_cases hD : D.getD d [] = [L c]
    · have hLd : L d = L c := by
        have := hI d hd'
        rw [hD] at this
        simpa using this
      have := hCoh c hc d hd' hLd.symm
      simp only [hD, Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true, beq_iff_eq]
      exact Or.inr (fun m hm => this m hm)
    · have : (D.getD d [] == [L c]) = false := by simpa using hD
      simp only [this, Bool.not_false, Bool.true_or]

/-! ## MAR-18 -/

theorem dRound1 : stepD GZDom.gzD0 = DerivedDom.dD1 := by decide +kernel
theorem dRound2 : stepD DerivedDom.dD1 = DerivedDom.dD2 := by decide +kernel
theorem dRound3 : stepD DerivedDom.dD2 = DerivedDom.dD3 := by decide +kernel
theorem dRound4 : stepD DerivedDom.dD3 = classes.map (fun c => [cn c]) := by decide +kernel

theorem solveD : iter 4 stepD (gzInit [1, 2]) = classes.map (fun c => [cn c]) := by
  change stepD (stepD (stepD (stepD (gzInit [1, 2])))) = _
  rw [gzRound0, dRound1, dRound2, dRound3, dRound4]

/-- **MAR-18.** Element orders, the h-rule, the cusp rule, `a₁, a₂`-vanishing and `a₁`-coherence
force the Conway–Norton table among all genus-zero Conway–Norton-shaped labellings. -/
theorem cn_unique_derived {L : Nat → CNLabel} (hA : Adm L) (hH : HRule L) (hR : CuspRule L)
    (hV : Van [1, 2] L) (hC : Coh [1] L) : ∀ c, c < 194 → L c = cn c :=
  inv_eq (iter_sound (fun _ h => stepD_sound hH hR hC h) 4 _ (initD_sound hA hV)) solveD

theorem adm_cn : Adm cn := fun c hc => ⟨cn_isGZ c hc, (compat_cn c hc).2.1⟩
theorem hRule_cn : HRule cn := by unfold HRule; decide +kernel
theorem cuspRule_cn : CuspRule cn := by unfold CuspRule; decide +kernel

/-- The Conway–Norton table satisfies all the hypotheses. -/
theorem cn_satisfies_derived :
    Adm cn ∧ HRule cn ∧ CuspRule cn ∧ Van [1, 2, 3] cn ∧ Coh [1, 2, 3] cn :=
  ⟨adm_cn, hRule_cn, cuspRule_cn, van_cn, coh_cn⟩

/-- **The power rule is a consequence.** Any labelling satisfying the derived hypotheses obeys the
Conway–Norton power rule (it is the CN table, which does). -/
theorem powerRule_derived {L : Nat → CNLabel} (hA : Adm L) (hH : HRule L) (hR : CuspRule L)
    (hV : Van [1, 2] L) (hC : Coh [1] L) :
    ∀ c, c < 194 → ∀ p ∈ monsterPrimes, L (pw p c) = powRule (L c) p := by
  have hL := cn_unique_derived hA hH hR hV hC
  intro c hc p hp
  rw [hL c hc, hL _ (pw_lt c hc p hp)]
  exact (compat_cn c hc).2.2 p hp

/-! ## Necessity -/

/-- Satisfies everything except the h-rule: `16B ↦ 16|2-`, `16C ↦ 16-`, `32B ↦ 32|2-`. -/
def fakeH (c : Nat) : CNLabel := (DerivedDom.fakeHList.lookup c).getD (cn c)
/-- Satisfies everything except the cusp rule: `25A ↦ 25-`. -/
def fakeR (c : Nat) : CNLabel := (DerivedDom.fakeRList.lookup c).getD (cn c)

set_option maxHeartbeats 0 in
-- whole-table `decide +kernel` checks exceed the default elaboration budget
theorem fakeH_props : Adm fakeH ∧ CuspRule fakeH ∧ Van [1, 2] fakeH ∧ Coh [1] fakeH ∧
    ¬ HRule fakeH ∧ fakeH 54 ≠ cn 54 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, by decide +kernel⟩
  · unfold Adm IsGZ; decide +kernel
  · unfold CuspRule; decide +kernel
  · unfold Van; decide +kernel
  · unfold Coh; decide +kernel
  · unfold HRule; decide +kernel

set_option maxHeartbeats 0 in
-- whole-table `decide +kernel` checks exceed the default elaboration budget
theorem fakeR_props : Adm fakeR ∧ HRule fakeR ∧ Van [1, 2] fakeR ∧ Coh [1] fakeR ∧
    ¬ CuspRule fakeR ∧ fakeR 87 ≠ cn 87 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, by decide +kernel⟩
  · unfold Adm IsGZ; decide +kernel
  · unfold HRule; decide +kernel
  · unfold Van; decide +kernel
  · unfold Coh; decide +kernel
  · unfold CuspRule; decide +kernel

end MonsterCN.Derived
