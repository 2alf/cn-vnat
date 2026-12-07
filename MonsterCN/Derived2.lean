import MonsterCN.Derived
import MonsterCN.Data.Derived2Data

/-!
# MAR-19: the Conway–Norton table from the derived label universe (paper II)

MAR-9 and MAR-18 assume that every label has the Conway–Norton shape `n|h+W`. Here the label of a
class ranges over the **derived universe** `D2Data.univ` (488 groups): the output of the S2
classification of all groups `G_g = Γ_g·Γ₀(n)` compatible with the structure of `V♮`
(paper II, steps 1–15), which also contains groups that are not of Atkin–Lehner shape. Each label
carries its order `n`, its twist `h`, its pole cusps, the conformal weights `ρ` of the twisted
modules at its pole cusps, and its admissible anomaly types `t`.

Each class is assigned a label `Lab c` (an index into `univ`) and an anomaly type `Ty c`, subject to
the derived rules (`Hyp`):
* `adm`  — the label has the right order and admits the type;
* `van`  — `a₁, a₂` vanish unless `h ∣ 2`, `h ∣ 3` (from `τ ↦ τ + 1/h`, step 6);
* `pow`  — h-rule and type propagation along the power maps (EMS Prop 5.12, steps 5, 7, 13);
* `cusp` — cusp rule and ρ-consistency (steps 8, 13);
* `coh`  — equal labels with `h = 1` give equal `a₁` (step 11).

**MAR-19 (`cn_unique_derived2`).** These rules force the Conway–Norton label (and the anomaly type)
of every class; the Conway–Norton assignment satisfies them (`cn_satisfies_derived2`).

That `univ` contains the label of every admissible group is checked in `Link.lean` (over the
kernel-checked classification certificates `ClassData`); the four exclusions
(12E, 18A, 24D, 28C) are proved in `Vnat.lean` (`Model.excl`, via `RealSym` and `BranchValue`).
-/

namespace MonsterCN.Derived2

open MonsterCN MonsterCN.GZ MonsterCN.Derived MonsterCN.D2Data

abbrev Dom2 := List (List DEnt)

def dflt : DLab := ⟨0, 1, [], false, [], [], []⟩

/-- The domain entry of class `c` under labels `Lab` and types `Ty`. -/
def entry (Lab Ty : Nat → Nat) (c : Nat) : DEnt :=
  let L := univ.getD (Lab c) dflt
  ⟨Lab c, L.n, L.h, L.poles, L.rho, Ty c⟩

def typeOK (n p t t2 : Nat) : Bool :=
  if n % p == 0 then t % (n / p) == t2 % (n / p) else t2 % n == (p * p * t) % n

/-- h-rule and type propagation along `c ↦ c^p`. -/
def powOK (c p : Nat) (x y : DEnt) : Bool :=
  y.h == x.h / Nat.gcd x.h p && typeOK (ordOf c) p x.t y.t

def rhoAt (x : DEnt) (k : Nat) : Option (Nat × Nat) :=
  (x.rho.find? fun r => r.1 == k).map fun r => r.2

/-- Cusp rule and ρ-consistency between `g` (entry `x`) and `g^k` (entry `y`). -/
def cuspOK (k : Nat) (x y : DEnt) : Bool :=
  (x.poles.contains k == y.poles.contains 1) && (!x.poles.contains k || rhoAt x k == rhoAt y 1)

/-- The derived rules. -/
structure Hyp (Lab Ty : Nat → Nat) : Prop where
  adm : ∀ c, c < 194 → Lab c < univ.length ∧ (univ.getD (Lab c) dflt).n = ordOf c ∧
    Ty c ∈ (univ.getD (Lab c) dflt).ts
  van : ∀ c, c < 194 → ∀ m ∈ [1, 2], (m + 1) % (univ.getD (Lab c) dflt).h ≠ 0 → coeff m c = 0
  pow : ∀ c, c < 194 → ∀ p ∈ monsterPrimes,
    powOK c p (entry Lab Ty c) (entry Lab Ty (pw p c)) = true
  cusp : ∀ c, c < 194 → ∀ k ∈ divisorsN (ordOf c), k < ordOf c →
    cuspOK k (entry Lab Ty c) (entry Lab Ty (powK c k)) = true
  coh : ∀ c, c < 194 → ∀ d, d < 194 → Lab c = Lab d → (univ.getD (Lab c) dflt).h = 1 →
    coeff 1 c = coeff 1 d

/-! ## Propagation -/

def vanH (c h : Nat) : Bool := (2 % h == 0 || coeff 1 c == 0) && (3 % h == 0 || coeff 2 c == 0)

def indexed : List DLab → Nat → List (DLab × Nat)
  | [], _ => []
  | L :: Ls, i => (L, i) :: indexed Ls (i + 1)

def init2 : Dom2 :=
  classes.map fun c => (indexed univ 0).flatMap fun Li =>
    if Li.1.n == ordOf c && vanH c Li.1.h then
      Li.1.ts.map fun t => (⟨Li.2, Li.1.n, Li.1.h, Li.1.poles, Li.1.rho, t⟩ : DEnt)
    else []

def keep2 (D : Dom2) (c : Nat) (x : DEnt) : Bool :=
  (monsterPrimes.all fun p => (D.getD (pw p c) []).any fun y => powOK c p x y) &&
  ((parentsTbl.getD c []).all fun dp =>
      !(decide (dp.1 < 194) && monsterPrimes.contains dp.2 && pw dp.2 dp.1 == c) ||
      (D.getD dp.1 []).any fun z => powOK dp.1 dp.2 z x) &&
  ((DerivedDom.powTbl.getD c []).all fun kc =>
      !(decide (kc.1 < ordOf c)) || (D.getD kc.2 []).any fun y => cuspOK kc.1 x y) &&
  ((DerivedDom.crParents.getD c []).all fun dk =>
      !(decide (dk.1 < 194) && (DerivedDom.powTbl.getD dk.1 []).contains (dk.2, c) &&
        decide (dk.2 < ordOf dk.1)) ||
      (D.getD dk.1 []).any fun z => cuspOK dk.2 z x) &&
  (!(x.h == 1) || classes.all fun d =>
      !(!(D.getD d []).isEmpty && (D.getD d []).all fun z => z.idx == x.idx) ||
      coeff 1 c == coeff 1 d)

def step2 (D : Dom2) : Dom2 :=
  classes.map fun c => (D.getD c []).filter (keep2 D c)

theorem getD_classes_map2 {f : Nat → List DEnt} {c : Nat} (hc : c < 194) :
    (classes.map f).getD c [] = f c := by
  simp [classes, numClasses, List.getD_eq_getElem?_getD, List.getElem?_range hc]

def Inv2 (D : Dom2) (Lab Ty : Nat → Nat) : Prop := ∀ c, c < 194 → entry Lab Ty c ∈ D.getD c []

theorem mem_indexed (l : List DLab) (k : Nat) :
    ∀ i, i < l.length → (l.getD i dflt, i + k) ∈ indexed l k := by
  induction l generalizing k with
  | nil => intro i hi; simp at hi
  | cons L Ls ih =>
    intro i hi
    cases i with
    | zero => simp [indexed]
    | succ i =>
      simp only [indexed, List.mem_cons]
      right
      have := ih (k + 1) i (by simpa using hi)
      simpa [Nat.add_assoc, Nat.add_comm 1 k] using this

theorem init2_sound {Lab Ty} (H : Hyp Lab Ty) : Inv2 init2 Lab Ty := by
  intro c hc
  obtain ⟨hlt, hn, ht⟩ := H.adm c hc
  rw [init2, getD_classes_map2 hc, List.mem_flatMap]
  refine ⟨(univ.getD (Lab c) dflt, Lab c), by simpa using mem_indexed univ 0 (Lab c) hlt, ?_⟩
  have hv : vanH c (univ.getD (Lab c) dflt).h = true := by
    simp only [vanH, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
    constructor
    · by_cases h : (1 + 1) % (univ.getD (Lab c) dflt).h = 0
      · exact Or.inl h
      · exact Or.inr (H.van c hc 1 (by simp) h)
    · by_cases h : (2 + 1) % (univ.getD (Lab c) dflt).h = 0
      · exact Or.inl h
      · exact Or.inr (H.van c hc 2 (by simp) h)
  have hn' : ((univ.getD (Lab c) dflt).n == ordOf c) = true := by simpa using hn
  simp only [hn', hv, Bool.and_self, ite_true, List.mem_map]
  exact ⟨Ty c, ht, rfl⟩

theorem step2_sound {Lab Ty D} (H : Hyp Lab Ty) (hI : Inv2 D Lab Ty) : Inv2 (step2 D) Lab Ty := by
  intro c hc
  rw [step2, getD_classes_map2 hc, List.mem_filter]
  refine ⟨hI c hc, ?_⟩
  simp only [keep2, Bool.and_eq_true, List.all_eq_true]
  refine ⟨⟨⟨⟨fun p hp => ?_, fun dp _ => ?_⟩, fun kc hkc => ?_⟩, fun dk _ => ?_⟩, ?_⟩
  · -- powers, forward
    simp only [List.any_eq_true]
    exact ⟨entry Lab Ty (pw p c), hI _ (pw_lt c hc p hp), H.pow c hc p hp⟩
  · -- powers, backward
    by_cases h : (decide (dp.1 < 194) && monsterPrimes.contains dp.2 && pw dp.2 dp.1 == c) = true
    · simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem, beq_iff_eq] at h
      obtain ⟨⟨hd, hp⟩, he⟩ := h
      simp only [Bool.or_eq_true, Bool.not_eq_true', List.any_eq_true]
      refine Or.inr ⟨entry Lab Ty dp.1, hI _ hd, ?_⟩
      have := H.pow dp.1 hd dp.2 hp
      rwa [he] at this
    · simp only [Bool.not_eq_true] at h
      rw [h]; rfl
  · -- cusps, forward
    obtain ⟨hk, he, hlt⟩ := powTbl_mem hc hkc
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.any_eq_true]
    by_cases hko : kc.1 < ordOf c
    · refine Or.inr ⟨entry Lab Ty kc.2, hI _ hlt, ?_⟩
      rw [he]
      exact H.cusp c hc _ hk hko
    · exact Or.inl hko
  · -- cusps, backward
    by_cases h : (decide (dk.1 < 194) && (DerivedDom.powTbl.getD dk.1 []).contains (dk.2, c) &&
        decide (dk.2 < ordOf dk.1)) = true
    · simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at h
      obtain ⟨⟨hd, hmem⟩, hko⟩ := h
      obtain ⟨hk, he, -⟩ := powTbl_mem hd hmem
      simp only [Bool.or_eq_true, Bool.not_eq_true', List.any_eq_true]
      refine Or.inr ⟨entry Lab Ty dk.1, hI _ hd, ?_⟩
      have := H.cusp dk.1 hd dk.2 hk hko
      simp only at he
      rwa [← he] at this
    · simp only [Bool.not_eq_true] at h
      rw [h]; rfl
  · -- coherence
    by_cases hh : (entry Lab Ty c).h = 1
    · have hall_all : (classes.all fun d =>
          !(!(D.getD d []).isEmpty && (D.getD d []).all fun z => z.idx == (entry Lab Ty c).idx) ||
            coeff 1 c == coeff 1 d) = true := by
        refine List.all_eq_true.mpr fun d hd => ?_
        have hd' : d < 194 := by simpa [classes, numClasses] using hd
        by_cases hall :
            (!(D.getD d []).isEmpty &&
              (D.getD d []).all fun z => z.idx == (entry Lab Ty c).idx) = true
        · have hall' := hall
          simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hall'
          have hLd : Lab d = Lab c := hall'.2 _ (hI d hd')
          have := H.coh c hc d hd' hLd.symm hh
          rw [hall]
          simp [this]
        · simp only [Bool.not_eq_true] at hall
          rw [hall]
          rfl
      rw [hall_all, Bool.or_true]
    · have : ((entry Lab Ty c).h == 1) = false := by simpa using hh
      rw [this]
      rfl

/-! ## MAR-19 -/

theorem round1 : step2 init2 = dom1 := by decide +kernel
theorem round2 : step2 dom1 = dom2 := by decide +kernel
theorem round3 : step2 dom2 = dom3 := by decide +kernel
theorem round4 : step2 dom3 = dom4 := by decide +kernel

theorem final_spec : ∀ c, c < 194 → ∀ x ∈ dom4.getD c [],
    x.idx = cnIdx.getD c 0 ∧ x.t = cnType.getD c 0 := by
  decide +kernel

/-- **MAR-19.** The derived rules force, for every class, the Conway–Norton label and its anomaly
type. -/
theorem cn_unique_derived2 {Lab Ty : Nat → Nat} (H : Hyp Lab Ty) :
    ∀ c, c < 194 → Lab c = cnIdx.getD c 0 ∧ Ty c = cnType.getD c 0 := by
  have h4 : Inv2 dom4 Lab Ty := by
    rw [← round4, ← round3, ← round2, ← round1]
    exact step2_sound H (step2_sound H (step2_sound H (step2_sound H (init2_sound H))))
  intro c hc
  exact final_spec c hc _ (h4 c hc)

/-- The forced labels are the Conway–Norton labels (`n`, `h`, `W`, Atkin–Lehner shape). -/
theorem cnIdx_spec : ∀ c, c < 194 →
    (univ.getD (cnIdx.getD c 0) dflt).n = (cn c).n ∧
    (univ.getD (cnIdx.getD c 0) dflt).h = (cn c).h ∧
    (univ.getD (cnIdx.getD c 0) dflt).W = (cn c).W ∧
    (univ.getD (cnIdx.getD c 0) dflt).extra = false := by
  decide +kernel

set_option maxHeartbeats 0 in
-- five whole-table `decide +kernel` checks exceed the default elaboration budget
/-- The Conway–Norton assignment satisfies the derived rules. -/
theorem cn_satisfies_derived2 : Hyp (fun c => cnIdx.getD c 0) (fun c => cnType.getD c 0) where
  adm := by decide +kernel
  van := by decide +kernel
  pow := by decide +kernel
  cusp := by decide +kernel
  coh := by decide +kernel

/-- For every Atkin–Lehner label of the universe, the stored pole cusps are exactly those given by
the cusp lemma (`Cusp.pole_iff_orbit`): the data agree with the kernel-checked geometry. -/
theorem al_poles_spec :
    univ.all (fun L => L.extra ||
      L.poles == (divisorsN L.n).filter fun k => pole ⟨L.n, L.h, L.W⟩ k) = true := by
  decide +kernel

end MonsterCN.Derived2
