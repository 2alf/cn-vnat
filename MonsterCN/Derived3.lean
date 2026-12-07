import MonsterCN.Derived2

/-!
# MAR-19′: coherence only for Atkin–Lehner labels

MAR-19 (`Derived2.cn_unique_derived2`) uses coherence in the form "equal labels with `h = 1` give
equal `a₁`". For an Atkin–Lehner label `n|1+W` this is immediate (the label determines the group
`Γ₀(n)+W`, hence its normalised Hauptmodul); for a label of an *extra* (non-Atkin–Lehner) group the
label need not determine the group. Here coherence is assumed **only for Atkin–Lehner labels**
(`extra = false`). The propagation gives the same domains `dom1 … dom4`, so the Conway–Norton table
is still forced (`cn_unique_derived3`). `Hyp` of MAR-19 implies `Hyp` here (`of_hyp2`).
-/

namespace MonsterCN.Derived3

open MonsterCN MonsterCN.GZ MonsterCN.Derived MonsterCN.D2Data MonsterCN.Derived2

/-- The derived rules, with coherence for Atkin–Lehner labels only. -/
structure Hyp (Lab Ty : Nat → Nat) : Prop where
  adm : ∀ c, c < 194 → Lab c < univ.length ∧ (univ.getD (Lab c) dflt).n = ordOf c ∧
    Ty c ∈ (univ.getD (Lab c) dflt).ts
  van : ∀ c, c < 194 → ∀ m ∈ [1, 2], (m + 1) % (univ.getD (Lab c) dflt).h ≠ 0 → coeff m c = 0
  pow : ∀ c, c < 194 → ∀ p ∈ monsterPrimes,
    powOK c p (entry Lab Ty c) (entry Lab Ty (pw p c)) = true
  cusp : ∀ c, c < 194 → ∀ k ∈ divisorsN (ordOf c), k < ordOf c →
    cuspOK k (entry Lab Ty c) (entry Lab Ty (powK c k)) = true
  coh : ∀ c, c < 194 → ∀ d, d < 194 → Lab c = Lab d → (univ.getD (Lab c) dflt).h = 1 →
    (univ.getD (Lab c) dflt).extra = false → coeff 1 c = coeff 1 d

theorem of_hyp2 {Lab Ty : Nat → Nat} (H : Derived2.Hyp Lab Ty) : Hyp Lab Ty :=
  ⟨H.adm, H.van, H.pow, H.cusp, fun c hc d hd hl hh _ => H.coh c hc d hd hl hh⟩

def keep3 (D : Dom2) (c : Nat) (x : DEnt) : Bool :=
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
  (!(x.h == 1) || (univ.getD x.idx dflt).extra || classes.all fun d =>
      !(!(D.getD d []).isEmpty && (D.getD d []).all fun z => z.idx == x.idx) ||
      coeff 1 c == coeff 1 d)

def step3 (D : Dom2) : Dom2 :=
  classes.map fun c => (D.getD c []).filter (keep3 D c)

theorem init3_sound {Lab Ty} (H : Hyp Lab Ty) : Inv2 init2 Lab Ty := by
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

theorem step3_sound {Lab Ty D} (H : Hyp Lab Ty) (hI : Inv2 D Lab Ty) : Inv2 (step3 D) Lab Ty := by
  intro c hc
  rw [step3, getD_classes_map2 hc, List.mem_filter]
  refine ⟨hI c hc, ?_⟩
  simp only [keep3, Bool.and_eq_true, List.all_eq_true]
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
  · -- coherence (Atkin–Lehner labels)
    by_cases hx : (univ.getD (entry Lab Ty c).idx dflt).extra = true
    · rw [hx, Bool.or_true, Bool.true_or]
    by_cases hh : (entry Lab Ty c).h = 1
    · have hx' : (univ.getD (Lab c) dflt).extra = false := by simpa [entry] using hx
      have hh' : (univ.getD (Lab c) dflt).h = 1 := by simpa [entry] using hh
      have hall_all : (classes.all fun d =>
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
          have := H.coh c hc d hd' hLd.symm hh' hx'
          rw [hall]
          simp [this]
        · simp only [Bool.not_eq_true] at hall
          rw [hall]
          rfl
      rw [hall_all, Bool.or_true]
    · have : ((entry Lab Ty c).h == 1) = false := by simpa using hh
      rw [this]
      simp only [Bool.not_false, Bool.true_or]

theorem round1 : step3 init2 = dom1 := by decide +kernel
theorem round2 : step3 dom1 = dom2 := by decide +kernel
theorem round3 : step3 dom2 = dom3 := by decide +kernel
theorem round4 : step3 dom3 = dom4 := by decide +kernel

/-- **MAR-19′.** The derived rules, with coherence for Atkin–Lehner labels only, force the
Conway–Norton label and anomaly type of every class. -/
theorem cn_unique_derived3 {Lab Ty : Nat → Nat} (H : Hyp Lab Ty) :
    ∀ c, c < 194 → Lab c = cnIdx.getD c 0 ∧ Ty c = cnType.getD c 0 := by
  have h4 : Inv2 dom4 Lab Ty := by
    rw [← round4, ← round3, ← round2, ← round1]
    exact step3_sound H (step3_sound H (step3_sound H (step3_sound H (init3_sound H))))
  intro c hc
  exact final_spec c hc _ (h4 c hc)

/-- The Conway–Norton assignment satisfies the rules. -/
theorem cn_satisfies_derived3 : Hyp (fun c => cnIdx.getD c 0) (fun c => cnType.getD c 0) :=
  of_hyp2 cn_satisfies_derived2

end MonsterCN.Derived3
