import MonsterCN.Assembly2

/-!
# Assembly, part 3: orbit tuples are closed under the stabiliser

`TupClosed d j X`: the class action of `X` at prime index `j` maps every orbit tuple to an orbit
tuple, leaving the other coordinates unchanged. Local generators and their inverses have this
property (`tup_gen`, `tup_gen_inv`, using finiteness), hence all words in them (generic `Clo`
lemmas), hence the determinant-one part of the stabiliser (`LocalGen.local_word`,
`EdgeGen.edge_word`).
-/

set_option linter.unusedSectionVars false

namespace MonsterCN.Assembly

open MonsterCN.Tree MonsterCN.TreeSpec MonsterCN.Classify MonsterCN.Link MonsterCN.FSComplete

variable {p : ℕ}

/-- A predicate on matrices closed under `1`, products and nonzero scalars. -/
structure Clo (C : M2 → Prop) : Prop where
  one : C 1
  mul : ∀ X Y, C X → C Y → C (Y * X)
  smul : ∀ X (c : ℚ), c ≠ 0 → C X → C (c • X)

theorem pow_closedG {C : M2 → Prop} (hC : Clo C) (σ : M2) (hσ : σ.det ≠ 0) (E : ℤ → M2)
    (hE0 : E 0 = 1) (hEadd : ∀ a b, E (a + b) = E a * E b)
    (h1 : C (σ * E 1 * σ⁻¹)) (hm1 : C (σ * E (-1) * σ⁻¹)) : ∀ n : ℤ, C (σ * E n * σ⁻¹) := by
  intro n
  induction n using Int.induction_on with
  | zero =>
    rw [hE0, Matrix.mul_one, Matrix.mul_nonsing_inv σ (isUnit_iff_ne_zero.mpr hσ)]; exact hC.one
  | succ k ih => rw [add_comm, hEadd, conj_mul σ _ _ hσ]; exact hC.mul _ _ ih h1
  | pred k ih => rw [sub_eq_add_neg, add_comm, hEadd, conj_mul σ _ _ hσ]; exact hC.mul _ _ ih hm1

/-- From the generator `M ∝ σ g σ⁻¹` and the inverse property, the whole family. -/
theorem familyG {C : M2 → Prop} (hC : Clo C) (M s g : Mat) (hs : detM s ≠ 0) (hg : detM g ≠ 0)
    (hgen : C (matQ M))
    (hinv : ∀ (B : M2) (c : ℚ), c ≠ 0 → B * matQ M = c • (1 : M2) → C B)
    (hprop : CentreData.propto M (CentreData.conjOf s g) = true)
    (E : ℤ → M2) (hE0 : E 0 = 1) (hEadd : ∀ a b, E (a + b) = E a * E b) (c : ℚ) (hc : c ≠ 0)
    (hE1 : E 1 = c • matQ g) (hEm1 : E (-1) = c⁻¹ • (matQ g)⁻¹) :
    ∀ n : ℤ, C (matQ s * E n * (matQ s)⁻¹) := by
  have hsd : (matQ s).det ≠ 0 := by rw [matQ_det]; exact_mod_cast hs
  have hgd : (matQ g).det ≠ 0 := by rw [matQ_det]; exact_mod_cast hg
  obtain ⟨c', hc', hMc⟩ := propto_sound hprop
  rw [conjOf_matQ s g hs, smul_smul] at hMc
  have hcd : c' * (detM s : ℚ) ≠ 0 := mul_ne_zero hc' (by exact_mod_cast hs)
  have h1 : C (matQ s * matQ g * (matQ s)⁻¹) := by
    have h := hC.smul _ _ (inv_ne_zero hcd) hgen
    rwa [hMc, smul_smul, inv_mul_cancel₀ hcd, one_smul] at h
  have hm1 : C (matQ s * (matQ g)⁻¹ * (matQ s)⁻¹) := by
    apply hinv _ (c' * detM s) hcd
    rw [hMc, Matrix.mul_smul]
    congr 1
    have e1 : (matQ s)⁻¹ * matQ s = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hsd)
    have e2 : (matQ g)⁻¹ * matQ g = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hgd)
    have e3 : matQ s * (matQ s)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hsd)
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (matQ s)⁻¹ (matQ s), e1, Matrix.one_mul, ← Matrix.mul_assoc (matQ g)⁻¹,
      e2, Matrix.one_mul, e3]
  apply pow_closedG hC (matQ s) hsd E hE0 hEadd
  · rw [hE1, Matrix.mul_smul, Matrix.smul_mul]; exact hC.smul _ _ hc h1
  · rw [hEm1, Matrix.mul_smul, Matrix.smul_mul]; exact hC.smul _ _ (inv_ne_zero hc) hm1

open MonsterCN.LocalGen in
theorem wordQG {C : M2 → Prop} (hC : Clo C) (σ : M2) (hσ : σ.det ≠ 0)
    (hU : ∀ n : ℤ, C (σ * eU (n : ℚ) * σ⁻¹)) (hL : ∀ n : ℤ, C (σ * eL (n : ℚ) * σ⁻¹)) :
    ∀ w : List (Bool × ℤ), C (σ * wordQ (w.map fun y => (y.1, (y.2 : ℚ))) * σ⁻¹)
  | [] => by
    simp only [List.map_nil, wordQ, Matrix.mul_one,
      Matrix.mul_nonsing_inv σ (isUnit_iff_ne_zero.mpr hσ)]
    exact hC.one
  | (b, x) :: w => by
    simp only [List.map_cons, wordQ]
    rw [conj_mul σ _ _ hσ]
    refine hC.mul _ _ (wordQG hC σ hσ hU hL w) ?_
    split_ifs
    · exact hU x
    · exact hL x

open MonsterCN.LocalGen MonsterCN.EdgeGen in
theorem wordIG {C : M2 → Prop} (hC : Clo C) (σ : M2) (hσ : σ.det ≠ 0) (u : ℚ)
    (hU : ∀ n : ℤ, C (σ * eU ((p : ℚ) * n) * σ⁻¹)) (hL : ∀ n : ℤ, C (σ * eL (n : ℚ) * σ⁻¹))
    (hD : ∀ k : ℤ, C (σ * eD u k * σ⁻¹)) :
    ∀ w : List ((Bool × ℤ) ⊕ ℤ), C (σ * wordI p u (toQ w) * σ⁻¹)
  | [] => by
    simp only [toQ, List.map_nil, wordI, Matrix.mul_one,
      Matrix.mul_nonsing_inv σ (isUnit_iff_ne_zero.mpr hσ)]
    exact hC.one
  | Sum.inl (b, x) :: w => by
    have ih := wordIG hC σ hσ u hU hL hD w
    simp only [toQ, List.map_cons, wordI] at ih ⊢
    rw [conj_mul σ _ _ hσ]
    refine hC.mul _ _ ih ?_
    split_ifs
    · exact hU x
    · exact hL x
  | Sum.inr k :: w => by
    have ih := wordIG hC σ hσ u hU hL hD w
    simp only [toQ, List.map_cons, wordI] at ih ⊢
    rw [conj_mul σ _ _ hσ]
    exact hC.mul _ _ ih (hD k)

section Tuples

theorem nfB_spec {q : ℕ} [hq : Fact q.Prime] (x : V) (h : CentreData.nfB q x = true) : NF q x := by
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast hq.out.ne_zero
  have hq0' : (0 : ℚ) < q := by exact_mod_cast hq.out.pos
  simp only [CentreData.nfB, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq]
    at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩
  · split_ifs at h2 with hae
    · have hB : (x.B : ℚ) < (q : ℚ) ^ (x.a + (x.e : ℤ)).toNat := by exact_mod_cast of_decide_eq_true h2
      rw [← zpow_natCast, Int.toNat_of_nonneg hae, zpow_add₀ hq0, zpow_natCast] at hB
      rw [div_lt_iff₀ (pow_pos hq0' _)]; exact hB
    · have : x.B = 0 := by simpa using h2
      rw [this]; simp [zpow_pos hq0']
  · rcases h1 with h | h
    · exact Or.inl h
    · exact Or.inr fun hd => h (Nat.eq_zero_of_dvd_of_lt hd (by omega) |> fun _ => Nat.mod_eq_zero_of_dvd hd)

/-- The orbit tuple of `o`. -/
def tup (d : CD) (o : ℕ) : List (V × V) := (List.range d.S.length).map (lpt d o)

/-- At prime index `j`, `X` maps orbit tuples to orbit tuples, other coordinates fixed. -/
def TupClosed (d : CD) (j : ℕ) (X : M2) : Prop :=
  ∀ o < d.O.length, ∃ o' < d.O.length, PEq (d.S.getD j 0) X (lpt d o j) (lpt d o' j) ∧
    ∀ k < d.S.length, k ≠ j → lpt d o' k = lpt d o k

theorem tup_clo (d : CD) (j : ℕ) [Fact (d.S.getD j 0).Prime] : Clo (TupClosed d j) where
  one := fun o ho => ⟨o, ho, ⟨by rw [Matrix.one_mul]; exact LEq.refl _,
    by rw [Matrix.one_mul]; exact LEq.refl _⟩, fun _ _ _ => rfl⟩
  mul := by
    intro X Y hX hY o ho
    obtain ⟨o1, ho1, h1, e1⟩ := hX o ho
    obtain ⟨o2, ho2, h2, e2⟩ := hY o1 ho1
    exact ⟨o2, ho2, h1.comp h2, fun k hk hkj => (e2 k hk hkj).trans (e1 k hk hkj)⟩
  smul := by
    intro X c hc hX o ho
    obtain ⟨o1, ho1, ⟨h1, h2⟩, e1⟩ := hX o ho
    exact ⟨o1, ho1, ⟨by rw [Matrix.smul_mul]; exact (LEq.smul hc).trans h1,
      by rw [Matrix.smul_mul]; exact (LEq.smul hc).trans h2⟩, e1⟩

end Tuples

section Gens

theorem getD_range_map {α : Type*} (n j : ℕ) (f : ℕ → α) (x : α) (hj : j < n) :
    ((List.range n).map f).getD j x = f j := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]; rfl

/-- **Orbit permutations, coordinate-wise.** -/
theorem perm_sem (d : CD) (gi : ℕ) (h : chkPermG d gi = true) (o : ℕ) (ho : o < d.O.length)
    (j : ℕ) (hj : j < d.S.length) :
    BlockCert.ap (d.operm.getD gi []) o < d.O.length ∧
      lpt d (BlockCert.ap (d.operm.getD gi []) o) j =
        (d.loc.getD j []).getD
          (if ((d.lperm.getD gi []).getD j []).isEmpty then (d.O.getD o []).getD j 0
           else ((d.lperm.getD gi []).getD j []).getD ((d.O.getD o []).getD j 0) 0) (dV, dV) := by
  simp only [chkPermG, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at h
  obtain ⟨-, hall⟩ := h
  obtain ⟨hlt, heq⟩ := hall o ho
  refine ⟨hlt, ?_⟩
  simp only [lpt, BlockCert.ap]
  rw [heq, img, getD_range_map _ _ _ _ hj]

/-- Data extracted from `chkCentre` and `wellOK`. -/
structure Good (d : CD) : Prop where
  loc : ∀ gi < d.gens.length, chkLocG d gi = true
  perm : ∀ gi < d.gens.length, chkPermG d gi = true
  nf : ∀ j < d.S.length, ∀ a ∈ d.loc.getD j [], CentreData.nfB (d.S.getD j 0) a.1 = true ∧
    CentreData.nfB (d.S.getD j 0) a.2 = true
  orng : ∀ o < d.O.length, ∀ j < d.S.length, (d.O.getD o []).getD j 0 < (d.loc.getD j []).length
  olen : ∀ o < d.O.length, (d.O.getD o []).length = d.S.length

theorem lpt_mem (d : CD) (hg : Good d) (o : ℕ) (ho : o < d.O.length) (j : ℕ) (hj : j < d.S.length) :
    lpt d o j ∈ d.loc.getD j [] := by
  have hi := hg.orng o ho j hj
  have key : ∀ {α : Type} (l : List α) (i : ℕ) (x : α), i < l.length → l.getD i x ∈ l := by
    intro α l i x h
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
    exact List.getElem_mem h
  exact key _ _ _ hi

theorem lpt_nf (d : CD) (hg : Good d) (o : ℕ) (ho : o < d.O.length) (j : ℕ) (hj : j < d.S.length)
    [Fact (d.S.getD j 0).Prime] : NFP (d.S.getD j 0) (lpt d o j) := by
  obtain ⟨h1, h2⟩ := hg.nf j hj _ (lpt_mem d hg o ho j hj)
  exact ⟨nfB_spec _ h1, nfB_spec _ h2⟩

/-- A local generator moves only its own coordinate, by `lact`. -/
theorem gen_step (d : CD) (hg : Good d) (gi : ℕ) (hgi : gi < d.gens.length) (j : ℕ)
    (hj : j < d.S.length) (hloc : CentreData.localAt d gi j = true) (o : ℕ) (ho : o < d.O.length) :
    BlockCert.ap (d.operm.getD gi []) o < d.O.length ∧
      lpt d (BlockCert.ap (d.operm.getD gi []) o) j =
        lact (d.S.getD j 0) (CentreData.genMat d gi j) (lpt d o j) ∧
      ∀ k < d.S.length, k ≠ j → lpt d (BlockCert.ap (d.operm.getD gi []) o) k = lpt d o k := by
  have hp := perm_sem d gi (hg.perm gi hgi) o ho
  have hl := hg.loc gi hgi
  simp only [chkLocG, List.all_eq_true, List.mem_range] at hl
  simp only [CentreData.localAt, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, beq_iff_eq, Option.isSome_iff_exists, Option.isNone_iff_eq_none] at hloc
  obtain ⟨⟨M, hM⟩, hother⟩ := hloc
  refine ⟨(hp j hj).1, ?_, ?_⟩
  · have hlj := hl j hj
    rw [hM] at hlj
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hlj
    obtain ⟨hlen, hact⟩ := hlj
    have hi := hg.orng o ho j hj
    have hne : ((d.lperm.getD gi []).getD j []).isEmpty = false := by
      rw [List.isEmpty_eq_false_iff, ← List.length_pos_iff]; omega
    rw [(hp j hj).2, hne, if_neg (by simp), CentreData.genMat, hM]
    simp only [Option.getD_some]
    exact (hact _ hi).symm
  · intro k hk hkj
    have hlk := hl k hk
    have hnone : (d.gens.getD gi []).getD k none = none := by
      rcases hother k hk with h | h
      · exact absurd h hkj
      · exact h
    rw [hnone] at hlk
    simp only [List.isEmpty_iff] at hlk
    have he : ((d.lperm.getD gi []).getD k []).isEmpty = true := by rw [hlk]; rfl
    rw [(hp k hk).2, he, if_pos rfl]
    rfl

end Gens

section GenClosed

theorem tup_gen (d : CD) (hg : Good d) (gi : ℕ) (hgi : gi < d.gens.length) (j : ℕ)
    (hj : j < d.S.length) (hloc : CentreData.localAt d gi j = true) [Fact (d.S.getD j 0).Prime]
    (hM : detM (CentreData.genMat d gi j) ≠ 0) :
    TupClosed d j (matQ (CentreData.genMat d gi j)) := by
  intro o ho
  obtain ⟨hlt, hj', hk⟩ := gen_step d hg gi hgi j hj hloc o ho
  refine ⟨_, hlt, ?_, hk⟩
  rw [hj']
  exact ⟨act_LEq _ hM _, act_LEq _ hM _⟩

theorem tup_gen_inv (d : CD) (hg : Good d) (gi : ℕ) (hgi : gi < d.gens.length) (j : ℕ)
    (hj : j < d.S.length) (hloc : CentreData.localAt d gi j = true) [Fact (d.S.getD j 0).Prime]
    (hM : detM (CentreData.genMat d gi j) ≠ 0) (B : M2) (c : ℚ) (hc : c ≠ 0)
    (hB : B * matQ (CentreData.genMat d gi j) = c • (1 : M2)) : TupClosed d j B := by
  classical
  set M := CentreData.genMat d gi j with hMdef
  set q := d.S.getD j 0
  set n := d.S.length
  let F : List (V × V) → List (V × V) := fun t =>
    (List.range n).map fun k => if k = j then lact q M (t.getD k (dV, dV)) else t.getD k (dV, dV)
  have hF : ∀ o < d.O.length, F (tup d o) = tup d (BlockCert.ap (d.operm.getD gi []) o) := by
    intro o ho
    obtain ⟨-, hj', hk⟩ := gen_step d hg gi hgi j hj hloc o ho
    apply List.map_congr_left
    intro k hkm
    have hkn : k < n := List.mem_range.mp hkm
    have e : (tup d o).getD k (dV, dV) = lpt d o k := getD_range_map _ _ _ _ hkn
    rw [e]
    split_ifs with hkj
    · subst hkj; exact hj'.symm
    · exact (hk k hkn hkj).symm
  set T : Finset (List (V × V)) := ((List.range d.O.length).map (tup d)).toFinset with hT
  have hmem : ∀ o < d.O.length, tup d o ∈ T := fun o ho => by
    rw [hT, List.mem_toFinset]; exact List.mem_map.mpr ⟨o, List.mem_range.mpr ho, rfl⟩
  have hmem' : ∀ t ∈ T, ∃ o < d.O.length, t = tup d o := by
    intro t ht
    rw [hT, List.mem_toFinset] at ht
    obtain ⟨o, ho, rfl⟩ := List.mem_map.mp ht
    exact ⟨o, List.mem_range.mp ho, rfl⟩
  have hmaps : Set.MapsTo F (T : Set (List (V × V))) (T : Set (List (V × V))) := by
    intro t ht
    obtain ⟨o, ho, rfl⟩ := hmem' t ht
    rw [hF o ho]
    exact hmem _ (gen_step d hg gi hgi j hj hloc o ho).1
  have hinj : Set.InjOn F (T : Set (List (V × V))) := by
    intro t1 ht1 t2 ht2 he
    obtain ⟨o1, ho1, rfl⟩ := hmem' t1 ht1
    obtain ⟨o2, ho2, rfl⟩ := hmem' t2 ht2
    apply List.map_congr_left
    intro k hkm
    have hkn : k < n := List.mem_range.mp hkm
    have e := congrArg (fun l => l.getD k (dV, dV)) he
    simp only [F] at e
    rw [getD_range_map _ _ _ _ hkn, getD_range_map _ _ _ _ hkn] at e
    have e1 : (tup d o1).getD k (dV, dV) = lpt d o1 k := getD_range_map _ _ _ _ hkn
    have e2 : (tup d o2).getD k (dV, dV) = lpt d o2 k := getD_range_map _ _ _ _ hkn
    rw [e1, e2] at e
    split_ifs at e with hkj
    · subst hkj
      exact lact_inj M hM (lpt_nf d hg o1 ho1 k hj) (lpt_nf d hg o2 ho2 k hj) e
    · exact e
  have hsurj := Finset.surjOn_of_injOn_of_card_le F hmaps hinj le_rfl
  intro o ho
  obtain ⟨t, ht, hFt⟩ := hsurj (hmem o ho)
  obtain ⟨o'', ho'', rfl⟩ := hmem' t ht
  refine ⟨o'', ho'', ?_, ?_⟩
  · have e := congrArg (fun l => l.getD j (dV, dV)) hFt
    simp only [F] at e
    rw [getD_range_map _ _ _ _ hj, if_pos rfl,
      show (tup d o'').getD j (dV, dV) = lpt d o'' j from getD_range_map _ _ _ _ hj,
      show (tup d o).getD j (dV, dV) = lpt d o j from getD_range_map _ _ _ _ hj] at e
    rw [← e]
    have key : ∀ v : V, LEq q (B * latt q (act q M v)) (latt q v) := by
      intro v
      have h1 := (act_LEq (p := q) M hM v).mul_left B
      rw [← Matrix.mul_assoc, hB, Matrix.smul_mul, Matrix.one_mul] at h1
      exact h1.symm.trans (LEq.smul hc)
    exact ⟨key _, key _⟩
  · intro k hk hkj
    have e := congrArg (fun l => l.getD k (dV, dV)) hFt
    simp only [F] at e
    rw [getD_range_map _ _ _ _ hk, if_neg hkj,
      show (tup d o'').getD k (dV, dV) = lpt d o'' k from getD_range_map _ _ _ _ hk,
      show (tup d o).getD k (dV, dV) = lpt d o k from getD_range_map _ _ _ _ hk] at e
    exact e

end GenClosed

section Ball

open MonsterCN.Serre

variable {q : ℕ} [hq : Fact q.Prime]

theorem pint_scale (z : ℚ) (K : ℕ) (hK : z ≠ 0 → -val q z ≤ K) : PInt q ((q : ℚ) ^ K * z) := by
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast hq.out.ne_zero
  by_cases hz : z = 0
  · rw [hz, mul_zero]; exact PInt.zero
  · apply pint_of_val (mul_ne_zero (pow_ne_zero _ hq0) hz)
    rw [val_mul (pow_ne_zero _ hq0) hz, ← zpow_natCast, val_zpow]
    have := hK hz; omega

/-- **Ball lemma.** Every lattice, suitably rescaled, lies in a ball around the centre `σ`. -/
theorem ball (σ Y : M2) (hσ : σ.det ≠ 0) (hY : Y.det ≠ 0) :
    ∃ c : ℚ, c ≠ 0 ∧ ∃ N : ℕ, (∀ i j, PInt q ((σ⁻¹ * (c • Y)) i j)) ∧
      ∀ N' : ℕ, N ≤ N' → ∀ i j, PInt q ((q : ℚ) ^ N' * (σ⁻¹ * (c • Y))⁻¹ i j) := by
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast hq.out.ne_zero
  set Z := σ⁻¹ * Y with hZ
  have hσi : σ⁻¹.det ≠ 0 := by
    have : σ⁻¹.det * σ.det = 1 := by
      rw [← Matrix.det_mul, Matrix.nonsing_inv_mul σ (isUnit_iff_ne_zero.mpr hσ), Matrix.det_one]
    exact left_ne_zero_of_mul_eq_one this
  have hZd : Z.det ≠ 0 := by rw [hZ, Matrix.det_mul]; exact mul_ne_zero hσi hY
  set K : ℕ := (-val q (Z 0 0)).toNat + (-val q (Z 0 1)).toNat + (-val q (Z 1 0)).toNat +
    (-val q (Z 1 1)).toNat with hKdef
  set c : ℚ := (q : ℚ) ^ K with hc
  have hc0 : c ≠ 0 := pow_ne_zero _ hq0
  have hcZ : σ⁻¹ * (c • Y) = c • Z := by rw [Matrix.mul_smul]
  have bound : ∀ i j, -val q (Z i j) ≤ (K : ℤ) := by
    intro i j
    have h00 := Int.self_le_toNat (-val q (Z 0 0))
    have h01 := Int.self_le_toNat (-val q (Z 0 1))
    have h10 := Int.self_le_toNat (-val q (Z 1 0))
    have h11 := Int.self_le_toNat (-val q (Z 1 1))
    have hK : (K : ℤ) = ((-val q (Z 0 0)).toNat : ℤ) + ((-val q (Z 0 1)).toNat : ℤ) +
        ((-val q (Z 1 0)).toNat : ℤ) + ((-val q (Z 1 1)).toNat : ℤ) := by
      rw [hKdef]; push_cast; ring
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] <;> omega
  have hent : ∀ i j, PInt q ((c • Z) i j) := by
    intro i j
    rw [Matrix.smul_apply, smul_eq_mul, hc]
    exact pint_scale _ _ (fun _ => bound i j)
  have hcZd : (c • Z).det ≠ 0 := by
    rw [Matrix.det_smul]; exact mul_ne_zero (pow_ne_zero _ hc0) hZd
  refine ⟨c, hc0, (val q (c • Z).det).toNat, by rw [hcZ]; exact hent, ?_⟩
  intro N' hN' i j
  rw [hcZ, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, Matrix.adjugate_fin_two,
    smul_eq_mul, ← mul_assoc]
  have hd : PInt q ((q : ℚ) ^ N' * ((c • Z).det)⁻¹) := by
    apply pint_of_val (mul_ne_zero (pow_ne_zero _ hq0) (inv_ne_zero hcZd))
    rw [val_mul (pow_ne_zero _ hq0) (inv_ne_zero hcZd), val_inv hcZd, ← zpow_natCast, val_zpow]
    omega
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.empty_val',
      Matrix.cons_val_fin_one] <;>
    first | exact hd.mul (hent _ _) | exact hd.mul (hent _ _).neg

/-- A uniform radius for a finite list of lattices. -/
theorem ball_list (σ : M2) (hσ : σ.det ≠ 0) (Ys : List M2) (hY : ∀ Y ∈ Ys, Y.det ≠ 0) :
    ∃ N : ℕ, ∀ Y ∈ Ys, ∃ c : ℚ, c ≠ 0 ∧ (∀ i j, PInt q ((σ⁻¹ * (c • Y)) i j)) ∧
      ∀ i j, PInt q ((q : ℚ) ^ N * (σ⁻¹ * (c • Y))⁻¹ i j) := by
  induction Ys with
  | nil => exact ⟨0, fun Y hY => by simp at hY⟩
  | cons Y0 Ys ih =>
    obtain ⟨N1, h1⟩ := ih (fun Y hY' => hY Y (List.mem_cons_of_mem _ hY'))
    obtain ⟨c0, hc0, N0, h0a, h0b⟩ := ball (q := q) σ Y0 hσ (hY Y0 (List.mem_cons_self))
    refine ⟨max N0 N1, fun Y hYm => ?_⟩
    rcases List.mem_cons.mp hYm with rfl | hYm
    · exact ⟨c0, hc0, h0a, h0b _ (le_max_left _ _)⟩
    · obtain ⟨c, hc, ha, hb⟩ := h1 Y hYm
      refine ⟨c, hc, ha, fun i j => ?_⟩
      have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast hq.out.ne_zero
      have : (q : ℚ) ^ max N0 N1 * (σ⁻¹ * (c • Y))⁻¹ i j =
          (q : ℚ) ^ (max N0 N1 - N1) * ((q : ℚ) ^ N1 * (σ⁻¹ * (c • Y))⁻¹ i j) := by
        rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (le_max_right _ _)]
      rw [this]; exact ((PInt.natCast q).pow _).mul (hb i j)

end Ball

section SLTup

open MonsterCN.LocalGen MonsterCN.EdgeGen

theorem latt_dV (q : ℕ) : latt q dV = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [latt, dV]

theorem latt_v1 (q : ℕ) : latt q ⟨1, 0, 0⟩ = !![(q : ℚ), 0; 0, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [latt]

theorem det_ne_of_propto {M s g : Mat} (hs : detM s ≠ 0) (hg : detM g ≠ 0)
    (h : CentreData.propto M (CentreData.conjOf s g) = true) : detM M ≠ 0 := by
  obtain ⟨c, hc, hMc⟩ := propto_sound h
  have hsd : (matQ s).det ≠ 0 := by rw [matQ_det]; exact_mod_cast hs
  have hgd : (matQ g).det ≠ 0 := by rw [matQ_det]; exact_mod_cast hg
  have : (matQ M).det ≠ 0 := by
    rw [hMc, conjOf_matQ s g hs, Matrix.det_smul, Matrix.det_smul, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    simp only [Fintype.card_fin]
    exact mul_ne_zero (pow_ne_zero _ hc) (mul_ne_zero (pow_ne_zero _ (by exact_mod_cast hs))
      (mul_ne_zero (mul_ne_zero hsd hgd) (inv_ne_zero hsd)))
  rw [matQ_det] at this; exact_mod_cast this

/-- From `sigOK`: a local generator proportional to `σ g σ⁻¹` gives the closure of the family. -/
theorem std_family (d : CD) (hg : Good d) (j : ℕ) (hj : j < d.S.length)
    [Fact (d.S.getD j 0).Prime] (s0 g : Mat) (hs0 : detM s0 ≠ 0) (hgd : detM g ≠ 0)
    (hex : ∃ gi < d.gens.length, CentreData.localAt d gi j = true ∧
      CentreData.propto (CentreData.genMat d gi j) (CentreData.conjOf s0 g) = true)
    (E : ℤ → M2) (hE0 : E 0 = 1) (hEadd : ∀ a b, E (a + b) = E a * E b) (c : ℚ) (hc : c ≠ 0)
    (hE1 : E 1 = c • matQ g) (hEm1 : E (-1) = c⁻¹ • (matQ g)⁻¹) :
    ∀ n : ℤ, TupClosed d j (matQ s0 * E n * (matQ s0)⁻¹) := by
  obtain ⟨gi, hgi, hloc, hprop⟩ := hex
  have hM := det_ne_of_propto hs0 hgd hprop
  exact familyG (tup_clo d j) (CentreData.genMat d gi j) s0 g hs0 hgd
    (tup_gen d hg gi hgi j hj hloc hM)
    (fun B c' hc' hB => tup_gen_inv d hg gi hgi j hj hloc hM B c' hc' hB)
    hprop E hE0 hEadd c hc hE1 hEm1

end SLTup

section SLTup2

open MonsterCN.LocalGen MonsterCN.EdgeGen

/-- From `LEq (s X) (Y X)` on scaled representatives to the class action on table pairs. -/
theorem tup_transfer (d : CD) (j : ℕ) [Fact (d.S.getD j 0).Prime] (s Y : M2)
    (hY : TupClosed d j Y)
    (hsY : ∀ o < d.O.length, LEq (d.S.getD j 0) (s * latt (d.S.getD j 0) (lpt d o j).1)
        (Y * latt (d.S.getD j 0) (lpt d o j).1) ∧
      LEq (d.S.getD j 0) (s * latt (d.S.getD j 0) (lpt d o j).2)
        (Y * latt (d.S.getD j 0) (lpt d o j).2)) : TupClosed d j s := by
  intro o ho
  obtain ⟨o', ho', ⟨h1, h2⟩, hk⟩ := hY o ho
  exact ⟨o', ho', ⟨(hsY o ho).1.trans h1, (hsY o ho).2.trans h2⟩, hk⟩

/-- Cancelling a nonzero scalar on both sides of `LEq`. -/
theorem LEq_unscale {q : ℕ} [Fact q.Prime] {A B : M2} {c : ℚ} (hc : c ≠ 0)
    (h : LEq q (c • A) (c • B)) : LEq q A B :=
  (LEq.smul hc).symm.trans (h.trans (LEq.smul hc))

/-- The ball hypotheses for all table vertices give the word action on orbit pairs. -/
theorem word_on_table (d : CD) (hg : Good d) (j : ℕ) (hj : j < d.S.length)
    [Fact (d.S.getD j 0).Prime] (σ s W : M2) (N : ℕ)
    (hN : ∀ Y ∈ (d.loc.getD j []).flatMap (fun pr => [latt (d.S.getD j 0) pr.1,
        latt (d.S.getD j 0) pr.2]),
      ∃ c : ℚ, c ≠ 0 ∧ (∀ i k, PInt (d.S.getD j 0) ((σ⁻¹ * (c • Y)) i k)) ∧
        ∀ i k, PInt (d.S.getD j 0) (((d.S.getD j 0 : ℕ) : ℚ) ^ N * (σ⁻¹ * (c • Y))⁻¹ i k))
    (hw : ∀ X : M2, X.det ≠ 0 → (∀ i k, PInt (d.S.getD j 0) ((σ⁻¹ * X) i k)) →
      (∀ i k, PInt (d.S.getD j 0) (((d.S.getD j 0 : ℕ) : ℚ) ^ N * (σ⁻¹ * X)⁻¹ i k)) →
      LEq (d.S.getD j 0) (s * X) (σ * W * σ⁻¹ * X)) :
    ∀ o < d.O.length, LEq (d.S.getD j 0) (s * latt (d.S.getD j 0) (lpt d o j).1)
        (σ * W * σ⁻¹ * latt (d.S.getD j 0) (lpt d o j).1) ∧
      LEq (d.S.getD j 0) (s * latt (d.S.getD j 0) (lpt d o j).2)
        (σ * W * σ⁻¹ * latt (d.S.getD j 0) (lpt d o j).2) := by
  have hq0 : ((d.S.getD j 0 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : (d.S.getD j 0).Prime).ne_zero
  have one : ∀ v : V, latt (d.S.getD j 0) v ∈ (d.loc.getD j []).flatMap
      (fun pr => [latt (d.S.getD j 0) pr.1, latt (d.S.getD j 0) pr.2]) →
      LEq (d.S.getD j 0) (s * latt (d.S.getD j 0) v) (σ * W * σ⁻¹ * latt (d.S.getD j 0) v) := by
    intro v hv
    obtain ⟨c, hc, ha, hb⟩ := hN _ hv
    have hvd : (latt (d.S.getD j 0) v).det ≠ 0 := by
      rw [latt, Matrix.det_fin_two_of]; simp only [mul_one, mul_zero, sub_zero]
      exact zpow_ne_zero _ hq0
    have hcd : (c • latt (d.S.getD j 0) v).det ≠ 0 := by
      rw [Matrix.det_smul]; exact mul_ne_zero (pow_ne_zero _ hc) hvd
    have h := hw _ hcd ha hb
    rw [Matrix.mul_smul, Matrix.mul_smul] at h
    exact LEq_unscale hc h
  intro o ho
  have hm := lpt_mem d hg o ho j hj
  refine ⟨one _ ?_, one _ ?_⟩
  · exact List.mem_flatMap.mpr ⟨_, hm, by simp⟩
  · exact List.mem_flatMap.mpr ⟨_, hm, by simp⟩

end SLTup2

section SLTup3

open MonsterCN.LocalGen MonsterCN.EdgeGen

theorem matQ_T : matQ (1, 1, 0, 1) = eU 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matQ, eU]
theorem matQ_L : matQ (1, 0, 1, 1) = eL 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matQ, eL]
theorem matQ_Tp (q : ℕ) : matQ (1, (q : ℤ), 0, 1) = eU (q : ℚ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matQ, eU]

/-- **The determinant-one part of the stabiliser preserves orbit tuples** (one prime). -/
theorem sl_tup (d : CD) (hg : Good d) (sig : List Mat) (hsig : CentreData.sigOK d sig = true)
    (j : ℕ) (hj : j < d.S.length) [hq : Fact (d.S.getD j 0).Prime]
    (hpu : ¬ (d.S.getD j 0) ∣ CentreData.unitOf (d.S.getD j 0))
    (hprim : EdgeGen.primCheck (d.S.getD j 0) (CentreData.unitOf (d.S.getD j 0)) = true)
    (s : M2) (hs : s.det = 1)
    (hfix : ∀ v ∈ d.centre.getD j [], LEq (d.S.getD j 0) (s * latt (d.S.getD j 0) v)
      (latt (d.S.getD j 0) v)) :
    TupClosed d j s := by
  set q := d.S.getD j 0 with hqdef
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast hq.out.ne_zero
  set s0 := sig.getD j (1, 0, 0, 1) with hs0def
  set σ := matQ s0 with hσdef
  simp only [CentreData.sigOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    bne_iff_ne, ne_eq] at hsig
  obtain ⟨-, hall⟩ := hsig
  obtain ⟨⟨hdet0, hcen⟩, hstd⟩ := hall j hj
  have hs0 : detM s0 ≠ 0 := hdet0
  have hσ : σ.det ≠ 0 := by rw [hσdef, matQ_det]; exact_mod_cast hs0
  have hex : ∀ g ∈ CentreData.stdGens q ((d.centre.getD j []).length == 2),
      ∃ gi < d.gens.length, CentreData.localAt d gi j = true ∧
        CentreData.propto (CentreData.genMat d gi j) (CentreData.conjOf s0 g) = true := by
    intro g hgm
    have := hstd g hgm
    simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true] at this
    obtain ⟨gi, hgi, h1, h2⟩ := this
    exact ⟨gi, hgi, h1, h2⟩
  have hE0U : ∀ x : ℚ, eU (0 * x) = 1 := by
    intro x; ext i k; fin_cases i <;> fin_cases k <;> simp [eU]
  have hE0L : eL ((0 : ℤ) : ℚ) = 1 := by ext i k; fin_cases i <;> fin_cases k <;> simp [eL]
  set tab := d.loc.getD j []
  have hYs : ∀ Y ∈ tab.flatMap (fun pr => [latt q pr.1, latt q pr.2]), Y.det ≠ 0 := by
    intro Y hY
    obtain ⟨pr, -, hpr⟩ := List.mem_flatMap.mp hY
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpr
    rcases hpr with rfl | rfl <;>
      (rw [latt, Matrix.det_fin_two_of]; simp only [mul_one, mul_zero, sub_zero];
       exact zpow_ne_zero _ hq0)
  obtain ⟨N, hN⟩ := ball_list (q := q) σ hσ _ hYs
  have hL1 : ∀ n : ℤ, (d.centre.getD j []).length = 2 ∨ True →
      ((1, 0, 1, 1) : Mat) ∈ CentreData.stdGens q ((d.centre.getD j []).length == 2) →
      TupClosed d j (σ * eL (n : ℚ) * σ⁻¹) := by
    intro n _ hm
    exact std_family d hg j hj s0 (1, 0, 1, 1) hs0 (by decide) (hex _ hm)
      (fun n => eL (n : ℚ)) (by ext i k; fin_cases i <;> fin_cases k <;> simp [eL])
      (fun a b => by push_cast; exact eL_add _ _) 1 one_ne_zero
      (by rw [one_smul, matQ_L]; simp) (by rw [inv_one, one_smul, matQ_L, eL_inv]; simp) n
  by_cases hedge : (d.centre.getD j []).length = 2
  · -- edge centre
    have hstd : CentreData.stdGens q ((d.centre.getD j []).length == 2) =
        [(1, (q : ℤ), 0, 1), (1, 0, 1, 1),
          (((CentreData.unitOf q * CentreData.unitOf q : ℕ) : ℤ), 0, 0, 1)] := by
      rw [CentreData.stdGens, if_pos (beq_iff_eq.mpr hedge)]
    rw [if_pos hedge] at hcen
    simp only [Bool.and_eq_true, List.contains_iff_mem, bne_iff_ne, ne_eq] at hcen
    obtain ⟨⟨hm0, hm1⟩, hne⟩ := hcen
    set u := CentreData.unitOf q with hu
    have hu0 : (u : ℚ) ≠ 0 := by
      have : u ≠ 0 := by intro h0; apply hpu; rw [h0]; exact dvd_zero _
      exact_mod_cast this
    have hfix0 : LEq q (s * σ) σ := by
      have e := act_LEq (p := q) s0 hs0 dV
      rw [latt_dV, Matrix.mul_one] at e
      have := (e.mul_left s).trans ((hfix _ hm0).trans e.symm)
      exact this
    have hfix1 : LEq q (s * σ * !![(q : ℚ), 0; 0, 1]) (σ * !![(q : ℚ), 0; 0, 1]) := by
      have e := act_LEq (p := q) s0 hs0 ⟨1, 0, 0⟩
      rw [latt_v1] at e
      rw [Matrix.mul_assoc]
      exact (e.mul_left s).trans ((hfix _ hm1).trans e.symm)
    obtain ⟨w, hw⟩ := edge_word (p := q) u hpu (primCheck_spec hprim) N σ s hσ hs hfix0 hfix1
    have hUp : ∀ n : ℤ, TupClosed d j (σ * eU ((q : ℚ) * n) * σ⁻¹) := by
      intro n
      exact std_family d hg j hj s0 (1, (q : ℤ), 0, 1) hs0
        (by simp [detM]) (hex _ (by rw [hstd]; simp))
        (fun n => eU ((q : ℚ) * n)) (by ext i k; fin_cases i <;> fin_cases k <;> simp [eU])
        (fun a b => by rw [← eU_add]; push_cast; ring_nf) 1 one_ne_zero
        (by rw [one_smul, matQ_Tp]; simp) (by rw [inv_one, one_smul, matQ_Tp, eU_inv]; simp) n
    have hD : ∀ k : ℤ, TupClosed d j (σ * eD (u : ℚ) k * σ⁻¹) := by
      intro k
      have hg' : detM (((u * u : ℕ) : ℤ), 0, 0, 1) ≠ 0 := by
        have hu' : (u : ℤ) ≠ 0 := by exact_mod_cast hu0
        simp only [detM, mul_one, mul_zero, sub_zero]; push_cast
        exact mul_ne_zero hu' hu'
      exact std_family d hg j hj s0 _ hs0 hg' (hex _ (by rw [hstd]; simp))
        (fun k => eD (u : ℚ) k) (by ext i l; fin_cases i <;> fin_cases l <;> simp [eD])
        (fun a b => eD_add _ hu0 a b) (u : ℚ)⁻¹ (inv_ne_zero hu0)
        (by ext i l; fin_cases i <;> fin_cases l <;> simp [eD, matQ] <;> field_simp)
        (by
          rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.adjugate_fin_two]
          ext i l; fin_cases i <;> fin_cases l <;> simp [eD, matQ, Matrix.det_fin_two_of] <;>
            field_simp) k
    have hW := wordIG (tup_clo d j) σ hσ (u : ℚ) hUp (fun n => hL1 n (Or.inr trivial)
      (by rw [hstd]; simp)) hD w
    exact tup_transfer d j s _ hW (word_on_table d hg j hj σ s _ N hN (hw))
  · -- vertex centre
    have hstd : CentreData.stdGens q ((d.centre.getD j []).length == 2) =
        [(1, 1, 0, 1), (1, 0, 1, 1)] := by
      rw [CentreData.stdGens, if_neg (by rw [beq_iff_eq]; exact hedge)]
    rw [if_neg hedge] at hcen
    simp only [beq_iff_eq] at hcen
    have hm0 : act q s0 dV ∈ d.centre.getD j [] := by rw [hcen]; exact List.mem_singleton_self _
    have hfix0 : LEq q (s * σ) σ := by
      have e := act_LEq (p := q) s0 hs0 dV
      rw [latt_dV, Matrix.mul_one] at e
      exact (e.mul_left s).trans ((hfix _ hm0).trans e.symm)
    obtain ⟨w, hw⟩ := local_word (p := q) N σ s hσ hs hfix0
    have hU1 : ∀ n : ℤ, TupClosed d j (σ * eU (n : ℚ) * σ⁻¹) := by
      intro n
      exact std_family d hg j hj s0 (1, 1, 0, 1) hs0 (by decide) (hex _ (by rw [hstd]; simp))
        (fun n => eU (n : ℚ)) (by ext i k; fin_cases i <;> fin_cases k <;> simp [eU])
        (fun a b => by push_cast; exact eU_add _ _) 1 one_ne_zero
        (by rw [one_smul, matQ_T]; simp) (by rw [inv_one, one_smul, matQ_T, eU_inv]; simp) n
    have hW := wordQG (tup_clo d j) σ hσ hU1 (fun n => hL1 n (Or.inr trivial)
      (by rw [hstd]; simp)) w
    exact tup_transfer d j s _ hW (word_on_table d hg j hj σ s _ N hN (hw))

end SLTup3

end MonsterCN.Assembly
