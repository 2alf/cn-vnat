import MonsterCN.Assembly1

/-!
# Assembly, part 2: tables are closed under the local words

For a finite table `tab` of normal-form vertex pairs at `p`, closed under `lact p M` for an
invertible integer matrix `M`, the action of `M` permutes the table (`tab_surj`), so every integer
power of `M` (as a class action) maps table pairs to table pairs (`pow_act`).
-/

set_option linter.unusedSectionVars false

namespace MonsterCN.Assembly

open MonsterCN.Tree MonsterCN.TreeSpec MonsterCN.Classify MonsterCN.Link MonsterCN.FSComplete

variable {p : ℕ} [hp : Fact p.Prime]

/-- `act` by an invertible matrix is injective on normal forms. -/
theorem act_inj (M : Mat) (hM : detM M ≠ 0) {a b : V} (ha : NF p a) (hb : NF p b)
    (h : act p M a = act p M b) : a = b := by
  have hMd : (matQ M).det ≠ 0 := by rw [matQ_det]; exact_mod_cast hM
  have h1 := act_LEq (p := p) M hM a
  have h2 := act_LEq (p := p) M hM b
  rw [h] at h1
  -- `M a ≈ M b` ⇒ `a ≈ b`
  have h3 : LEq p (matQ M * latt p a) (matQ M * latt p b) := h1.trans h2.symm
  have h4 := h3.mul_left (matQ M)⁻¹
  simp only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hMd),
    Matrix.one_mul] at h4
  exact latt_inj ha hb h4

/-- A table pair: both members normal forms. -/
def NFP (p : ℕ) (a : V × V) : Prop := NF p a.1 ∧ NF p a.2

theorem lact_inj (M : Mat) (hM : detM M ≠ 0) {a b : V × V} (ha : NFP p a) (hb : NFP p b)
    (h : lact p M a = lact p M b) : a = b := by
  simp only [lact, Prod.mk.injEq] at h
  exact Prod.ext (act_inj M hM ha.1 hb.1 h.1) (act_inj M hM ha.2 hb.2 h.2)

/-- **Finite injective self-maps are onto.** -/
theorem tab_surj (M : Mat) (hM : detM M ≠ 0) (tab : List (V × V)) (hnf : ∀ a ∈ tab, NFP p a)
    (hcl : ∀ a ∈ tab, lact p M a ∈ tab) : ∀ b ∈ tab, ∃ a ∈ tab, lact p M a = b := by
  classical
  intro b hb
  have hinj : Set.InjOn (lact p M) (tab.toFinset : Set (V × V)) := by
    intro x hx y hy hxy
    simp only [Finset.coe_sort_coe, List.coe_toFinset, Set.mem_setOf_eq] at hx hy
    exact lact_inj M hM (hnf x hx) (hnf y hy) hxy
  have hmaps : Set.MapsTo (lact p M) (tab.toFinset : Set (V × V)) (tab.toFinset : Set (V × V)) := by
    intro x hx
    simp only [List.coe_toFinset, Set.mem_setOf_eq] at hx ⊢
    exact hcl x hx
  have hsurj := Finset.surjOn_of_injOn_of_card_le (lact p M) hmaps hinj le_rfl
  obtain ⟨a, ha, hab⟩ := hsurj (show b ∈ (tab.toFinset : Set (V × V)) by simpa using hb)
  exact ⟨a, by simpa using ha, hab⟩

/-! ## Class actions on a table -/

/-- `X` maps every table pair to a table pair (classes). -/
def TabClosed (p : ℕ) (tab : List (V × V)) (X : M2) : Prop := ∀ a ∈ tab, ∃ b ∈ tab, PEq p X a b

theorem PEq.comp {X Y : M2} {a b c : V × V} (h1 : PEq p X a b) (h2 : PEq p Y b c) :
    PEq p (Y * X) a c :=
  ⟨by rw [Matrix.mul_assoc]; exact (h1.1.mul_left Y).trans h2.1,
   by rw [Matrix.mul_assoc]; exact (h1.2.mul_left Y).trans h2.2⟩

theorem TabClosed.mul {tab : List (V × V)} {X Y : M2} (hX : TabClosed p tab X)
    (hY : TabClosed p tab Y) : TabClosed p tab (Y * X) := by
  intro a ha
  obtain ⟨b, hb, h1⟩ := hX a ha
  obtain ⟨c, hc, h2⟩ := hY b hb
  exact ⟨c, hc, h1.comp h2⟩

theorem TabClosed.smul {tab : List (V × V)} {X : M2} (hX : TabClosed p tab X) {c : ℚ}
    (hc : c ≠ 0) : TabClosed p tab (c • X) := by
  intro a ha
  obtain ⟨b, hb, h1, h2⟩ := hX a ha
  exact ⟨b, hb, by rw [Matrix.smul_mul]; exact (LEq.smul hc).trans h1,
    by rw [Matrix.smul_mul]; exact (LEq.smul hc).trans h2⟩

theorem TabClosed.one (tab : List (V × V)) : TabClosed p tab 1 :=
  fun a ha => ⟨a, ha, by rw [Matrix.one_mul]; exact LEq.refl _, by rw [Matrix.one_mul]; exact LEq.refl _⟩

theorem tab_of_gen (M : Mat) (hM : detM M ≠ 0) (tab : List (V × V))
    (hcl : ∀ a ∈ tab, lact p M a ∈ tab) : TabClosed p tab (matQ M) :=
  fun a ha => ⟨lact p M a, hcl a ha, act_LEq M hM a.1, act_LEq M hM a.2⟩

theorem tab_of_gen_inv (M : Mat) (hM : detM M ≠ 0) (tab : List (V × V))
    (hnf : ∀ a ∈ tab, NFP p a) (hcl : ∀ a ∈ tab, lact p M a ∈ tab)
    (B : M2) (c : ℚ) (hc : c ≠ 0) (hB : B * matQ M = c • (1 : M2)) : TabClosed p tab B := by
  intro b hb
  obtain ⟨a, ha, rfl⟩ := tab_surj M hM tab hnf hcl b hb
  have key : ∀ v : V, LEq p (B * latt p (act p M v)) (latt p v) := by
    intro v
    have h1 := (act_LEq (p := p) M hM v).mul_left B
    rw [← Matrix.mul_assoc, hB, Matrix.smul_mul, Matrix.one_mul] at h1
    exact h1.symm.trans (LEq.smul hc)
  exact ⟨a, ha, key a.1, key a.2⟩

theorem prop4 (a b : Fin 4 → ℤ) (hcr : ∀ i j, a i * b j = a j * b i) (ha : ∃ k, a k ≠ 0)
    (hb : ∃ k, b k ≠ 0) : ∃ c : ℚ, c ≠ 0 ∧ ∀ i, (a i : ℚ) = c * b i := by
  obtain ⟨k, hk⟩ := hb
  have hkq : (b k : ℚ) ≠ 0 := by exact_mod_cast hk
  refine ⟨(a k : ℚ) / b k, ?_, fun i => ?_⟩
  · intro h0
    obtain ⟨l, hl⟩ := ha
    have e := hcr l k
    have hak : a k = 0 := by
      have : (a k : ℚ) = 0 := by
        rcases div_eq_zero_iff.mp h0 with h | h
        · exact h
        · exact absurd h hkq
      exact_mod_cast this
    rw [hak, zero_mul] at e
    rcases mul_eq_zero.mp e with h | h
    · exact hl h
    · exact hk h
  · have e : (a i : ℚ) * b k = a k * b i := by exact_mod_cast hcr i k
    field_simp; linear_combination e

/-- `propto` means proportional rational matrices. -/
theorem propto_sound {A B : Mat} (h : CentreData.propto A B = true) :
    ∃ c : ℚ, c ≠ 0 ∧ matQ A = c • matQ B := by
  obtain ⟨a0, a1, a2, a3⟩ := A
  obtain ⟨b0, b1, b2, b3⟩ := B
  simp only [CentreData.propto, Bool.and_eq_true, List.any_eq_true, List.all_eq_true,
    List.mem_range, beq_iff_eq, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨x, hxA, hx0⟩, ⟨y, hyB, hy0⟩⟩, hcr⟩ := h
  set a : Fin 4 → ℤ := ![a0, a1, a2, a3] with hadef
  set b : Fin 4 → ℤ := ![b0, b1, b2, b3] with hbdef
  have hcr' : ∀ i j, a i * b j = a j * b i := by
    intro i j
    have := hcr i i.isLt j j.isLt
    fin_cases i <;> fin_cases j <;> simpa [hadef, hbdef] using this
  have ha : ∃ k, a k ≠ 0 := by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hxA
    rcases hxA with rfl | rfl | rfl | rfl
    · exact ⟨0, by simpa [hadef] using hx0⟩
    · exact ⟨1, by simpa [hadef] using hx0⟩
    · exact ⟨2, by simpa [hadef] using hx0⟩
    · exact ⟨3, by simpa [hadef] using hx0⟩
  have hb : ∃ k, b k ≠ 0 := by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hyB
    rcases hyB with rfl | rfl | rfl | rfl
    · exact ⟨0, by simpa [hbdef] using hy0⟩
    · exact ⟨1, by simpa [hbdef] using hy0⟩
    · exact ⟨2, by simpa [hbdef] using hy0⟩
    · exact ⟨3, by simpa [hbdef] using hy0⟩
  obtain ⟨c, hc, hab⟩ := prop4 a b hcr' ha hb
  refine ⟨c, hc, ?_⟩
  have h0 := hab 0; have h1 := hab 1; have h2 := hab 2; have h3 := hab 3
  simp [hadef, hbdef] at h0 h1 h2 h3
  ext i j; fin_cases i <;> fin_cases j <;> simp [matQ] <;> assumption

/-! ## Powers and words -/

theorem conj_mul (σ A B : M2) (hσ : σ.det ≠ 0) :
    σ * (A * B) * σ⁻¹ = (σ * A * σ⁻¹) * (σ * B * σ⁻¹) := by
  have h : σ⁻¹ * σ = 1 := Matrix.nonsing_inv_mul σ (isUnit_iff_ne_zero.mpr hσ)
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc σ⁻¹ σ, h, Matrix.one_mul]

theorem pow_closed (tab : List (V × V)) (σ : M2) (hσ : σ.det ≠ 0) (E : ℤ → M2)
    (hE0 : E 0 = 1) (hEadd : ∀ a b, E (a + b) = E a * E b)
    (h1 : TabClosed p tab (σ * E 1 * σ⁻¹)) (hm1 : TabClosed p tab (σ * E (-1) * σ⁻¹)) :
    ∀ n : ℤ, TabClosed p tab (σ * E n * σ⁻¹) := by
  intro n
  induction n using Int.induction_on with
  | zero =>
    rw [hE0, Matrix.mul_one, Matrix.mul_nonsing_inv σ (isUnit_iff_ne_zero.mpr hσ)]
    exact TabClosed.one tab
  | succ k ih =>
    rw [add_comm, hEadd, conj_mul σ _ _ hσ]; exact ih.mul h1
  | pred k ih =>
    rw [sub_eq_add_neg, add_comm, hEadd, conj_mul σ _ _ hσ]; exact ih.mul hm1

/-- `conjOf s g` is `det s · s g s⁻¹`. -/
theorem conjOf_matQ (s g : Mat) (hs : detM s ≠ 0) :
    matQ (CentreData.conjOf s g) = (detM s : ℚ) • (matQ s * matQ g * (matQ s)⁻¹) := by
  have hsd : (matQ s).det ≠ 0 := by rw [matQ_det]; exact_mod_cast hs
  rw [Matrix.inv_def, Matrix.adjugate_fin_two, Ring.inverse_eq_inv', matQ_det]
  obtain ⟨a, b, c, d⟩ := s
  obtain ⟨e, f, g', h'⟩ := g
  have hs' : (a : ℚ) * d - b * c ≠ 0 := by
    have : ((a * d - b * c : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hs
    push_cast at this; exact this
  have hs2 : (d : ℚ) * a - c * b ≠ 0 := by intro h; apply hs'; linarith
  have hs3 : -((c : ℚ) * b) + d * a ≠ 0 := by intro h; apply hs'; linarith
  have hs4 : -((b : ℚ) * c) + a * d ≠ 0 := by intro h; apply hs'; linarith
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [CentreData.conjOf, matMul, matQ, detM] <;>
    field_simp [hs', hs2, hs3, hs4] <;> ring

/-- A generator closes the table, and so do the conjugates of the standard generator and its
inverse. -/
theorem std_closed (tab : List (V × V)) (hnf : ∀ a ∈ tab, NFP p a) (M s g : Mat)
    (hM : detM M ≠ 0) (hs : detM s ≠ 0) (hg : detM g ≠ 0)
    (hcl : ∀ a ∈ tab, lact p M a ∈ tab) (hprop : CentreData.propto M (CentreData.conjOf s g) = true) :
    TabClosed p tab (matQ s * matQ g * (matQ s)⁻¹) ∧
      TabClosed p tab (matQ s * (matQ g)⁻¹ * (matQ s)⁻¹) := by
  obtain ⟨c, hc, hMc⟩ := propto_sound hprop
  rw [conjOf_matQ s g hs, smul_smul] at hMc
  have hsd : (matQ s).det ≠ 0 := by rw [matQ_det]; exact_mod_cast hs
  have hgd : (matQ g).det ≠ 0 := by rw [matQ_det]; exact_mod_cast hg
  have hcd : c * (detM s : ℚ) ≠ 0 := mul_ne_zero hc (by exact_mod_cast hs)
  constructor
  · have h := (tab_of_gen M hM tab hcl).smul (inv_ne_zero hcd)
    rwa [hMc, smul_smul, inv_mul_cancel₀ hcd, one_smul] at h
  · apply tab_of_gen_inv M hM tab hnf hcl _ (c * detM s) hcd
    rw [hMc, Matrix.mul_smul]
    congr 1
    have e1 : (matQ s)⁻¹ * matQ s = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hsd)
    have e2 : (matQ g)⁻¹ * matQ g = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hgd)
    have e3 : matQ s * (matQ s)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hsd)
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (matQ s)⁻¹ (matQ s), e1, Matrix.one_mul, ← Matrix.mul_assoc (matQ g)⁻¹,
      e2, Matrix.one_mul, e3]

open MonsterCN.LocalGen MonsterCN.EdgeGen in
theorem eU_add (a b : ℚ) : eU (a + b) = eU a * eU b := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [eU, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

open MonsterCN.LocalGen in
theorem eL_add (a b : ℚ) : eL (a + b) = eL a * eL b := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [eL, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

open MonsterCN.EdgeGen in
theorem eD_add (u : ℚ) (hu : u ≠ 0) (a b : ℤ) : eD u (a + b) = eD u a * eD u b := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [eD, Matrix.mul_apply, Fin.sum_univ_two, zpow_add₀ hu, neg_add] <;> ring

open MonsterCN.LocalGen in
theorem eU_inv (x : ℚ) : (eU x)⁻¹ = eU (-x) := by
  rw [Matrix.inv_eq_left_inv]; rw [← eU_add]; simp [eU]; ext i j; fin_cases i <;> fin_cases j <;> simp

open MonsterCN.LocalGen in
theorem eL_inv (x : ℚ) : (eL x)⁻¹ = eL (-x) := by
  rw [Matrix.inv_eq_left_inv]; rw [← eL_add]; simp [eL]; ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Closure of a whole family `E n` from the standard generator `E 1 = matQ g`. -/
theorem family_closed (tab : List (V × V)) (hnf : ∀ a ∈ tab, NFP p a) (M s g : Mat)
    (hM : detM M ≠ 0) (hs : detM s ≠ 0) (hg : detM g ≠ 0)
    (hcl : ∀ a ∈ tab, lact p M a ∈ tab) (hprop : CentreData.propto M (CentreData.conjOf s g) = true)
    (E : ℤ → M2) (hE0 : E 0 = 1) (hEadd : ∀ a b, E (a + b) = E a * E b) (c : ℚ) (hc : c ≠ 0)
    (hE1 : E 1 = c • matQ g) (hEm1 : E (-1) = c⁻¹ • (matQ g)⁻¹) :
    ∀ n : ℤ, TabClosed p tab (matQ s * E n * (matQ s)⁻¹) := by
  have hsd : (matQ s).det ≠ 0 := by rw [matQ_det]; exact_mod_cast hs
  obtain ⟨h1, hm1⟩ := std_closed tab hnf M s g hM hs hg hcl hprop
  apply pow_closed tab (matQ s) hsd E hE0 hEadd
  · rw [hE1, Matrix.mul_smul, Matrix.smul_mul]; exact h1.smul hc
  · rw [hEm1, Matrix.mul_smul, Matrix.smul_mul]; exact hm1.smul (inv_ne_zero hc)

open MonsterCN.LocalGen in
/-- Vertex words. -/
theorem wordQ_closed (tab : List (V × V)) (σ : M2) (hσ : σ.det ≠ 0)
    (hU : ∀ n : ℤ, TabClosed p tab (σ * eU (n : ℚ) * σ⁻¹))
    (hL : ∀ n : ℤ, TabClosed p tab (σ * eL (n : ℚ) * σ⁻¹)) :
    ∀ w : List (Bool × ℤ), TabClosed p tab (σ * wordQ (w.map fun y => (y.1, (y.2 : ℚ))) * σ⁻¹)
  | [] => by
    simp only [List.map_nil, wordQ, Matrix.mul_one,
      Matrix.mul_nonsing_inv σ (isUnit_iff_ne_zero.mpr hσ)]
    exact TabClosed.one tab
  | (b, x) :: w => by
    simp only [List.map_cons, wordQ]
    rw [conj_mul σ _ _ hσ]
    refine (wordQ_closed tab σ hσ hU hL w).mul ?_
    split_ifs
    · exact hU x
    · exact hL x

open MonsterCN.LocalGen MonsterCN.EdgeGen in
/-- Edge (Iwahori) words. -/
theorem wordI_closed (tab : List (V × V)) (σ : M2) (hσ : σ.det ≠ 0) (u : ℚ)
    (hU : ∀ n : ℤ, TabClosed p tab (σ * eU ((p : ℚ) * n) * σ⁻¹))
    (hL : ∀ n : ℤ, TabClosed p tab (σ * eL (n : ℚ) * σ⁻¹))
    (hD : ∀ k : ℤ, TabClosed p tab (σ * eD u k * σ⁻¹)) :
    ∀ w : List ((Bool × ℤ) ⊕ ℤ), TabClosed p tab (σ * wordI p u (toQ w) * σ⁻¹)
  | [] => by
    simp only [toQ, List.map_nil, wordI, Matrix.mul_one,
      Matrix.mul_nonsing_inv σ (isUnit_iff_ne_zero.mpr hσ)]
    exact TabClosed.one tab
  | Sum.inl (b, x) :: w => by
    have ih := wordI_closed tab σ hσ u hU hL hD w
    simp only [toQ, List.map_cons, wordI] at ih ⊢
    rw [conj_mul σ _ _ hσ]
    refine ih.mul ?_
    split_ifs
    · exact hU x
    · exact hL x
  | Sum.inr k :: w => by
    have ih := wordI_closed tab σ hσ u hU hL hD w
    simp only [toQ, List.map_cons, wordI] at ih ⊢
    rw [conj_mul σ _ _ hσ]
    exact ih.mul (hD k)

end MonsterCN.Assembly
