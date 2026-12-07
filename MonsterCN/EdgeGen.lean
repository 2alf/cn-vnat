import MonsterCN.LocalGen

/-!
# Local words at edge centres (Iwahori subgroup)

At an edge centre `{σ L₁, σ L_p}` the certificate generators are `σ T^p σ⁻¹`, `σ L σ⁻¹` and
`σ diag(u², 1) σ⁻¹` (`u` a primitive root mod `p`). Here: every `t ∈ SL₂(ℤ_(p))` with `p ∣ t₀₁`
factors exactly as `eL(·) eU(p·) diag(u^k, u^{-k}) eL(·) eU(p·) eL(·) eU(p·)` (`iwahori_elem`),
hence is congruent mod `p^N` to an integer word in these generators (`iwahori_word`), and a
det-1 element fixing both ends of the edge acts near the edge as such a word (`edge_word`).
-/

set_option linter.unusedSectionVars false

namespace MonsterCN.EdgeGen

open MonsterCN.TreeSpec MonsterCN.LocalGen

variable {p : ℕ} [hp : Fact p.Prime]

theorem PUnit.pow' {q : ℚ} (h : PUnit p q) : ∀ n : ℕ, PUnit p (q ^ n)
  | 0 => by simpa using PUnit.one (p := p)
  | n + 1 => by rw [pow_succ]; exact (PUnit.pow' h n).mul h

/-- `diag(u^k, u^{-k})`. -/
def eD (u : ℚ) (k : ℤ) : M2 := !![u ^ k, 0; 0, u ^ (-k)]

/-- Iwahori words: `inl (true, x) ↦ eU (p x)`, `inl (false, x) ↦ eL x`, `inr k ↦ eD u k`. -/
def wordI (p : ℕ) (u : ℚ) : List ((Bool × ℚ) ⊕ ℤ) → M2
  | [] => 1
  | Sum.inl (b, x) :: w => (if b then eU ((p : ℚ) * x) else eL x) * wordI p u w
  | Sum.inr k :: w => eD u k * wordI p u w

/-- The unit-diagonal identity: for `α = 1 + p X`,
`diag(1/α, α) = eL 1 · eU (p X) · eL (-1/α) · eU (-p X α)`. -/
theorem diag_unipotent (X : ℚ) (hα : 1 + (p : ℚ) * X ≠ 0) :
    !![(1 + (p : ℚ) * X)⁻¹, 0; 0, 1 + (p : ℚ) * X] =
      eL 1 * eU ((p : ℚ) * X) * eL (-(1 + (p : ℚ) * X)⁻¹) * eU (-((p : ℚ) * X * (1 + (p : ℚ) * X))) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [eL, eU, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp <;> ring

theorem upper_factor (t : M2) (hdet : t.det = 1) (ha : t 0 0 ≠ 0) :
    t = eL (t 1 0 / t 0 0) * eU (t 0 0 * t 0 1) * !![t 0 0, 0; 0, (t 0 0)⁻¹] := by
  have hdt : t 0 0 * t 1 1 - t 0 1 * t 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact hdet
  ext i j
  fin_cases i <;> fin_cases j <;> simp [eL, eU, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp <;> first | ring1 | linear_combination hdt | linear_combination -hdt

theorem diag_split (a w : ℚ) (ha : a ≠ 0) (hw : w ≠ 0) :
    !![a, 0; 0, a⁻¹] = !![w, 0; 0, w⁻¹] * !![a / w, 0; 0, (a / w)⁻¹] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp

/-- **Iwahori factorisation.** `u` a primitive root mod `p` (`hu`), `t ∈ SL₂(ℤ_(p))`, `p ∣ t₀₁`. -/
theorem iwahori_elem (u : ℕ) (hpu : ¬ p ∣ u)
    (hu : ∀ r : ℕ, 0 < r → r < p → ∃ k : ℕ, u ^ k % p = r)
    (t : M2) (hs : ∀ i j, PInt p (t i j)) (hdet : t.det = 1) (hb : PInt p (t 0 1 / p)) :
    ∃ w : List ((Bool × ℚ) ⊕ ℤ),
      (∀ y ∈ w, ∀ b x, y = Sum.inl (b, x) → PInt p x) ∧ t = wordI p u w := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hu0 : (u : ℚ) ≠ 0 := by
    have : u ≠ 0 := by rintro rfl; exact hpu (dvd_zero p)
    exact_mod_cast this
  have huU : PUnit p (u : ℚ) := PUnit.natCast hpu
  have hdt : t 0 0 * t 1 1 - t 0 1 * t 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact hdet
  -- `t₀₀` is a unit
  have hdiv : ∀ x : ℚ, PInt p x → ¬ PUnit p x → PInt p (x / p) := by
    intro x hx hnu
    by_cases h0 : x = 0
    · rw [h0, zero_div]; exact PInt.zero
    · exact TreeSpec.PInt.div_p_of_not_unit hx h0 (fun hi => hnu ⟨h0, hx, hi⟩)
  have ha : PUnit p (t 0 0) := by
    by_contra hna
    apply TreeSpec.not_pint_inv_p (p := p)
    have : (p : ℚ)⁻¹ = (t 0 0 / p) * t 1 1 - (t 0 1 / p) * t 1 0 := by
      have : (t 0 0 / p) * t 1 1 - (t 0 1 / p) * t 1 0 = (t 0 0 * t 1 1 - t 0 1 * t 1 0) / p := by
        ring
      rw [this, hdt, one_div]
    rw [this]
    exact ((hdiv _ (hs 0 0) hna).mul (hs 1 1)).sub (hb.mul (hs 1 0))
  set a := t 0 0 with hadef
  -- `a ≡ u^k (mod p)`
  obtain ⟨A, hA⟩ := approx_int (p := p) 1 ha.2.1
  rw [pow_one] at hA
  have hAp : ¬ (p : ℤ) ∣ A := by
    intro hd
    obtain ⟨B, rfl⟩ := hd
    apply TreeSpec.not_pint_inv_p (p := p)
    have : (p : ℚ)⁻¹ = ((a - ((p * B : ℤ) : ℚ)) / p + B) * a⁻¹ := by
      push_cast; field_simp [ha.1]; ring
    rw [this]; exact (hA.add (PInt.intCast B)).mul ha.2.2
  set r := (A % (p : ℤ)).toNat with hr
  have hr0 : 0 < r ∧ r < p := by
    have h1 : 0 ≤ A % (p : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hp.out.ne_zero)
    have h2 : A % (p : ℤ) < p := Int.emod_lt_of_pos _ (by exact_mod_cast hp.out.pos)
    have h3 : A % (p : ℤ) ≠ 0 := fun h => hAp (Int.dvd_of_emod_eq_zero h)
    omega
  obtain ⟨k, hk⟩ := hu r hr0.1 hr0.2
  -- `(a - u^k)/p` is integral
  have hcong : PInt p ((a - (u : ℚ) ^ k) / p) := by
    have hdvd : (p : ℤ) ∣ A - (u : ℤ) ^ k := by
      have h1 : A % (p : ℤ) = ((u : ℤ) ^ k) % (p : ℤ) := by
        have : ((u ^ k % p : ℕ) : ℤ) = (r : ℤ) := by rw [hk]
        rw [Int.natCast_mod] at this; push_cast at this
        rw [this, hr, Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hp.out.ne_zero))]
      exact Int.ModEq.dvd h1.symm
    obtain ⟨z, hz⟩ := hdvd
    have hz' : (A : ℚ) - (u : ℚ) ^ k = p * z := by exact_mod_cast hz
    have : (a - (u : ℚ) ^ k) / p = (a - A) / p + z := by
      rw [show a - (u : ℚ) ^ k = (a - A) + (A - (u : ℚ) ^ k) by ring, hz']; field_simp
    rw [this]; exact hA.add (PInt.intCast z)
  -- `α = u^k / a ≡ 1 (mod p)`
  set α := (u : ℚ) ^ k / a with hαdef
  set X := (α - 1) / p with hXdef
  have hα1 : 1 + (p : ℚ) * X = α := by rw [hXdef]; field_simp; ring
  have hα0 : α ≠ 0 := div_ne_zero (pow_ne_zero _ hu0) ha.1
  have hX : PInt p X := by
    have ha0 : a ≠ 0 := ha.1
    have : X = -((a - (u : ℚ) ^ k) / p) * a⁻¹ := by rw [hXdef, hαdef]; field_simp; ring
    rw [this]; exact hcong.neg.mul ha.2.2
  have huk : PUnit p ((u : ℚ) ^ k) := PUnit.pow' huU k
  have hαU : PUnit p (1 + (p : ℚ) * X) := by
    rw [hα1, hαdef, div_eq_mul_inv]; exact huk.mul ha.inv
  have ha0 : a ≠ 0 := ha.1
  have e1 := upper_factor t hdet ha0
  have e2 := diag_split a ((u : ℚ) ^ k) ha0 (pow_ne_zero _ hu0)
  have e3 : !![a / (u : ℚ) ^ k, 0; 0, (a / (u : ℚ) ^ k)⁻¹] =
      eL 1 * eU ((p : ℚ) * X) * eL (-(1 + (p : ℚ) * X)⁻¹) *
        eU (-((p : ℚ) * X * (1 + (p : ℚ) * X))) := by
    rw [← diag_unipotent X (by rw [hα1]; exact hα0), hα1, hαdef]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> (try field_simp)
  have e4 : eD (u : ℚ) (k : ℤ) = !![(u : ℚ) ^ k, 0; 0, ((u : ℚ) ^ k)⁻¹] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [eD, zpow_neg, zpow_natCast]
  refine ⟨[Sum.inl (false, t 1 0 / a), Sum.inl (true, a * (t 0 1 / p)), Sum.inr (k : ℤ),
    Sum.inl (false, 1), Sum.inl (true, X), Sum.inl (false, -(1 + (p : ℚ) * X)⁻¹),
    Sum.inl (true, -(X * (1 + (p : ℚ) * X)))], ?_, ?_⟩
  · intro y hy b x hyx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Sum.inl.injEq,
      Prod.mk.injEq, reduceCtorEq] at hyx <;> obtain ⟨-, rfl⟩ := hyx
    · exact (hs 1 0).mul ha.2.2
    · exact ha.2.1.mul hb
    · exact PInt.one
    · exact hX
    · exact hαU.2.2.neg
    · exact (hX.mul hαU.2.1).neg
  · have eab : eU (a * t 0 1) = eU ((p : ℚ) * (a * (t 0 1 / p))) := by
      congr 1; field_simp
    have eU' : eU ((p : ℚ) * -(X * (1 + (p : ℚ) * X))) = eU (-((p : ℚ) * X * (1 + (p : ℚ) * X))) := by
      congr 1; ring
    conv_lhs => rw [e1]
    rw [eab, e2, ← e4, e3]
    simp only [wordI, ite_true, Bool.false_eq_true, ite_false, Matrix.mul_one, eU']
    simp only [Matrix.mul_assoc]
    rfl

theorem eD_entries {u : ℚ} (hu : PUnit p u) (k : ℤ) : ∀ i j, PInt p (eD u k i j) := by
  have hpos : ∀ n : ℕ, PInt p (u ^ n) ∧ PInt p (u ^ n)⁻¹ := fun n =>
    ⟨(PUnit.pow' hu n).2.1, (PUnit.pow' hu n).2.2⟩
  have hz : ∀ m : ℤ, PInt p (u ^ m) := by
    intro m
    rcases Int.eq_nat_or_neg m with ⟨n, rfl | rfl⟩
    · rw [zpow_natCast]; exact (hpos n).1
    · rw [zpow_neg, zpow_natCast]; exact (hpos n).2
  have hz' : ∀ m : ℤ, PInt p (u ^ m)⁻¹ := by intro m; rw [← zpow_neg]; exact hz (-m)
  intro i j; fin_cases i <;> fin_cases j <;> simp [eD, hz, hz', PInt.zero]

theorem eD_det {u : ℚ} (hu : u ≠ 0) (k : ℤ) : (eD u k).det = 1 := by
  rw [eD, Matrix.det_fin_two_of, zpow_neg]; simp [zpow_ne_zero _ hu]

theorem wordI_entries {u : ℚ} (hu : PUnit p u) : ∀ w : List ((Bool × ℚ) ⊕ ℤ),
    (∀ y ∈ w, ∀ b x, y = Sum.inl (b, x) → PInt p x) → ∀ i j, PInt p (wordI p u w i j)
  | [], _ => by intro i j; simpa [wordI] using one_entries (p := p) i j
  | Sum.inl (b, x) :: w, h => by
    have hx : PInt p x := h _ (by simp) b x rfl
    have hw := wordI_entries hu w (fun y hy => h y (by simp [hy]))
    simp only [wordI]
    split_ifs
    · exact mat_entries_mul (eU_entries ((PInt.natCast p).mul hx)) hw
    · exact mat_entries_mul (eL_entries hx) hw
  | Sum.inr k :: w, h => by
    have hw := wordI_entries hu w (fun y hy => h y (by simp [hy]))
    simp only [wordI]
    exact mat_entries_mul (eD_entries hu k) hw

theorem wordI_det {u : ℚ} (hu : u ≠ 0) : ∀ w : List ((Bool × ℚ) ⊕ ℤ), (wordI p u w).det = 1
  | [] => by simp [wordI]
  | Sum.inl (b, x) :: w => by
    simp only [wordI, Matrix.det_mul, wordI_det hu w, mul_one]
    split_ifs <;> simp [eU, eL, Matrix.det_fin_two_of]
  | Sum.inr k :: w => by simp only [wordI, Matrix.det_mul, wordI_det hu w, mul_one, eD_det hu]

/-- Integer words in the Iwahori generators. -/
def toQ (w : List ((Bool × ℤ) ⊕ ℤ)) : List ((Bool × ℚ) ⊕ ℤ) :=
  w.map fun y => match y with
    | Sum.inl (b, n) => Sum.inl (b, (n : ℚ))
    | Sum.inr k => Sum.inr k

theorem toQ_params (w : List ((Bool × ℤ) ⊕ ℤ)) :
    ∀ y ∈ toQ w, ∀ b x, y = Sum.inl (b, x) → PInt p x := by
  intro y hy b x hyx
  obtain ⟨z, -, rfl⟩ := List.mem_map.mp hy
  rcases z with ⟨b', n⟩ | k
  · simp only [Sum.inl.injEq, Prod.mk.injEq] at hyx; rw [← hyx.2]; exact PInt.intCast n
  · simp at hyx

/-- Every `p`-integral Iwahori word is congruent mod `p^N` to an integer word. -/
theorem wordI_approx {u : ℚ} (hu : PUnit p u) (N : ℕ) : ∀ w : List ((Bool × ℚ) ⊕ ℤ),
    (∀ y ∈ w, ∀ b x, y = Sum.inl (b, x) → PInt p x) →
    ∃ w' : List ((Bool × ℤ) ⊕ ℤ), Cong p N (wordI p u w) (wordI p u (toQ w'))
  | [], _ => ⟨[], by intro i j; simp [wordI, toQ, PInt.zero]⟩
  | Sum.inl (b, x) :: w, h => by
    have hx : PInt p x := h _ (by simp) b x rfl
    have hw : ∀ y ∈ w, ∀ b x, y = Sum.inl (b, x) → PInt p x := fun y hy => h y (by simp [hy])
    obtain ⟨w', hw'⟩ := wordI_approx hu N w hw
    obtain ⟨a, ha⟩ := approx_int (p := p) N hx
    refine ⟨Sum.inl (b, a) :: w', ?_⟩
    simp only [toQ, List.map_cons] at hw' ⊢
    simp only [wordI]
    have hint := wordI_entries hu _ (toQ_params (p := p) w')
    split_ifs
    · refine Cong.mul (fun i j => ?_) hw' (wordI_entries hu w hw)
        (eU_entries ((PInt.natCast p).mul (PInt.intCast a)))
      fin_cases i <;> fin_cases j <;> simp [eU, PInt.zero]
      have : ((p : ℚ) * x - p * a) / (p : ℚ) ^ N = p * ((x - a) / (p : ℚ) ^ N) := by ring
      rw [this]; exact (PInt.natCast p).mul ha
    · refine Cong.mul (fun i j => ?_) hw' (wordI_entries hu w hw) (eL_entries (PInt.intCast a))
      fin_cases i <;> fin_cases j <;> simp [eL, PInt.zero, ha]
  | Sum.inr k :: w, h => by
    have hw : ∀ y ∈ w, ∀ b x, y = Sum.inl (b, x) → PInt p x := fun y hy => h y (by simp [hy])
    obtain ⟨w', hw'⟩ := wordI_approx hu N w hw
    refine ⟨Sum.inr k :: w', ?_⟩
    simp only [toQ, List.map_cons] at hw' ⊢
    simp only [wordI]
    refine Cong.mul (fun i j => ?_) hw' (wordI_entries hu w hw) (eD_entries hu k)
    simp [PInt.zero]

/-- **Local orbit theorem (edge centre).** Let `σ` send the standard edge `{L₁, L_p}`
(`L_p = diag(p,1)`) to the centre. A det-1 matrix fixing both ends acts on every lattice within
distance `N` of `σ L₁` like `σ w σ⁻¹` for an integer Iwahori word `w`. -/
theorem edge_word (u : ℕ) (hpu : ¬ p ∣ u) (hu : ∀ r : ℕ, 0 < r → r < p → ∃ k : ℕ, u ^ k % p = r)
    (N : ℕ) (σ s : M2) (hσ : σ.det ≠ 0) (hs : s.det = 1)
    (hfix0 : LEq p (s * σ) σ) (hfix1 : LEq p (s * σ * !![(p : ℚ), 0; 0, 1]) (σ * !![(p : ℚ), 0; 0, 1])) :
    ∃ w : List ((Bool × ℤ) ⊕ ℤ), ∀ X : M2, X.det ≠ 0 → (∀ i j, PInt p ((σ⁻¹ * X) i j)) →
      (∀ i j, PInt p ((p : ℚ) ^ N * (σ⁻¹ * X)⁻¹ i j)) →
      LEq p (s * X) (σ * wordI p u (toQ w) * σ⁻¹ * X) := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have huU : PUnit p (u : ℚ) := PUnit.natCast hpu
  have hσ1 : σ * σ⁻¹ = 1 := Matrix.mul_nonsing_inv σ (isUnit_iff_ne_zero.mpr hσ)
  have hσ2 : σ⁻¹ * σ = 1 := Matrix.nonsing_inv_mul σ (isUnit_iff_ne_zero.mpr hσ)
  -- `t = σ⁻¹ s σ ∈ SL₂(ℤ_(p))`
  obtain ⟨c, hc, M, hM, hdM, he⟩ := hfix0
  set t := σ⁻¹ * s * σ with htdef
  have ht : t = c • M := by
    rw [htdef, Matrix.mul_assoc, he, Matrix.mul_smul, ← Matrix.mul_assoc, hσ2, Matrix.one_mul]
  have htdet : t.det = 1 := by
    rw [htdef, Matrix.det_mul, Matrix.det_mul, hs, mul_one, ← Matrix.det_mul, hσ2, Matrix.det_one]
  have hcU : PUnit p c := by
    apply PUnit.of_sq
    have : c ^ 2 = (M.det)⁻¹ := by
      have h := htdet; rw [ht, Matrix.det_smul] at h; simp at h
      field_simp [hdM.1]; linear_combination h
    rw [this]; exact hdM.inv
  have hte : ∀ i j, PInt p (t i j) := by
    intro i j; rw [ht, Matrix.smul_apply, smul_eq_mul]; exact hcU.2.1.mul (hM i j)
  -- `p ∣ t₀₁`, from the second end
  set Dp : M2 := !![(p : ℚ), 0; 0, 1] with hDp
  have hDpi : Dp⁻¹ = !![(p : ℚ)⁻¹, 0; 0, 1] := by
    rw [Matrix.inv_eq_left_inv]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [hDp, Matrix.mul_apply, Fin.sum_univ_two, hp0]
  have hDp1 : Dp⁻¹ * Dp = 1 := by
    rw [hDpi]; ext i j; fin_cases i <;> fin_cases j <;> simp [hDp, Matrix.mul_apply, hp0]
  have hDpd : Dp.det ≠ 0 := by rw [hDp, Matrix.det_fin_two_of]; simp [hp0]
  have hb : PInt p (t 0 1 / p) := by
    obtain ⟨c', hc', M', hM', hdM', he'⟩ := hfix1
    have h1 : Dp⁻¹ * t * Dp = c' • M' := by
      have e : Dp⁻¹ * t * Dp = Dp⁻¹ * σ⁻¹ * (s * σ * Dp) := by rw [htdef]; simp only [Matrix.mul_assoc]
      rw [e, he', Matrix.mul_smul]
      congr 1
      simp only [← Matrix.mul_assoc]
      rw [Matrix.mul_assoc Dp⁻¹ σ⁻¹ σ, hσ2, Matrix.mul_one, hDp1, Matrix.one_mul]
    have hdet1 : (c' • M').det = 1 := by
      rw [← h1, Matrix.det_mul, Matrix.det_mul, htdet, mul_one, ← Matrix.det_mul, hDp1,
        Matrix.det_one]
    have hc'U : PUnit p c' := by
      apply PUnit.of_sq
      have : c' ^ 2 = (M'.det)⁻¹ := by
        rw [Matrix.det_smul] at hdet1; simp at hdet1
        field_simp [hdM'.1]; linear_combination hdet1
      rw [this]; exact hdM'.inv
    have e01 : t 0 1 / p = (Dp⁻¹ * t * Dp) 0 1 := by
      rw [hDpi, hDp]; simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
      ring
    rw [e01, h1, Matrix.smul_apply, smul_eq_mul]
    exact hc'U.2.1.mul (hM' 0 1)
  obtain ⟨w0, hw0, hwt⟩ := iwahori_elem u hpu hu t hte htdet hb
  obtain ⟨w, hw⟩ := wordI_approx (p := p) huU (N + 1) w0 hw0
  refine ⟨w, fun X hXd hX hXi => ?_⟩
  set W := wordI p (u : ℚ) (toQ w) with hW
  have hWe : ∀ i j, PInt p (W i j) := wordI_entries huU _ (toQ_params w)
  have hWd : PUnit p W.det := by rw [hW, wordI_det huU.1]; exact PUnit.one
  have hcong : ∀ i j, PInt p ((t - W) i j / (p : ℚ) ^ (N + 1)) := by rw [hwt]; exact hw
  have hXd' : (σ⁻¹ * X).det ≠ 0 := by
    have h0 : σ⁻¹.det * σ.det = 1 := by rw [← Matrix.det_mul, hσ2, Matrix.det_one]
    rw [Matrix.det_mul]
    exact mul_ne_zero (left_ne_zero_of_mul_eq_one h0) hXd
  have h1 := congr_act (p := p) N (σ⁻¹ * X) W t hXd' hX hXi hWe hWd hcong
  have h2 := h1.mul_left σ
  have e1 : σ * (t * (σ⁻¹ * X)) = s * X := by
    rw [htdef]
    simp only [← Matrix.mul_assoc]
    rw [hσ1, Matrix.one_mul, Matrix.mul_assoc s σ σ⁻¹, hσ1, Matrix.mul_one]
  have e2 : σ * (W * (σ⁻¹ * X)) = σ * W * σ⁻¹ * X := by simp only [Matrix.mul_assoc]
  rw [e1, e2] at h2
  exact h2

/-! ## The certificate's unit generators are primitive roots -/

def primCheck (p u : ℕ) : Bool :=
  (List.range p).all fun r => r == 0 || (List.range p).any fun k => u ^ k % p == r

omit hp in
theorem primCheck_spec {q u : ℕ} (h : primCheck q u = true) :
    ∀ r : ℕ, 0 < r → r < q → ∃ k : ℕ, u ^ k % q = r := by
  intro r hr0 hrq
  have := List.all_eq_true.mp h r (List.mem_range.mpr hrq)
  simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true, List.mem_range] at this
  rcases this with h0 | ⟨k, -, hk⟩
  · omega
  · exact ⟨k, hk⟩

/-- `u = unit_gen(p)` (as used by `data/derived/cert_gen.py`) is a primitive root mod `p` for
every prime dividing the Monster order (for `p = 2` the condition is vacuous). -/
theorem monster_prim_roots :
    [(2, 5), (3, 2), (5, 2), (7, 3), (11, 2), (13, 2), (17, 3), (19, 2), (23, 5), (29, 2),
      (31, 3), (41, 6), (47, 5), (59, 2), (71, 7)].all (fun x => primCheck x.1 x.2) = true := by
  decide +kernel

end MonsterCN.EdgeGen
