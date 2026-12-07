import MonsterCN.TreeSpec
import MonsterCN.Link

/-!
# `Link.onRay` decides the ray relation

`onRay p k A A' x y` (the kernel computation behind every pole mask of `Link.lean`) is `true`
exactly when `A'` is the vertex at distance `k` from `A` on the ray toward the end `(x : y)`
(`TreeSpec.PointsTo`), for `k ≥ 1`, `(x, y) ≠ 0` and `A'` in normal form (`onRay_iff`).
-/

set_option linter.unusedSectionVars false

namespace MonsterCN.RaySpec

open MonsterCN.Tree MonsterCN.TreeSpec MonsterCN.Link

variable {p : ℕ} [hp : Fact p.Prime]

/-- **The ray vertex is unique.** -/
theorem ray_unique {k : ℕ} {X X1 X2 : M2} {ξ : Fin 2 → ℚ} (hX : X.det ≠ 0)
    (h1 : PointsTo p k X X1 ξ) (h2 : PointsTo p k X X2 ξ) : LEq p X1 X2 := by
  obtain ⟨N1, hN1, hdN1, ⟨t1, a1, b1⟩, hL1⟩ := h1
  obtain ⟨N2, hN2, hdN2, ⟨t2, a2, b2⟩, hL2⟩ := h2
  set D : M2 := !![1, 0; 0, (p : ℚ) ^ k] with hD
  set T : M2 := (N1.det⁻¹ • N1.adjugate) * N2 with hT
  have hNT : N1 * T = N2 := by
    rw [hT, ← Matrix.mul_assoc, Matrix.mul_smul, Matrix.mul_adjugate, smul_smul,
      inv_mul_cancel₀ hdN1.1, one_smul, Matrix.one_mul]
  have hTe : ∀ i j, PInt p (T i j) := by
    apply mat_entries_mul _ hN2
    intro i j
    rw [Matrix.smul_apply, Matrix.adjugate_fin_two]
    fin_cases i <;> fin_cases j <;> simp only [smul_eq_mul] <;>
      first | exact hdN1.2.2.mul (hN1 _ _) | exact hdN1.2.2.mul (hN1 _ _).neg
  have hdT : PUnit p T.det := by
    rw [hT, Matrix.det_mul, Matrix.det_smul, Matrix.det_adjugate]
    simp only [Fintype.card_fin]
    have : N1.det⁻¹ ^ 2 * N1.det ^ (2 - 1) = N1.det⁻¹ := by norm_num; field_simp [hdN1.1]
    rw [this]; exact hdN1.inv.mul hdN2
  -- `Y = X N1` is invertible; its first column is `t1 ξ`
  set Y := X * N1 with hY
  have hdY : Y.det ≠ 0 := by rw [hY, Matrix.det_mul]; exact mul_ne_zero hX hdN1.1
  have hYT : Y * T = X * N2 := by rw [hY, Matrix.mul_assoc, hNT]
  have ht1 : t1 ≠ 0 := by
    intro h0
    apply hdY
    rw [Matrix.det_fin_two, a1, b1, h0]; ring
  -- `T₁₀ = 0`
  have hT10 : T 1 0 = 0 := by
    have c0 : (Y * T) 0 0 = t2 * ξ 0 := by rw [hYT]; exact a2
    have c1 : (Y * T) 1 0 = t2 * ξ 1 := by rw [hYT]; exact b2
    simp only [Matrix.mul_apply, Fin.sum_univ_two] at c0 c1
    have : T 1 0 * Y.det = 0 := by
      rw [Matrix.det_fin_two]
      first
      | linear_combination (Y 0 0) * c1 - (Y 1 0) * c0 + (t2 * ξ 1 - Y 1 0 * T 0 0) * a1 - (t2 * ξ 0) * b1
      | linear_combination (Y 0 0) * c1 - (Y 1 0) * c0 + (t2 * ξ 1 + Y 1 0 * T 0 0) * a1 - (t2 * ξ 0) * b1
      | linear_combination (Y 0 0) * c1 - (Y 1 0) * c0 + (t2 * ξ 1) * a1 - (t2 * ξ 0) * b1
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · exact absurd h hdY
  -- `X N2 D = X N1 D T'`
  set T' : M2 := !![T 0 0, (p : ℚ) ^ k * T 0 1; 0, T 1 1] with hT'
  have hTD : T * D = D * T' := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hD, hT', Matrix.mul_apply, hT10] <;> ring
  have hmove : X * N2 * D = X * N1 * D * T' := by
    rw [← hYT, hY, Matrix.mul_assoc (X * N1) T D, hTD, ← Matrix.mul_assoc]
  have hT'e : ∀ i j, PInt p (T' i j) := by
    intro i j; fin_cases i <;> fin_cases j
    · exact hTe 0 0
    · exact ((PInt.natCast p).pow k).mul (hTe 0 1)
    · show PInt p 0; exact PInt.zero
    · exact hTe 1 1
  have hdT' : PUnit p T'.det := by
    have : T'.det = T.det := by
      rw [hT', Matrix.det_fin_two_of, Matrix.det_fin_two, hT10]; ring
    rw [this]; exact hdT
  have h21 : LEq p (X * N2 * D) (X * N1 * D) := by
    rw [hmove]; exact LEq.mul_right hT'e hdT'
  exact hL1.trans (h21.symm.trans hL2.symm)

/-- An integer prime to `p` is a `p`-adic unit. -/
theorem punit_int {z : ℤ} (h : ¬ (p : ℤ) ∣ z) : PUnit p (z : ℚ) := by
  have hn : ¬ p ∣ z.natAbs := fun hd => h (Int.natCast_dvd.mpr hd)
  rcases Int.natAbs_eq z with hz | hz
  · have : (z : ℚ) = (z.natAbs : ℚ) := by
      have := congrArg (Int.cast : ℤ → ℚ) hz; rwa [Int.cast_natCast] at this
    rw [this]; exact PUnit.natCast hn
  · have : (z : ℚ) = -(z.natAbs : ℚ) := by
      have := congrArg (Int.cast : ℤ → ℚ) hz; rwa [Int.cast_neg, Int.cast_natCast] at this
    rw [this]; exact (PUnit.natCast hn).neg

theorem pow_vp_dvd (z : ℤ) (hz : z ≠ 0) (n : ℕ) (hn : n ≤ vpI p z) : ((p ^ n : ℕ) : ℤ) ∣ z := by
  obtain ⟨s, u, -, -, -, hzf, -⟩ := int_form (p := p) z hz
  set v := vpI p z
  refine ⟨s * ((p : ℤ) ^ (v - n) * u), ?_⟩
  nth_rewrite 1 [hzf]
  have : (p : ℤ) ^ v = (p : ℤ) ^ n * (p : ℤ) ^ (v - n) := by rw [← pow_add]; congr 1; omega
  rw [this]; push_cast; ring

theorem not_dvd_div_vp (z : ℤ) (hz : z ≠ 0) : ¬ (p : ℤ) ∣ z / ((p ^ vpI p z : ℕ) : ℤ) := by
  obtain ⟨s, u, hs, -, hpu, hzf, -⟩ := int_form (p := p) z hz
  set v := vpI p z
  have hq : ((p ^ v : ℕ) : ℤ) ≠ 0 := by exact_mod_cast pow_ne_zero _ hp.out.ne_zero
  have : z / ((p ^ v : ℕ) : ℤ) = s * u := by
    nth_rewrite 1 [hzf]
    rw [show s * ((p : ℤ) ^ v * u) = ((p ^ v : ℕ) : ℤ) * (s * u) by push_cast; ring,
      Int.mul_ediv_cancel_left _ hq]
  rw [this]
  rcases hs with rfl | rfl
  · simpa using hpu
  · intro hd; apply hpu; have := hd.neg_right; simpa using this

/-- **`onRay` decides the ray relation** (`k ≥ 1`, `(x, y) ≠ 0`, `A'` in normal form). -/
theorem onRay_iff (k : ℕ) (hk : 1 ≤ k) (A A' : V) (hA' : NF p A') (x y : ℤ)
    (hxy : ¬ (x = 0 ∧ y = 0)) :
    onRay p k A A' x y = true ↔ PointsTo p k (latt p A) (latt p A') ![(x : ℚ), y] := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  obtain ⟨s0, hs0, hcolsA⟩ := cols_eq (p := p) A
  unfold onRay
  rcases hc : cols p A with ⟨⟨c1x, c1y⟩, ⟨c2x, c2y⟩⟩
  rw [hc] at hcolsA
  simp only [show (k == 0) = false by simp; omega, Bool.false_eq_true, if_false]
  set C := colsM c1x c1y c2x c2y with hC
  have hdetL : (latt p A).det ≠ 0 := by
    simp [latt, Matrix.det_fin_two_of, zpow_ne_zero _ hp0]
  have hdetC : c1x * c2y - c2x * c1y ≠ 0 := by
    have h1 : C.det ≠ 0 := by
      rw [hcolsA, Matrix.det_smul]; exact mul_ne_zero (pow_ne_zero _ hs0) hdetL
    rw [hC, colsM, Matrix.det_fin_two_of] at h1
    intro h; apply h1; exact_mod_cast h
  set al := c2y * x - c2x * y with hal
  set be := c1x * y - c1y * x with hbe
  have F2x : c1x * al + c2x * be = (c1x * c2y - c2x * c1y) * x := by rw [hal, hbe]; ring
  have F2y : c1y * al + c2y * be = (c1x * c2y - c2x * c1y) * y := by rw [hal, hbe]; ring
  have hne : ¬ (al = 0 ∧ be = 0) := by
    rintro ⟨h1, h2⟩
    apply hxy
    rw [h1, h2] at F2x F2y
    constructor
    · rcases mul_eq_zero.mp (by linarith [F2x] : (c1x * c2y - c2x * c1y) * x = 0) with h | h
      · exact absurd h hdetC
      · exact h
    · rcases mul_eq_zero.mp (by linarith [F2y] : (c1x * c2y - c2x * c1y) * y = 0) with h | h
      · exact absurd h hdetC
      · exact h
  have hne' : ((al == 0 && be == 0) = true) = False := by
    simp only [Bool.and_eq_true, beq_iff_eq, eq_iff_iff, iff_false]; exact hne
  simp only [hne', if_false]
  -- the valuation `v`, the quotients, and primitivity
  set v : ℕ := (if (al == 0) = true then vpI p be
    else if (be == 0) = true then vpI p al else min (vpI p al) (vpI p be)) with hv
  set q : ℤ := ((p ^ v : ℕ) : ℤ) with hq
  have hq0 : q ≠ 0 := by rw [hq]; exact_mod_cast pow_ne_zero _ hp.out.ne_zero
  have hdiv : q ∣ al ∧ q ∣ be ∧ ¬ ((p : ℤ) ∣ al / q ∧ (p : ℤ) ∣ be / q) := by
    by_cases ha : al = 0
    · have hb : be ≠ 0 := fun hb => hne ⟨ha, hb⟩
      have hv' : v = vpI p be := by rw [hv]; simp [ha]
      refine ⟨by rw [ha]; exact dvd_zero _, by rw [hq, hv']; exact pow_vp_dvd be hb _ le_rfl, ?_⟩
      rintro ⟨-, h2⟩; rw [hq, hv'] at h2; exact not_dvd_div_vp be hb h2
    · by_cases hb : be = 0
      · have hv' : v = vpI p al := by rw [hv]; simp [ha, hb]
        refine ⟨by rw [hq, hv']; exact pow_vp_dvd al ha _ le_rfl, by rw [hb]; exact dvd_zero _, ?_⟩
        rintro ⟨h1, -⟩; rw [hq, hv'] at h1; exact not_dvd_div_vp al ha h1
      · have hv' : v = min (vpI p al) (vpI p be) := by rw [hv]; simp [ha, hb]
        refine ⟨by rw [hq]; exact pow_vp_dvd al ha _ (by rw [hv']; exact min_le_left _ _),
          by rw [hq]; exact pow_vp_dvd be hb _ (by rw [hv']; exact min_le_right _ _), ?_⟩
        rintro ⟨h1, h2⟩
        rcases min_choice (vpI p al) (vpI p be) with hm | hm
        · rw [hq, hv', hm] at h1; exact not_dvd_div_vp al ha h1
        · rw [hq, hv', hm] at h2; exact not_dvd_div_vp be hb h2
  obtain ⟨hqa, hqb, hprim⟩ := hdiv
  set al2 := al / q with hal2
  set be2 := be / q with hbe2
  have eal : al = q * al2 := (Int.mul_ediv_cancel' hqa).symm
  have ebe : be = q * be2 := (Int.mul_ediv_cancel' hqb).symm
  -- the basis change `N0` and its unit determinant
  set sw : Bool := (al2 % (p : ℤ) != 0) with hsw
  have hsw' : sw = true ↔ ¬ (p : ℤ) ∣ al2 := by
    rw [hsw, bne_iff_ne, ne_eq, Int.dvd_iff_emod_eq_zero]
  set N0 : M2 := if sw = true then !![(al2 : ℚ), 0; be2, 1] else !![(al2 : ℚ), 1; be2, 0] with hN0
  have hN0e : ∀ i j, PInt p (N0 i j) := by
    intro i j
    rw [hN0]; split_ifs <;> fin_cases i <;> fin_cases j <;> simp [PInt.intCast, PInt.zero, PInt.one]
  have hdN0 : PUnit p N0.det := by
    rw [hN0]; split_ifs with h
    · rw [Matrix.det_fin_two_of, mul_one, zero_mul, sub_zero]
      exact punit_int ((hsw').mp h)
    · rw [Matrix.det_fin_two_of, mul_zero, one_mul, zero_sub]
      have hpa : (p : ℤ) ∣ al2 := by by_contra hn; exact h ((hsw').mpr hn)
      exact (punit_int (fun hpb => hprim ⟨hpa, hpb⟩)).neg
  -- the canon arguments are `C · N0 · D`
  set D : M2 := !![1, 0; 0, (p : ℚ) ^ k] with hD
  have hcols : colsM (c1x * al2 + c2x * be2) (c1y * al2 + c2y * be2)
      (((p ^ k : ℕ) : ℤ) * (if sw = true then c2x else c1x))
      (((p ^ k : ℕ) : ℤ) * (if sw = true then c2y else c1y)) = C * N0 * D := by
    rw [hN0, hC]
    split_ifs <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [colsM, hD, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hdetE : (c1x * al2 + c2x * be2) * (((p ^ k : ℕ) : ℤ) * (if sw = true then c2y else c1y)) -
      (((p ^ k : ℕ) : ℤ) * (if sw = true then c2x else c1x)) * (c1y * al2 + c2y * be2) ≠ 0 := by
    have h1 : (C * N0 * D).det ≠ 0 := by
      rw [Matrix.det_mul, Matrix.det_mul, hD, Matrix.det_fin_two_of]
      refine mul_ne_zero (mul_ne_zero ?_ hdN0.1) (by simp [pow_ne_zero _ hp0])
      rw [hC, colsM, Matrix.det_fin_two_of]; exact_mod_cast hdetC
    rw [← hcols, colsM, Matrix.det_fin_two_of] at h1
    intro h; apply h1; exact_mod_cast h
  set K := canon p (c1x * al2 + c2x * be2) (c1y * al2 + c2y * be2)
    (((p ^ k : ℕ) : ℤ) * (if sw = true then c2x else c1x))
    (((p ^ k : ℕ) : ℤ) * (if sw = true then c2y else c1y)) with hK
  have hKnf : NF p K := canon_NF _ _ _ _
  have hKL : LEq p (latt p K) (latt p A * N0 * D) := by
    have := canon_sound (p := p) _ _ _ _ hdetE
    rw [← hK, hcols, hcolsA, Matrix.smul_mul, Matrix.smul_mul] at this
    exact this.trans (LEq.smul hs0)
  -- `K` is the ray vertex
  have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq0
  have F2x' : (c1x : ℚ) * (q * al2) + c2x * (q * be2) = (c1x * c2y - c2x * c1y) * x := by
    have := F2x; rw [eal, ebe] at this; exact_mod_cast this
  have F2y' : (c1y : ℚ) * (q * al2) + c2y * (q * be2) = (c1x * c2y - c2x * c1y) * y := by
    have := F2y; rw [eal, ebe] at this; exact_mod_cast this
  have hw0 : (C * N0) 0 0 = ((c1x * c2y - c2x * c1y : ℤ) : ℚ) / q * x := by
    rw [hN0]; split_ifs <;> simp [hC, colsM, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;>
      first | linear_combination F2x' | linear_combination -F2x'
  have hw1 : (C * N0) 1 0 = ((c1x * c2y - c2x * c1y : ℤ) : ℚ) / q * y := by
    rw [hN0]; split_ifs <;> simp [hC, colsM, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;>
      first | linear_combination F2y' | linear_combination -F2y'
  have hL : latt p A = s0⁻¹ • C := by rw [hcolsA, smul_smul, inv_mul_cancel₀ hs0, one_smul]
  have hpts : PointsTo p k (latt p A) (latt p K) ![(x : ℚ), y] := by
    refine ⟨N0, hN0e, hdN0, ⟨s0⁻¹ * (((c1x * c2y - c2x * c1y : ℤ) : ℚ) / q), ?_, ?_⟩, hKL⟩
    · rw [hL, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, hw0]; simp; ring
    · rw [hL, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, hw1]; simp; ring
  constructor
  · intro h
    have : K = A' := by simpa [hK] using h
    rw [← this]; exact hpts
  · intro h
    have hLE := ray_unique hdetL hpts h
    have : K = A' := latt_inj hKnf hA' hLE
    simpa [hK] using this

end MonsterCN.RaySpec
