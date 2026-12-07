import MonsterCN.Serre
import MonsterCN.Classify

/-!
# `Classify.neighbours` lists all adjacent vertices

If `p Z ⊆ W ⊆ Z` (as `ℤ_(p)`-spans) and `Z`, `W` represent the normal-form vertices `v`, `w`,
then `w = v` or `w ∈ neighbours p v` (`neighbours_complete`).
-/

set_option linter.unusedSectionVars false

namespace MonsterCN.Neighbours

open MonsterCN.Tree MonsterCN.TreeSpec MonsterCN.Serre MonsterCN.Classify

variable {p : ℕ} [hp : Fact p.Prime]

/-- Columns of `A` in the span of `B` give an integral `B⁻¹ A`. -/
theorem inv_mul_pint {A B : M2} (hB : B.det ≠ 0) (h : Lat p A ≤ Lat p B) :
    ∀ i j, PInt p ((B⁻¹ * A) i j) := by
  intro i j
  have hmem : A.mulVec (Pi.single j 1) ∈ Lat p B := h ⟨Pi.single j 1, by
    intro k; by_cases hk : k = j
    · subst hk; simpa using PInt.one
    · simp [hk, PInt.zero], rfl⟩
  obtain ⟨u, hu, hBu⟩ := hmem
  have : (B⁻¹ * A) i j = u i := by
    have h1 : B⁻¹.mulVec (A.mulVec (Pi.single j 1)) = u := by
      rw [← hBu, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hB),
        Matrix.one_mulVec]
    rw [← h1, Matrix.mulVec_mulVec]
    fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [this]; exact hu i

theorem det_pint {M : M2} (hM : ∀ i j, PInt p (M i j)) : PInt p M.det := by
  rw [Matrix.det_fin_two]; exact ((hM 0 0).mul (hM 1 1)).sub ((hM 0 1).mul (hM 1 0))

/-- The span of `Z` equals that of a scalar multiple of the `cols` basis of `v`. -/
theorem lat_cols {Z : M2} {v : V} (hZ : LEq p Z (latt p v)) :
    ∃ a : ℚ, a ≠ 0 ∧ Lat p Z = Lat p (a • colsM (cols p v).1.1 (cols p v).1.2 (cols p v).2.1
      (cols p v).2.2) := by
  obtain ⟨c, hc, hC⟩ := cols_eq (p := p) v
  obtain ⟨a, ha, M, hM, hdM, rfl⟩ := hZ
  refine ⟨a * c⁻¹, mul_ne_zero ha (inv_ne_zero hc), ?_⟩
  rw [hC, smul_smul, mul_assoc, inv_mul_cancel₀ hc, mul_one, ← Matrix.smul_mul]
  exact Lat_mul_eq hM hdM

/-- **Neighbour completeness.** -/
theorem neighbours_complete (v w : V) (hv : NF p v) (hw : NF p w) (Z W : M2)
    (hZd : Z.det ≠ 0) (hWd : W.det ≠ 0)
    (hZ : LEq p Z (latt p v)) (hW : LEq p W (latt p w))
    (h1 : Lat p ((p : ℚ) • Z) ≤ Lat p W) (h2 : Lat p W ≤ Lat p Z) :
    w = v ∨ w ∈ neighbours p v := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  obtain ⟨a, ha, hLZ⟩ := lat_cols (p := p) hZ
  set C := colsM (cols p v).1.1 (cols p v).1.2 (cols p v).2.1 (cols p v).2.2 with hCdef
  obtain ⟨c0, hc0, hC0⟩ := cols_eq (p := p) v
  have hlattd : (latt p v).det ≠ 0 := by
    simp [latt, Matrix.det_fin_two_of, zpow_ne_zero _ hp0]
  have hCd : C.det ≠ 0 := by
    rw [hCdef, hC0, Matrix.det_smul]; exact mul_ne_zero (pow_ne_zero _ hc0) hlattd
  set B := a • C with hB
  have hBd : B.det ≠ 0 := by rw [hB, Matrix.det_smul]; exact mul_ne_zero (pow_ne_zero _ ha) hCd
  rw [hLZ] at h2
  have h1' : Lat p ((p : ℚ) • B) ≤ Lat p W := by
    have : Lat p ((p : ℚ) • Z) = Lat p ((p : ℚ) • B) := by
      apply le_antisymm
      · exact scal_mono _ (le_of_eq hLZ)
      · exact scal_mono _ (le_of_eq hLZ.symm)
    rw [← this]; exact h1
  -- `M' = B⁻¹ W` and `p M'⁻¹ = W⁻¹ (p B)` are integral
  set M' := B⁻¹ * W with hM'
  have hM'e : ∀ i j, PInt p (M' i j) := inv_mul_pint hBd h2
  have hpBd : ((p : ℚ) • B).det ≠ 0 := by
    rw [Matrix.det_smul]; exact mul_ne_zero (pow_ne_zero _ hp0) hBd
  have hQe : ∀ i j, PInt p ((W⁻¹ * ((p : ℚ) • B)) i j) := inv_mul_pint hWd h1'
  have hBW : B * M' = W := by
    rw [hM', ← Matrix.mul_assoc, Matrix.mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hBd),
      Matrix.one_mul]
  have hδ : M'.det * (W⁻¹ * ((p : ℚ) • B)).det = (p : ℚ) ^ 2 := by
    rw [← Matrix.det_mul, hM', Matrix.mul_assoc, ← Matrix.mul_assoc W,
      Matrix.mul_nonsing_inv W (isUnit_iff_ne_zero.mpr hWd), Matrix.one_mul, Matrix.mul_smul,
      Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hBd), Matrix.det_smul, Matrix.det_one]
    simp
  set δ := M'.det with hδdef
  set δ' := (W⁻¹ * ((p : ℚ) • B)).det with hδ'def
  have hδp : PInt p δ := det_pint hM'e
  have hδ'p : PInt p δ' := det_pint hQe
  have hδ0 : δ ≠ 0 := by intro h0; rw [h0, zero_mul] at hδ; exact pow_ne_zero 2 hp0 hδ.symm
  have hδ'0 : δ' ≠ 0 := by intro h0; rw [h0, mul_zero] at hδ; exact pow_ne_zero 2 hp0 hδ.symm
  -- conclude from a basis change with unit determinant
  have finish : ∀ N : M2, (∀ i j, PInt p ((N⁻¹ * M') i j)) → PUnit p (N⁻¹ * M').det →
      LEq p W (C * N) := by
    intro N hNe hNd
    have hNd' : N.det ≠ 0 := by
      intro h0; apply hNd.1; rw [Matrix.det_mul, Matrix.det_nonsing_inv]
      simp [h0]
    have : W = (a • (C * N)) * (N⁻¹ * M') := by
      rw [Matrix.smul_mul, Matrix.mul_assoc, ← Matrix.mul_assoc N,
        Matrix.mul_nonsing_inv N (isUnit_iff_ne_zero.mpr hNd'), Matrix.one_mul, ← Matrix.smul_mul,
        ← hB, hBW]
    rw [this]
    exact (LEq.mul_right hNe hNd).trans (LEq.smul ha)
  have hCv : LEq p C (latt p v) := by rw [hCdef, hC0]; exact LEq.smul hc0
  have hc12 : (cols p v).1.2 = 0 := rfl
  -- the class of `C N` is a listed neighbour (or `v`)
  have toNF : ∀ N : M2, LEq p W (C * N) → ∀ x1 y1 x2 y2 : ℤ,
      colsM x1 y1 x2 y2 = C * N → x1 * y2 - x2 * y1 ≠ 0 → w = canon p x1 y1 x2 y2 := by
    intro N hWN x1 y1 x2 y2 hE hd
    have h := canon_sound (p := p) x1 y1 x2 y2 hd
    rw [hE] at h
    exact latt_inj hw (canon_NF _ _ _ _) (hW.symm.trans (hWN.trans h.symm))
  by_cases hU : PUnit p δ
  · -- `W ≈ Z`
    left
    have h := finish 1 (by simpa using hM'e) (by simpa using hU)
    rw [Matrix.mul_one] at h
    exact latt_inj hw hv (hW.symm.trans (h.trans hCv))
  by_cases hU' : PUnit p δ'
  · -- `W ≈ p Z`
    left
    set Q := W⁻¹ * ((p : ℚ) • B) with hQ
    have hQd : Q.det ≠ 0 := hδ'0
    have hWQ : W = ((p : ℚ) • B) * Q⁻¹ := by
      have e : W * Q = (p : ℚ) • B := by
        rw [hQ, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv W (isUnit_iff_ne_zero.mpr hWd),
          Matrix.one_mul]
      rw [← e, Matrix.mul_assoc, Matrix.mul_nonsing_inv Q (isUnit_iff_ne_zero.mpr hQd),
        Matrix.mul_one]
    have hQi : PUnit p Q⁻¹.det := by
      have h0 : Q⁻¹.det * Q.det = 1 := by
        rw [← Matrix.det_mul, Matrix.nonsing_inv_mul Q (isUnit_iff_ne_zero.mpr hQd), Matrix.det_one]
      rw [eq_inv_of_mul_eq_one_left h0]; exact hU'.inv
    have h1 : LEq p W ((p : ℚ) • B) := by
      rw [hWQ]; exact LEq.mul_right (inv_entries hQe hU') hQi
    have h2 : LEq p ((p : ℚ) • B) C := by
      rw [hB, smul_smul]; exact LEq.smul (mul_ne_zero hp0 ha)
    exact latt_inj hw hv (hW.symm.trans (h1.trans (h2.trans hCv)))
  -- the neighbour case: `δ / p` is a unit
  have hdivδ : PInt p (δ / p) :=
    TreeSpec.PInt.div_p_of_not_unit hδp hδ0 (fun hi => hU ⟨hδ0, hδp, hi⟩)
  have hdivδ' : PInt p (δ' / p) :=
    TreeSpec.PInt.div_p_of_not_unit hδ'p hδ'0 (fun hi => hU' ⟨hδ'0, hδ'p, hi⟩)
  have hδu : PUnit p (δ / p) := by
    refine ⟨div_ne_zero hδ0 hp0, hdivδ, ?_⟩
    have hprod : (δ / p) * (δ' / p) = 1 := by
      rw [div_mul_div_comm, hδ, ← sq, div_self (pow_ne_zero 2 hp0)]
    have : (δ / p)⁻¹ = δ' / p := inv_eq_of_mul_eq_one_right hprod
    rw [this]; exact hdivδ'
  right
  -- integer residues
  have resid : ∀ x : ℚ, PInt p x → ∃ i : ℕ, i < p ∧ PInt p ((x - i) / p) := by
    intro x hx
    obtain ⟨A, hA⟩ := LocalGen.approx_int (p := p) 1 hx
    rw [pow_one] at hA
    have hp0' : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
    refine ⟨(A % (p : ℤ)).toNat, ?_, ?_⟩
    · have := Int.emod_lt_of_pos A (show (0 : ℤ) < p by exact_mod_cast hp.out.pos)
      have h0 := Int.emod_nonneg A hp0'
      omega
    · have hAi : ((A % (p : ℤ)).toNat : ℚ) = (A : ℚ) - p * ((A / (p : ℤ) : ℤ) : ℚ) := by
        have h0 := Int.emod_nonneg A hp0'
        have : (((A % (p : ℤ)).toNat : ℤ) : ℚ) = ((A % (p : ℤ) : ℤ) : ℚ) := by
          rw [Int.toNat_of_nonneg h0]
        rw [show (((A % (p : ℤ)).toNat : ℕ) : ℚ) = (((A % (p : ℤ)).toNat : ℤ) : ℚ) by push_cast; ring,
          this, Int.emod_def]
        push_cast; ring
      rw [hAi]
      have : (x - ((A : ℚ) - p * ((A / (p : ℤ) : ℤ) : ℚ))) / p = (x - A) / p + ((A / (p : ℤ) : ℤ) : ℚ) := by
        field_simp; ring
      rw [this]; exact hA.add (PInt.intCast _)
  have hCdet : ((cols p v).1.1 : ℚ) * (cols p v).2.2 ≠ 0 := by
    have := hCd; rw [hCdef, colsM, Matrix.det_fin_two_of, hc12] at this; simpa using this
  have hCdetZ : (cols p v).1.1 * (cols p v).2.2 ≠ 0 := by exact_mod_cast hCdet
  -- the finite neighbours `N_i`
  have case_i : ∀ i : ℕ, i < p → (∀ j k, PInt p ((!![(p : ℚ)⁻¹, -(i : ℚ) / p; 0, 1] * M') j k)) →
      w ∈ neighbours p v := by
    intro i hi hent
    set N : M2 := !![(p : ℚ), (i : ℚ); 0, 1] with hN
    have hNi : N⁻¹ = !![(p : ℚ)⁻¹, -(i : ℚ) / p; 0, 1] := by
      rw [Matrix.inv_eq_left_inv]
      ext j k; fin_cases j <;> fin_cases k <;> simp [hN, Matrix.mul_apply, Fin.sum_univ_two, hp0]
      field_simp; ring
    have hdet : PUnit p (N⁻¹ * M').det := by
      have : (N⁻¹ * M').det = δ / p := by
        rw [Matrix.det_mul, hNi, Matrix.det_fin_two_of]; field_simp; simp [hδdef]
      rw [this]; exact hδu
    have hWN := finish N (by rw [hNi]; exact hent) hdet
    have hE : colsM ((p : ℤ) * (cols p v).1.1) 0 ((cols p v).2.1 + (i : ℤ) * (cols p v).1.1)
        (cols p v).2.2 = C * N := by
      ext j k; fin_cases j <;> fin_cases k <;>
        simp [colsM, hCdef, hN, Matrix.mul_apply, Fin.sum_univ_two, hc12] <;> ring
    have hd : (p : ℤ) * (cols p v).1.1 * (cols p v).2.2 -
        ((cols p v).2.1 + (i : ℤ) * (cols p v).1.1) * 0 ≠ 0 := by
      simp only [mul_zero, sub_zero]
      rw [mul_assoc]; exact mul_ne_zero (by exact_mod_cast hp.out.ne_zero) hCdetZ
    have := toNF N hWN _ _ _ _ hE hd
    unfold neighbours
    rw [this]
    exact List.mem_append_left _ (List.mem_map.mpr ⟨(i : ℤ), by simp [hi], rfl⟩)
  by_cases hcu : PUnit p (M' 1 0)
  · obtain ⟨i, hi, hxi⟩ := resid (M' 0 0 / M' 1 0) ((hM'e 0 0).mul hcu.2.2)
    apply case_i i hi
    intro j k
    fin_cases j <;> fin_cases k <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · have : (p : ℚ)⁻¹ * M' 0 0 + -(i : ℚ) / p * M' 1 0 = M' 1 0 * ((M' 0 0 / M' 1 0 - i) / p) := by
        field_simp [hcu.1]; ring
      rw [this]; exact (hM'e 1 0).mul hxi
    · have : (p : ℚ)⁻¹ * M' 0 1 + -(i : ℚ) / p * M' 1 1 =
          -(δ / p) * (M' 1 0)⁻¹ + ((M' 0 0 / M' 1 0 - i) / p) * M' 1 1 := by
        rw [hδdef, Matrix.det_fin_two]; field_simp [hcu.1]; ring
      rw [this]; exact (hdivδ.neg.mul hcu.2.2).add (hxi.mul (hM'e 1 1))
    · exact hM'e 1 0
    · exact hM'e 1 1
  by_cases hdu : PUnit p (M' 1 1)
  · obtain ⟨i, hi, hxi⟩ := resid (M' 0 1 / M' 1 1) ((hM'e 0 1).mul hdu.2.2)
    apply case_i i hi
    intro j k
    fin_cases j <;> fin_cases k <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · have : (p : ℚ)⁻¹ * M' 0 0 + -(i : ℚ) / p * M' 1 0 =
          (δ / p) * (M' 1 1)⁻¹ + ((M' 0 1 / M' 1 1 - i) / p) * M' 1 0 := by
        rw [hδdef, Matrix.det_fin_two]; field_simp [hdu.1]; ring
      rw [this]; exact (hdivδ.mul hdu.2.2).add (hxi.mul (hM'e 1 0))
    · have : (p : ℚ)⁻¹ * M' 0 1 + -(i : ℚ) / p * M' 1 1 = M' 1 1 * ((M' 0 1 / M' 1 1 - i) / p) := by
        field_simp [hdu.1]; ring
      rw [this]; exact (hM'e 1 1).mul hxi
    · exact hM'e 1 0
    · exact hM'e 1 1
  · -- both lower entries divisible by `p`: the last neighbour
    have hdiv : ∀ y : ℚ, PInt p y → ¬ PUnit p y → PInt p (y / p) := by
      intro y hy hnu
      by_cases h0 : y = 0
      · rw [h0, zero_div]; exact PInt.zero
      · exact TreeSpec.PInt.div_p_of_not_unit hy h0 (fun hi => hnu ⟨h0, hy, hi⟩)
    set N : M2 := !![1, 0; 0, (p : ℚ)] with hN
    have hNi : N⁻¹ = !![1, 0; 0, (p : ℚ)⁻¹] := by
      rw [Matrix.inv_eq_left_inv]
      ext j k; fin_cases j <;> fin_cases k <;> simp [hN, Matrix.mul_apply, Fin.sum_univ_two, hp0]
    have hdet : PUnit p (N⁻¹ * M').det := by
      have : (N⁻¹ * M').det = δ / p := by
        rw [Matrix.det_mul, hNi, Matrix.det_fin_two_of]; field_simp; simp [hδdef]
      rw [this]; exact hδu
    have hent : ∀ j k, PInt p ((N⁻¹ * M') j k) := by
      rw [hNi]; intro j k
      fin_cases j <;> fin_cases k <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      · exact hM'e 0 0
      · exact hM'e 0 1
      · rw [mul_comm, ← div_eq_mul_inv]; exact hdiv _ (hM'e 1 0) hcu
      · rw [mul_comm, ← div_eq_mul_inv]; exact hdiv _ (hM'e 1 1) hdu
    have hWN := finish N hent hdet
    have hE : colsM (cols p v).1.1 0 ((p : ℤ) * (cols p v).2.1) ((p : ℤ) * (cols p v).2.2) = C * N := by
      ext j k; fin_cases j <;> fin_cases k <;>
        simp [colsM, hCdef, hN, Matrix.mul_apply, Fin.sum_univ_two, hc12] <;> ring
    have hd : (cols p v).1.1 * ((p : ℤ) * (cols p v).2.2) - ((p : ℤ) * (cols p v).2.1) * 0 ≠ 0 := by
      simp only [mul_zero, sub_zero]
      rw [mul_left_comm]; exact mul_ne_zero (by exact_mod_cast hp.out.ne_zero) hCdetZ
    have := toNF N hWN _ _ _ _ hE hd
    unfold neighbours
    rw [this]
    exact List.mem_append_right _ (List.mem_singleton.mpr rfl)

end MonsterCN.Neighbours
