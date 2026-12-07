import MonsterCN.Width

/-!
# Atkin–Lehner blocks determine their group (paper step 12)

If every point of the block `J` is the image `W_e b₀` of the base point under an Atkin–Lehner
matrix of level `m = n/h` (`Classify.chkAL`), then
`G' = ⋃_{(e, W_e, o) ∈ al, o ∈ J} W_e · Γ₀(m)Q^×` (`al_mem`), and two Atkin–Lehner matrices for the
same Hall divisor `e` differ by `Γ₀(m)` (`al_quot`). Hence the group of an Atkin–Lehner block is
determined by its list of Hall divisors `W`.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace MonsterCN.ALGroup

open MonsterCN.Tree MonsterCN.TreeSpec MonsterCN.Link MonsterCN.Classify MonsterCN.Assembly
  MonsterCN.GZ MonsterCN.Mask MonsterCN.Width MonsterCN.FSComplete

theorem isAL_spec {m e : ℕ} {W : Mat} (hm : 0 < m) (h : Classify.isAL m e W = true) :
    e ∣ m ∧ (e : ℤ) ∣ W.1 ∧ (e : ℤ) ∣ W.2.2.2 ∧ (m : ℤ) ∣ W.2.2.1 ∧ detM W = e ∧ 0 < e := by
  obtain ⟨a, b, c, d⟩ := W
  simp only [Classify.isAL, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨he, -⟩, ha⟩, hd⟩, hc⟩, hdet⟩ := h
  refine ⟨he, Int.dvd_of_emod_eq_zero ha, Int.dvd_of_emod_eq_zero hd, Int.dvd_of_emod_eq_zero hc,
    by simp only [detM]; exact hdet, Nat.pos_of_ne_zero ?_⟩
  rintro rfl
  exact hm.ne' (Nat.eq_zero_of_zero_dvd he)

/-- **Two Atkin–Lehner matrices for the same `e` differ by `Γ₀(m)`.** -/
theorem al_quot {m e : ℕ} (hm : 0 < m) {W W' : Mat} (h1 : Classify.isAL m e W = true)
    (h2 : Classify.isAL m e W' = true) : (matQ W)⁻¹ * matQ W' ∈ G0sc m := by
  obtain ⟨he, ⟨x, hx⟩, ⟨w, hw⟩, ⟨z, hz⟩, hdet, he0⟩ := isAL_spec hm h1
  obtain ⟨-, ⟨x', hx'⟩, ⟨w', hw'⟩, ⟨z', hz'⟩, hdet', -⟩ := isAL_spec hm h2
  obtain ⟨k, hk⟩ := he
  obtain ⟨a, b, c, d⟩ := W
  obtain ⟨a', b', c', d'⟩ := W'
  simp only at hx hw hz hx' hw' hz'
  simp only [detM] at hdet hdet'
  subst hx hw hz hx' hw' hz' hk
  have he' : (e : ℤ) ≠ 0 := by exact_mod_cast he0.ne'
  -- `e x w − b k z = 1`
  have hrel : (e : ℤ) * x * w - b * k * z = 1 := by
    apply mul_left_cancel₀ he'
    push_cast at hdet; linear_combination hdet
  have hrel' : (e : ℤ) * x' * w' - b' * k * z' = 1 := by
    apply mul_left_cancel₀ he'
    push_cast at hdet'; linear_combination hdet'
  set γ : M2 := !![((w * (e * x') - b * k * z' : ℤ) : ℚ), ((w * b' - b * w' : ℤ) : ℚ);
    ((((e * k : ℕ) : ℤ) * (x * z' - z * x') : ℤ) : ℚ), ((-(k * z * b') + x * (e * w') : ℤ) : ℚ)] with hγ
  have hWγ : matQ (e * x, b, ((e * k : ℕ) : ℤ) * z, e * w) * γ = matQ (e * x', b', ((e * k : ℕ) : ℤ) * z', e * w') := by
    have r := congrArg (Int.cast : ℤ → ℚ) hrel
    push_cast at r
    ext i j; fin_cases i <;> fin_cases j <;> simp [matQ, hγ, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination ((e : ℚ) * x') * r
    · linear_combination (b' : ℚ) * r
    · linear_combination ((e : ℚ) * k * z') * r
    · linear_combination ((e : ℚ) * w') * r
  have hdW : (matQ (e * x, b, ((e * k : ℕ) : ℤ) * z, e * w)).det ≠ 0 := by
    rw [matQ_det]; simp only [detM]; rw [hdet]; exact_mod_cast he0.ne'
  have hq : (matQ (e * x, b, ((e * k : ℕ) : ℤ) * z, e * w))⁻¹ * matQ (e * x', b', ((e * k : ℕ) : ℤ) * z', e * w') = γ := by
    rw [← hWγ, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdW),
      Matrix.one_mul]
  rw [hq]
  refine ⟨1, one_ne_zero, γ, ?_, ?_, ⟨((e * k : ℕ) : ℤ) * (x * z' - z * x'), by simp [hγ], dvd_mul_right _ _⟩,
    by simp⟩
  · intro i j; fin_cases i <;> fin_cases j
    · exact ⟨w * (e * x') - b * k * z', by rw [hγ]; rfl⟩
    · exact ⟨w * b' - b * w', by rw [hγ]; rfl⟩
    · exact ⟨((e * k : ℕ) : ℤ) * (x * z' - z * x'), by rw [hγ]; rfl⟩
    · exact ⟨-(k * z * b') + x * (e * w'), by rw [hγ]; rfl⟩
  · have hd := congrArg Matrix.det hWγ
    rw [Matrix.det_mul, matQ_det, matQ_det] at hd
    simp only [detM] at hd
    rw [hdet, hdet'] at hd
    have : ((e : ℤ) : ℚ) ≠ 0 := by exact_mod_cast he'
    exact (mul_eq_left₀ this).mp hd

/-- **The group of an Atkin–Lehner block.** -/
theorem al_mem {n h : ℕ} {d : CD} (hS : SPrime d) (hB : chkB d = true)
    (hb : baseOK n h d = true) (hm : 0 < n / h) (hSm : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ n / h → ℓ ∈ d.S)
    {G' : Set M2} (hG : GHyp (n / h) h G') (hall : ∀ g ∈ G', ∃ o < d.O.length, Hit d g o)
    {J : List ℕ} (hit : ∀ o < d.O.length, (∃ g ∈ G', Hit d g o) ↔ o ∈ J)
    {al : List (ℕ × Mat × ℕ)} (hal : chkAL (n / h) d al = true)
    (hisal : (J.all fun o => al.any fun w => w.2.2 == o) = true) (g : M2) :
    g ∈ G' ↔ ∃ w ∈ al, w.2.2 ∈ J ∧ (matQ w.2.1)⁻¹ * g ∈ G0sc (n / h) := by
  simp only [chkAL, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.mem_range,
    beq_iff_eq] at hal
  have hw : ∀ w ∈ al, w.2.2 < d.O.length ∧ Hit d (matQ w.2.1) w.2.2 ∧ OffS d.S (matQ w.2.1) ∧
      (matQ w.2.1).det ≠ 0 := by
    intro w hwal
    obtain ⟨⟨hisw, hlt⟩, hlact⟩ := hal w hwal
    obtain ⟨he, -, -, -, hdet, he0⟩ := isAL_spec hm hisw
    have hpos : 0 < detM w.2.1 := by rw [hdet]; exact_mod_cast he0
    refine ⟨hlt, fun j hj => ?_, int_offS' _ hpos ?_, by rw [matQ_det]; exact_mod_cast hpos.ne'⟩
    · haveI := Fact.mk (hS j hj)
      rw [← hlact j hj]
      exact ⟨act_LEq _ hpos.ne' _, act_LEq _ hpos.ne' _⟩
    · intro ℓ hℓ hℓS hd
      rw [hdet, Int.natAbs_natCast] at hd
      exact hℓS (hSm ℓ hℓ (hd.trans he))
  constructor
  · intro hg
    obtain ⟨o, ho, hgo⟩ := hall g hg
    have hoJ := (hit o ho).mp ⟨g, hg, hgo⟩
    simp only [List.all_eq_true, List.any_eq_true, beq_iff_eq] at hisal
    obtain ⟨w, hwal, rfl⟩ := hisal o hoJ
    obtain ⟨-, hWo, hoff, hdW⟩ := hw w hwal
    refine ⟨w, hwal, hoJ, ?_⟩
    have hq := hit_quot d hS hB hdW hWo hgo
    exact stab_hit hS hB hb hm hSm (hoff.inv.mul (offS_G hG d.S hSm g hg)) hq
  · rintro ⟨w, hwal, hoJ, hγ⟩
    obtain ⟨hlt, hWo, hoff, hdW⟩ := hw w hwal
    obtain ⟨g', hg', hg'o⟩ := (hit _ hlt).mpr hoJ
    have hd' : g'.det ≠ 0 := (hG.det_pos g' hg').ne'
    have hq := hit_quot d hS hB hd' hg'o hWo
    have h0 := stab_hit hS hB hb hm hSm ((offS_G hG d.S hSm g' hg').inv.mul hoff) hq
    have hW : matQ w.2.1 ∈ G' := by
      have := hG.mul g' hg' _ (hG.gamma0 h0)
      rwa [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd'),
        Matrix.one_mul] at this
    have := hG.mul _ hW _ (hG.gamma0 hγ)
    rwa [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdW),
      Matrix.one_mul] at this

end MonsterCN.ALGroup
