import MonsterCN.Width

/-!
# Positivity and lattice condition on the twisted weights (paper step 13), proved

At a pole cusp `1/k` (`k ∣ n`, `k < n`) of `T_g`, let `w` be the width of `1/k` in `G_g`
(`IsWidth f h k w`). From the cited inputs `Moon.Inputs` alone:

* `lat_of_width` — `(n/k)/w ∈ ℤ`: `γ_k T^{n/k} γ_k⁻¹` is an integer matrix of determinant one with
  lower-left entry `−nk`, so it lies in `Γ₀(n) ⊆ Γ₀(n|h) ⊆ G_g`;
* `pos_of_width` — `1 < h w`. Take `A ∈ SL₂(ℤ)` with `A∞ = 1/k` and `g₀ ∈ G_g` with `g₀A∞ = ∞`
  (`cusp_lemma`); `β = g₀A` acts as `τ ↦ rτ + s`. Conjugating the width translation gives
  `T^{rw} ∈ G_g`, so `rw ∈ (1/h)ℤ_{>0}` (`trans_of`). By `dlm` and `pos`,
  `T_g(Aτ)·q → 0`, while `T_g(Aτ) = ζ₀⁻¹ T_g(rτ + s)` grows like `|q|^{−r}`; so `r < 1`, and
  `h w > h r w ≥ 1`.
* `filt_of_width` — both, in the form used by `Width.rhoList_ok`.

This replaces the former cited field `Vnat.Model.rho_filt`.
-/

namespace MonsterCN.Width

open Complex Filter Topology MonsterCN.Moon MonsterCN.TreeSpec

variable {n h : ℕ} {t : ℤ} {f : ℂ → ℂ} {Ztw : ℤ → ℤ → ℂ → ℂ}

/-- **Lattice condition**: `n/k` is a multiple of the width of `1/k`. -/
theorem lat_of_width (I : Inputs n h t f Ztw) {k : ℕ} (hk : k ∣ n) (hk0 : 0 < k) {w : ℚ}
    (hw : IsWidth f h k w) : ∃ z : ℤ, ((n / k : ℕ) : ℚ) = z * w := by
  obtain ⟨m, rfl⟩ := hk
  rw [Nat.mul_div_cancel_left m hk0]
  apply (hw.2 m).mp
  set M : ZM := !![1 - (k : ℤ) * m, m; -((k : ℤ) * k * m), 1 + k * m] with hMdef
  have hM : ctrans k (m : ℚ) = zq M := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [ctrans, M]
  rw [hM]
  apply G0nh_sub I
  apply zq_G0nh I.h_pos I.h_dvd
  · simp only [M, Matrix.det_fin_two_of]; ring
  · simp only [M, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_zero,
      Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons]
    exact ⟨-(k : ℤ), by push_cast; ring⟩

/-- **Positivity**: at a pole cusp `1/k` with `n ∤ k`, the width satisfies `1 < h w`. -/
theorem pos_of_width (I : Inputs n h t f Ztw) {k : ℕ} (hkn : ¬ (n : ℤ) ∣ k)
    (hp : Mask.PoleQ f 1 k) {w : ℚ} (hw : IsWidth f h k w) : 1 < (h : ℚ) * w := by
  obtain ⟨A, hA1, hA00, hA10, hpA⟩ := hp
  obtain ⟨g0, hg0, h10⟩ := (cusp_lemma I A hA1).mp hpA
  have hg0' := hg0
  obtain ⟨hg0d, ζ0, hζ0, hE0⟩ := hg0
  have hAd : (zq A).det = 1 := by rw [zq_det, hA1]; simp
  have hAdpos : (0 : ℚ) < (zq A).det := by rw [hAd]; norm_num
  set β : M2 := g0 * zq A with hβ
  have hβd : 0 < β.det := by rw [hβ, Matrix.det_mul, hAd, mul_one]; exact hg0d
  set u := β 0 0 with hu
  set v := β 0 1 with hv
  set w' := β 1 1 with hw'
  have huw : 0 < u * w' := by
    have := hβd; rw [Matrix.det_fin_two, h10] at this; simpa using this
  have hw0 : w' ≠ 0 := by rintro h0; rw [h0, mul_zero] at huw; exact lt_irrefl _ huw
  set r : ℚ := u / w' with hr
  have hrpos : 0 < r := by
    rw [hr, show u / w' = u * w' / (w' * w') by field_simp]
    exact div_pos huw (mul_self_pos.mpr hw0)
  -- the width translation, conjugated by `β`, is `T^{r w}`
  have htr : !![(1 : ℚ), r * w; 0, 1] ∈ Gg f h := by
    have hc : ctrans k w ∈ Gg f h := (hw.2 w).mpr ⟨1, by simp⟩
    have hX := Gg_mul I.h_pos (Gg_mul I.h_pos hg0' hc) (Gg_inv I.h_pos hg0')
    have hdA : A 1 1 = 1 + k * A 0 1 := by
      have := hA1; rw [Matrix.det_fin_two, hA00, hA10] at this; linarith
    have e1 : ctrans k w * zq A = zq A * !![(1 : ℚ), w; 0, 1] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [ctrans, Matrix.mul_apply, Fin.sum_univ_two, hA00, hA10, hdA] <;> ring
    have e2 : β * !![(1 : ℚ), w; 0, 1] = !![(1 : ℚ), r * w; 0, 1] * β := by
      have h10' : β 1 0 = 0 := h10
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, h10'] <;> rw [hr] <;> field_simp <;> ring
    have hu0 : IsUnit g0.det := isUnit_iff_ne_zero.mpr hg0d.ne'
    have hβu : IsUnit β.det := isUnit_iff_ne_zero.mpr hβd.ne'
    have key : g0 * ctrans k w * g0⁻¹ = !![(1 : ℚ), r * w; 0, 1] := by
      calc g0 * ctrans k w * g0⁻¹ = g0 * ctrans k w * g0⁻¹ * β * β⁻¹ := by
              rw [Matrix.mul_assoc _ β, Matrix.mul_nonsing_inv _ hβu, Matrix.mul_one]
        _ = g0 * (ctrans k w * zq A) * β⁻¹ := by
              rw [hβ]; simp only [Matrix.mul_assoc]
              rw [← Matrix.mul_assoc g0⁻¹ g0, Matrix.nonsing_inv_mul _ hu0, Matrix.one_mul]
        _ = β * !![(1 : ℚ), w; 0, 1] * β⁻¹ := by
              rw [e1, hβ]; simp only [Matrix.mul_assoc]
        _ = !![(1 : ℚ), r * w; 0, 1] := by
              rw [e2, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hβu, Matrix.mul_one]
    rw [← key]; exact hX
  obtain ⟨z, hz⟩ := trans_of I (r * w) htr
  -- `r < 1`, from `dlm` and `pos`
  have hr1 : r < 1 := by
    by_contra hge
    push_neg at hge
    have hζ0n : ‖ζ0‖ = 1 := norm_root I.h_pos hζ0
    have hrel : ∀ z : ℂ, 0 < z.im → f (mob β z) = ζ0 * f (mob (zq A) z) := by
      intro z hz
      rw [hβ, mob_mul hg0d.ne' hAdpos hz]
      exact hE0 _ (mob_im_pos hAdpos hz)
    have hw0R : ((w' : ℚ) : ℝ) ≠ 0 := by exact_mod_cast hw0
    have hw0C : (((w' : ℚ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hw0
    have hβv : ∀ y : ℝ, mob β (vl 0 y) = vl ((v / w' : ℚ) : ℝ) ((r : ℝ) * y) := by
      intro y
      have h10' : β 1 0 = 0 := h10
      simp only [mob, mobR, toR_apply, h10', vl, Rat.cast_zero, Complex.ofReal_zero, zero_mul,
        zero_add]
      rw [← hu, ← hv, ← hw', hr]
      have hw0C' : ((w' : ℚ) : ℂ) ≠ 0 := by exact_mod_cast hw0
      push_cast
      field_simp
      ring
    have hrR : (0 : ℝ) < r := by exact_mod_cast hrpos
    have hF : Tendsto (fun y : ℝ => f (mob β (vl 0 y)) * ee (mob β (vl 0 y))) atTop (𝓝 1) := by
      simp_rw [hβv]
      exact (I.qexp _).comp (tendsto_id.const_mul_atTop hrR)
    have hd : ¬ (n : ℤ) ∣ A 1 0 := by rw [hA10]; exact hkn
    obtain ⟨σ, hσ⟩ := I.dlm A hA1
    have hP := (I.pos (A 1 0) (A 1 1) hd 0).const_mul σ
    rw [mul_zero] at hP
    have hQ : Tendsto (fun y : ℝ => f (mob (zq A) (vl 0 y)) * ee (vl 0 y)) atTop (𝓝 0) := by
      refine hP.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with y hy
      rw [hσ _ (by simpa using hy)]; ring
    have hge' : (1 : ℝ) ≤ r := by exact_mod_cast hge
    have hnorm : ∀ y : ℝ, 0 < y → ‖f (mob β (vl 0 y)) * ee (mob β (vl 0 y))‖ ≤
        ‖f (mob (zq A) (vl 0 y)) * ee (vl 0 y)‖ := by
      intro y hy
      have e := hrel (vl 0 y) (by simpa using hy)
      rw [norm_mul, e, norm_mul, hζ0n, one_mul, norm_mul, norm_ee, norm_ee, hβv]
      simp only [vl_im]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply Real.exp_le_exp.mpr
      have hk := mul_nonneg (mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hge')) hy.le
      nlinarith [hk]
    have h1 := hF.norm
    have h0 := hQ.norm
    rw [norm_one] at h1
    rw [norm_zero] at h0
    have ev1 : ∀ᶠ y in atTop, (1 / 2 : ℝ) < ‖f (mob β (vl 0 y)) * ee (mob β (vl 0 y))‖ :=
      h1.eventually (lt_mem_nhds (by norm_num))
    have ev0 : ∀ᶠ y in atTop, ‖f (mob (zq A) (vl 0 y)) * ee (vl 0 y)‖ < 1 / 2 :=
      h0.eventually (gt_mem_nhds (by norm_num))
    obtain ⟨y, h1y, h0y, hy⟩ := (ev1.and (ev0.and (eventually_gt_atTop 0))).exists
    have := hnorm y hy
    linarith
  -- conclude
  have hh0 : (0 : ℚ) < h := by exact_mod_cast I.h_pos
  have hrw : 0 < r * w := mul_pos hrpos hw.1
  have hz0 : (0 : ℚ) < z := by
    have : (0 : ℚ) < (z : ℚ) / h := hz ▸ hrw
    exact (div_pos_iff_of_pos_right hh0).mp this
  have hz1 : (1 : ℚ) ≤ z := by
    have : (0 : ℤ) < z := by exact_mod_cast hz0
    exact_mod_cast this
  have e : (h : ℚ) * (r * w) = z := by rw [hz]; field_simp
  nlinarith [mul_pos hh0 hw.1]

/-- **Both filter conditions** at a pole cusp `1/k`, `k < n`, with width `w`. -/
theorem filt_of_width (I : Inputs n h t f Ztw) {k : ℕ} (hk : k ∣ n) (hk0 : 0 < k) (hkn : k < n)
    (hp : Mask.PoleQ f 1 k) {w : ℚ} (hw : IsWidth f h k w) :
    1 < (h : ℚ) * w ∧ ∃ z : ℤ, ((n / k : ℕ) : ℚ) = z * w := by
  refine ⟨pos_of_width I ?_ hp hw, lat_of_width I hk hk0 hw⟩
  rintro ⟨c, hc⟩
  have hc' : (k : ℤ) = n * c := hc
  rcases lt_trichotomy c 0 with hneg | h0 | hpos
  · have : (n : ℤ) * c < 0 := mul_neg_of_pos_of_neg (by exact_mod_cast I.n_pos) hneg
    omega
  · rw [h0, mul_zero] at hc'; omega
  · have : (n : ℤ) ≤ n * c := le_mul_of_one_le_right (by positivity) hpos
    omega

end MonsterCN.Width
