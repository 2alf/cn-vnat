import MonsterCN.Moon6
import Mathlib.NumberTheory.ModularForms.NormTrace

/-!
# Hauptmodul uniqueness in weight zero (paper step 12, coherence)

Two moonshine functions `T_g`, `T_{g'}` of the same order `n`, both with `h = 1`, holomorphic on the
upper half plane, with the **same** moonshine group `G_g = G_{g'}` and `q`-expansions
`q⁻¹ + a₁ q + a₂ q² + O(q³)`, have the same `a₁`.

Proof: `F = T_g − T_{g'}` is `Γ₀(n)`-invariant (`Inputs.ems_w` with `h = 1`), holomorphic, and
bounded at every cusp: at a cusp `A∞` where either function has a pole, `A∞ = g⁻¹∞` with
`g ∈ G_g = G_{g'}` (`cusp_lemma`), so `F ∘ A = F ∘ U` with `U = gA` upper triangular, and `F` is
bounded near `∞` by the `q`-expansions; elsewhere both functions are bounded. So `F` is a modular
form of weight `0` for `Γ₀(n)`, hence constant (Mathlib: `ModularForm.eq_const_of_weight_zero`),
and comparing `q`-expansions gives `a₁ = a₁'`.
-/

namespace MonsterCN.Moon

open Complex Filter Topology UpperHalfPlane ModularForm CongruenceSubgroup
open scoped MatrixGroups ModularForm

variable {n : ℕ} {t t' : ℤ} {f f' : ℂ → ℂ} {Ztw Ztw' : ℤ → ℤ → ℂ → ℂ}

theorem ee_norm_le_one {z : ℂ} (hz : 0 ≤ z.im) : ‖ee z‖ ≤ 1 := by
  rw [norm_ee]
  apply Real.exp_le_one_iff.mpr
  have := Real.pi_pos
  nlinarith

/-- `T_g − T_{g'}` is bounded near `∞`. -/
theorem bound_inf {a1 a2 a1' a2' : ℂ} (hq : QExp2 f a1 a2) (hq' : QExp2 f' a1' a2') :
    ∃ C : ℝ, ∀ z : ℂ, 1 ≤ z.im → ‖f z - f' z‖ ≤ C := by
  obtain ⟨C1, h1⟩ := hq
  obtain ⟨C2, h2⟩ := hq'
  refine ⟨|C1| + |C2| + (‖a1 - a1'‖ + ‖a2 - a2'‖), fun z hz => ?_⟩
  have hx0 : 0 ≤ ‖ee z‖ := norm_nonneg _
  have hx : ‖ee z‖ ≤ 1 := ee_norm_le_one (by linarith)
  have hy : ‖ee (2 * z)‖ ≤ 1 := ee_norm_le_one (by simp; linarith)
  have hx3 : ‖ee z‖ ^ 3 ≤ 1 := pow_le_one₀ hx0 hx
  have t1 : C1 * ‖ee z‖ ^ 3 ≤ |C1| :=
    (mul_le_mul_of_nonneg_right (le_abs_self C1) (pow_nonneg hx0 3)).trans
      (mul_le_of_le_one_right (abs_nonneg _) hx3)
  have t2 : C2 * ‖ee z‖ ^ 3 ≤ |C2| :=
    (mul_le_mul_of_nonneg_right (le_abs_self C2) (pow_nonneg hx0 3)).trans
      (mul_le_of_le_one_right (abs_nonneg _) hx3)
  have e : f z - f' z = (f z - (ee (-z) + a1 * ee z + a2 * ee (2 * z))) -
      (f' z - (ee (-z) + a1' * ee z + a2' * ee (2 * z))) +
      ((a1 - a1') * ee z + (a2 - a2') * ee (2 * z)) := by ring
  rw [e]
  have s1 := mul_le_of_le_one_right (norm_nonneg (a1 - a1')) hx
  have s2 := mul_le_of_le_one_right (norm_nonneg (a2 - a2')) hy
  calc _ ≤ ‖(f z - (ee (-z) + a1 * ee z + a2 * ee (2 * z))) -
        (f' z - (ee (-z) + a1' * ee z + a2' * ee (2 * z)))‖ +
        ‖(a1 - a1') * ee z + (a2 - a2') * ee (2 * z)‖ := norm_add_le _ _
    _ ≤ (‖f z - (ee (-z) + a1 * ee z + a2 * ee (2 * z))‖ +
        ‖f' z - (ee (-z) + a1' * ee z + a2' * ee (2 * z))‖) +
        (‖(a1 - a1') * ee z‖ + ‖(a2 - a2') * ee (2 * z)‖) :=
      add_le_add (norm_sub_le _ _) (norm_add_le _ _)
    _ ≤ _ := by
      rw [norm_mul, norm_mul]
      linarith [h1 z hz, h2 z hz]

theorem im_mob_tri {U : TreeSpec.M2} (h10 : U 1 0 = 0) (z : ℂ) :
    (mob U z).im = (U.det : ℝ) / ((U 1 1 : ℝ)) ^ 2 * z.im := by
  rw [mob, im_mobR, toR_det]
  simp only [toR_apply, h10, Rat.cast_zero, Complex.ofReal_zero, zero_mul, zero_add,
    Complex.normSq_ofReal]
  ring

/-- **`T_g − T_{g'}` is bounded at every cusp** when the two moonshine groups agree. -/
theorem bdd_all (I : Inputs n 1 t f Ztw) (I' : Inputs n 1 t' f' Ztw')
    (hG : Gg f 1 = Gg f' 1) {a1 a2 a1' a2' : ℂ} (hq : QExp2 f a1 a2) (hq' : QExp2 f' a1' a2')
    (A : ZM) (hA : A.det = 1) :
    ∃ C Y : ℝ, ∀ z : ℂ, 0 < z.im → Y ≤ z.im → ‖f (mob (zq A) z) - f' (mob (zq A) z)‖ ≤ C := by
  obtain ⟨C0, hC0⟩ := bound_inf hq hq'
  have red : ∀ g ∈ Gg f 1, (g * zq A) 1 0 = 0 →
      ∃ C Y : ℝ, ∀ z : ℂ, 0 < z.im → Y ≤ z.im → ‖f (mob (zq A) z) - f' (mob (zq A) z)‖ ≤ C := by
    intro g hg h10
    have hg' : g ∈ Gg f' 1 := hG ▸ hg
    have hdA : (zq A).det = 1 := by rw [zq_det, hA]; simp
    have hdU : 0 < (g * zq A).det := by rw [Matrix.det_mul, hdA, mul_one]; exact hg.1
    have hAU : zq A = g⁻¹ * (g * zq A) := by
      rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hg.1.ne'),
        Matrix.one_mul]
    have key : ∀ F : ℂ → ℂ, g⁻¹ ∈ Gg F 1 → ∀ z : ℂ, 0 < z.im →
        F (mob (zq A) z) = F (mob (g * zq A) z) := by
      intro F hF z hz
      obtain ⟨hd, ζ, hζ, hE⟩ := hF
      rw [pow_one] at hζ
      rw [hAU, mob_mul hd.ne' hdU hz, ← hAU, hE _ (mob_im_pos hdU hz), hζ, one_mul]
    have hdet : (g * zq A).det = (g * zq A) 0 0 * (g * zq A) 1 1 := by
      rw [Matrix.det_fin_two, h10]; ring
    have hu : ((g * zq A) 1 1 : ℝ) ≠ 0 := by
      intro h0
      have : (g * zq A) 1 1 = 0 := by exact_mod_cast h0
      rw [hdet, this, mul_zero] at hdU; exact lt_irrefl _ hdU
    have hD : (0 : ℝ) < ((g * zq A).det : ℝ) := by exact_mod_cast hdU
    refine ⟨C0, ((g * zq A) 1 1 : ℝ) ^ 2 / ((g * zq A).det : ℝ), fun z hz hY => ?_⟩
    rw [key f (Gg_inv one_pos hg) z hz, key f' (Gg_inv one_pos hg') z hz]
    apply hC0
    rw [im_mob_tri h10]
    calc (1 : ℝ) = ((g * zq A).det : ℝ) / ((g * zq A) 1 1 : ℝ) ^ 2 *
          (((g * zq A) 1 1 : ℝ) ^ 2 / ((g * zq A).det : ℝ)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hY (by positivity)
  by_cases hp : PoleAt f A
  · obtain ⟨g, hg, h10⟩ := (cusp_lemma I A hA).mp hp
    exact red g hg h10
  by_cases hp' : PoleAt f' A
  · obtain ⟨g, hg, h10⟩ := (cusp_lemma I' A hA).mp hp'
    exact red g (by rw [hG]; exact hg) h10
  obtain ⟨C1, Y1, h1⟩ := not_not.mp hp
  obtain ⟨C2, Y2, h2⟩ := not_not.mp hp'
  refine ⟨C1 + C2, max Y1 Y2, fun z hz hY => ?_⟩
  calc _ ≤ ‖f (mob (zq A) z)‖ + ‖f' (mob (zq A) z)‖ := norm_sub_le _ _
    _ ≤ C1 + C2 := add_le_add (h1 z hz (le_trans (le_max_left _ _) hY))
        (h2 z hz (le_trans (le_max_right _ _) hY))

theorem coe_sl_smul (γ : SL(2, ℤ)) (τ : ℍ) : ((γ • τ : ℍ) : ℂ) = mob (zq (γ : ZM)) τ := by
  rw [coe_specialLinearGroup_apply]
  simp [mob, mobR, toR, zq]

/-- **`T_g − T_{g'}` is constant** (a modular form of weight zero for `Γ₀(n)`). -/
theorem diff_const (hn : 0 < n) (I : Inputs n 1 t f Ztw) (I' : Inputs n 1 t' f' Ztw')
    (hf : DifferentiableOn ℂ f {z | 0 < z.im}) (hf' : DifferentiableOn ℂ f' {z | 0 < z.im})
    (hG : Gg f 1 = Gg f' 1) {a1 a2 a1' a2' : ℂ} (hq : QExp2 f a1 a2) (hq' : QExp2 f' a1' a2') :
    ∃ c : ℂ, ∀ z : ℂ, 0 < z.im → f z - f' z = c := by
  haveI : NeZero n := ⟨hn.ne'⟩
  have hinv : ∀ γ : SL(2, ℤ), γ ∈ Gamma0 n → ∀ τ : ℍ,
      f (γ • τ : ℍ) - f' (γ • τ : ℍ) = f τ - f' τ := by
    intro γ hγ τ
    have h10 : ((n * 1 : ℕ) : ℤ) ∣ (γ : ZM) 1 0 := by
      rw [Gamma0_mem] at hγ
      simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hγ
    rw [coe_sl_smul, I.ems_w _ γ.2 h10 τ τ.im_pos, I'.ems_w _ γ.2 h10 τ τ.im_pos, one_mul, one_mul]
  let mf : ModularForm ((Gamma0 n : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ)) 0 :=
    { toFun := fun τ : ℍ => f τ - f' τ
      slash_action_eq' := by
        intro A hA
        obtain ⟨γ, hγ, rfl⟩ := hA
        change (fun τ : ℍ => f τ - f' τ) ∣[(0 : ℤ)] γ = _
        funext τ
        rw [SL_slash_apply]
        simp only [neg_zero, zpow_zero, mul_one]
        exact hinv γ hγ τ
      holo' := by
        rw [UpperHalfPlane.mdifferentiable_iff]
        refine (hf.sub hf').congr fun z hz => ?_
        simp only [Function.comp_apply, ofComplex_apply_of_im_pos hz]
        rfl
      bdd_at_cusps' := by
        intro c hc
        rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
        rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
        intro γ _
        rw [isBoundedAtImInfty_iff]
        obtain ⟨C, Y, hCY⟩ := bdd_all I I' hG hq hq' (γ : ZM) γ.2
        refine ⟨C, Y, fun τ hτ => ?_⟩
        rw [SL_slash_apply]
        simp only [neg_zero, zpow_zero, mul_one]
        rw [coe_sl_smul]
        exact hCY τ τ.im_pos hτ }
  obtain ⟨c, hc⟩ := ModularForm.eq_const_of_weight_zero mf
  refine ⟨c, fun z hz => ?_⟩
  have := congrFun hc ⟨z, hz⟩
  exact this

/-- **Hauptmodul uniqueness** (weight `0`, `h = 1`): the same moonshine group forces the same `a₁`. -/
theorem a1_unique (hn : 0 < n) (I : Inputs n 1 t f Ztw) (I' : Inputs n 1 t' f' Ztw')
    (hf : DifferentiableOn ℂ f {z | 0 < z.im}) (hf' : DifferentiableOn ℂ f' {z | 0 < z.im})
    (hG : Gg f 1 = Gg f' 1) {a1 a2 a1' a2' : ℂ} (hq : QExp2 f a1 a2) (hq' : QExp2 f' a1' a2') :
    a1 = a1' := by
  obtain ⟨c, hc⟩ := diff_const hn I I' hf hf' hG hq hq'
  obtain ⟨C1, h1⟩ := hq
  obtain ⟨C2, h2⟩ := hq'
  -- along `z = i y`, `y ≥ 1`
  have est : ∀ y : ℝ, 1 ≤ y →
      ‖c - ((a1 - a1') * ee (Complex.I * y) + (a2 - a2') * ee (Complex.I * y) ^ 2)‖ ≤
        (|C1| + |C2|) * ‖ee (Complex.I * y)‖ ^ 3 := by
    intro y hy
    have hz : 1 ≤ (Complex.I * y).im := by simpa using hy
    have hpos : 0 < (Complex.I * y).im := by linarith
    have e2 : ee (2 * (Complex.I * y)) = ee (Complex.I * y) ^ 2 := by
      rw [ee_pow]; push_cast; ring_nf
    have e : c - ((a1 - a1') * ee (Complex.I * y) + (a2 - a2') * ee (Complex.I * y) ^ 2) =
        (f (Complex.I * y) - (ee (-(Complex.I * y)) + a1 * ee (Complex.I * y) +
          a2 * ee (2 * (Complex.I * y)))) -
        (f' (Complex.I * y) - (ee (-(Complex.I * y)) + a1' * ee (Complex.I * y) +
          a2' * ee (2 * (Complex.I * y)))) := by
      rw [← hc _ hpos, e2]; ring
    rw [e]
    have hx0 : 0 ≤ ‖ee (Complex.I * y)‖ ^ 3 := by positivity
    calc _ ≤ _ := norm_sub_le _ _
      _ ≤ C1 * ‖ee (Complex.I * y)‖ ^ 3 + C2 * ‖ee (Complex.I * y)‖ ^ 3 :=
          add_le_add (h1 _ hz) (h2 _ hz)
      _ ≤ _ := by
          have := mul_le_mul_of_nonneg_right (le_abs_self C1) hx0
          have := mul_le_mul_of_nonneg_right (le_abs_self C2) hx0
          nlinarith
  have hnorm : ∀ y : ℝ, ‖ee (Complex.I * y)‖ = Real.exp (-(2 * Real.pi) * y) := by
    intro y; rw [norm_ee]; simp
  have hle1 : ∀ y : ℝ, 1 ≤ y → ‖ee (Complex.I * y)‖ ≤ 1 := fun y hy =>
    ee_norm_le_one (by simp; linarith)
  set K := ‖a1 - a1'‖ + ‖a2 - a2'‖ + (|C1| + |C2|) with hK
  -- `c = 0`
  have hc0 : c = 0 := by
    apply zero_of_small (K := K)
    intro y hy
    rw [← hnorm]
    have hE := est y hy
    have hx0 : 0 ≤ ‖ee (Complex.I * y)‖ := norm_nonneg _
    have hx1 := hle1 y hy
    have b1 : ‖(a1 - a1') * ee (Complex.I * y) + (a2 - a2') * ee (Complex.I * y) ^ 2‖ ≤
        (‖a1 - a1'‖ + ‖a2 - a2'‖) * ‖ee (Complex.I * y)‖ := by
      calc _ ≤ ‖(a1 - a1') * ee (Complex.I * y)‖ + ‖(a2 - a2') * ee (Complex.I * y) ^ 2‖ :=
            norm_add_le _ _
        _ = ‖a1 - a1'‖ * ‖ee (Complex.I * y)‖ + ‖a2 - a2'‖ * ‖ee (Complex.I * y)‖ ^ 2 := by
            rw [norm_mul, norm_mul, norm_pow]
        _ ≤ _ := by
            have : ‖ee (Complex.I * y)‖ ^ 2 ≤ ‖ee (Complex.I * y)‖ := by nlinarith
            nlinarith [norm_nonneg (a2 - a2')]
    have b3 : (|C1| + |C2|) * ‖ee (Complex.I * y)‖ ^ 3 ≤ (|C1| + |C2|) * ‖ee (Complex.I * y)‖ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa using pow_le_pow_of_le_one hx0 hx1 (by norm_num : (1 : ℕ) ≤ 3)
    have := norm_sub_le (c - ((a1 - a1') * ee (Complex.I * y) + (a2 - a2') * ee (Complex.I * y) ^ 2))
      (-((a1 - a1') * ee (Complex.I * y) + (a2 - a2') * ee (Complex.I * y) ^ 2))
    simp only [sub_neg_eq_add, sub_add_cancel, norm_neg] at this
    nlinarith
  -- `a₁ = a₁'`
  have hd : a1 - a1' = 0 := by
    apply zero_of_small (K := ‖a2 - a2'‖ + (|C1| + |C2|))
    intro y hy
    rw [← hnorm]
    have hE := est y hy
    rw [hc0, zero_sub, norm_neg] at hE
    have hx0 : 0 < ‖ee (Complex.I * y)‖ := norm_pos_iff.mpr (ee_ne _)
    have hx1 := hle1 y hy
    have hsplit := norm_sub_le ((a1 - a1') * ee (Complex.I * y) + (a2 - a2') * ee (Complex.I * y) ^ 2)
      ((a2 - a2') * ee (Complex.I * y) ^ 2)
    simp only [add_sub_cancel_right, norm_mul, norm_pow] at hsplit
    have h3 : ‖ee (Complex.I * y)‖ ^ 3 ≤ ‖ee (Complex.I * y)‖ ^ 2 := by
      have : ‖ee (Complex.I * y)‖ ^ 3 = ‖ee (Complex.I * y)‖ ^ 2 * ‖ee (Complex.I * y)‖ := by ring
      rw [this]; exact mul_le_of_le_one_right (by positivity) hx1
    have key : ‖a1 - a1'‖ * ‖ee (Complex.I * y)‖ ≤
        (‖a2 - a2'‖ + (|C1| + |C2|)) * ‖ee (Complex.I * y)‖ ^ 2 := by
      have := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ |C1| + |C2|)
      nlinarith
    have : ‖a1 - a1'‖ ≤ (‖a2 - a2'‖ + (|C1| + |C2|)) * ‖ee (Complex.I * y)‖ := by
      have e : (‖a2 - a2'‖ + (|C1| + |C2|)) * ‖ee (Complex.I * y)‖ ^ 2 =
          ((‖a2 - a2'‖ + (|C1| + |C2|)) * ‖ee (Complex.I * y)‖) * ‖ee (Complex.I * y)‖ := by ring
      rw [e] at key
      exact le_of_mul_le_mul_right key hx0
    exact this
  exact sub_eq_zero.mp hd

end MonsterCN.Moon
