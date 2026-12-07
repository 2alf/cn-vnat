import Mathlib
import MonsterCN.Assembly7

/-!
# Moonshine group, part 1: Möbius action and the cusp at `∞`

Analytic layer for deriving `MHyp` (the facts about the moonshine group `G_g` used by the
classification) from the cited inputs about the McKay–Thompson series `f = T_g`.

* `mobR g z = (a z + b)/(c z + d)` for a real matrix `g`; `mob` for rational matrices.
* `ee z = e^{2Real.piiz}`, `vl x y = x + iy`.
* `Qexp f`: `f(x+iy)·e^{2Real.pii(x+iy)} → 1` as `y → ∞` for every `x` (the `q`-expansion
  `T_g = q⁻¹ + O(1)`).
* **`up_scal`**: if `f ∘ β = ζ f` for a real upper-triangular `β` of positive determinant, then
  `β` is a translation `τ ↦ τ + s` up to scalar and `ζ = e^{-2Real.piis}`.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

noncomputable section

namespace MonsterCN.Moon

open Complex Filter Topology MonsterCN.TreeSpec

abbrev MR := Matrix (Fin 2) (Fin 2) ℝ
abbrev ZM := Matrix (Fin 2) (Fin 2) ℤ

/-- Möbius action of a real `2×2` matrix on `ℂ`. -/
def mobR (g : MR) (z : ℂ) : ℂ := ((g 0 0 : ℂ) * z + g 0 1) / ((g 1 0 : ℂ) * z + g 1 1)

/-- Rational matrices as real matrices. -/
def toR (g : M2) : MR := (Rat.castHom ℝ).mapMatrix g

/-- Integer matrices as rational matrices. -/
def zq (A : ZM) : M2 := (Int.castRingHom ℚ).mapMatrix A

/-- Möbius action of a rational matrix. -/
def mob (g : M2) (z : ℂ) : ℂ := mobR (toR g) z

@[simp] theorem toR_apply (g : M2) (i j : Fin 2) : toR g i j = (g i j : ℝ) := rfl
@[simp] theorem zq_apply (A : ZM) (i j : Fin 2) : zq A i j = (A i j : ℚ) := rfl

theorem toR_mul (A B : M2) : toR (A * B) = toR A * toR B := map_mul _ A B
theorem zq_mul (A B : ZM) : zq (A * B) = zq A * zq B := map_mul _ A B
theorem zq_one : zq 1 = 1 := map_one _
theorem toR_det (g : M2) : (toR g).det = (g.det : ℝ) := (RingHom.map_det _ g).symm
theorem zq_det (A : ZM) : (zq A).det = (A.det : ℚ) := (RingHom.map_det _ A).symm

theorem den_ne {g : MR} (hd : g.det ≠ 0) {z : ℂ} (hz : 0 < z.im) :
    (g 1 0 : ℂ) * z + g 1 1 ≠ 0 := by
  intro h0
  have him := congrArg Complex.im h0
  have hre := congrArg Complex.re h0
  simp at him hre
  have hc : g 1 0 = 0 := by
    rcases him with h | h
    · exact h
    · linarith
  rw [hc] at hre; simp at hre
  apply hd; rw [Matrix.det_fin_two, hc, hre]; ring

theorem im_mobR (g : MR) (z : ℂ) :
    (mobR g z).im = g.det * z.im / Complex.normSq ((g 1 0 : ℂ) * z + g 1 1) := by
  rw [mobR, Complex.div_im, ← sub_div]
  congr 1
  simp [Matrix.det_fin_two]
  ring

theorem im_pos {g : MR} (hd : 0 < g.det) {z : ℂ} (hz : 0 < z.im) : 0 < (mobR g z).im := by
  rw [im_mobR]
  exact div_pos (mul_pos hd hz) (Complex.normSq_pos.mpr (den_ne hd.ne' hz))

theorem mobR_mul {A B : MR} (hA : A.det ≠ 0) (hB : 0 < B.det) {z : ℂ} (hz : 0 < z.im) :
    mobR (A * B) z = mobR A (mobR B z) := by
  have h1 := den_ne hB.ne' hz
  have h2 := den_ne hA (im_pos hB hz)
  simp only [mobR] at h2 ⊢
  set N := (B 0 0 : ℂ) * z + B 0 1
  set D := (B 1 0 : ℂ) * z + B 1 1
  have e1 : (A 0 0 : ℂ) * (N / D) + A 0 1 = (A 0 0 * N + A 0 1 * D) / D := by field_simp
  have e2 : (A 1 0 : ℂ) * (N / D) + A 1 1 = (A 1 0 * N + A 1 1 * D) / D := by field_simp
  have h3 : (A 1 0 : ℂ) * N + A 1 1 * D ≠ 0 := by
    intro h; apply h2; rw [e2, h, zero_div]
  rw [e1, e2, div_div_div_cancel_right₀ h1]
  have e3 : ((A * B) 1 0 : ℂ) * z + (A * B) 1 1 = A 1 0 * N + A 1 1 * D := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two, N, D]; push_cast; ring
  have e4 : ((A * B) 0 0 : ℂ) * z + (A * B) 0 1 = A 0 0 * N + A 0 1 * D := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two, N, D]; push_cast; ring
  rw [e3, e4]

theorem mobR_one (z : ℂ) : mobR 1 z = z := by simp [mobR]

theorem mobR_smul {g : MR} {c : ℝ} (hc : c ≠ 0) (z : ℂ) : mobR (c • g) z = mobR g z := by
  simp only [mobR, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul]
  rw [show (c : ℂ) * g 0 0 * z + c * g 0 1 = c * (g 0 0 * z + g 0 1) by ring,
    show (c : ℂ) * g 1 0 * z + c * g 1 1 = c * (g 1 0 * z + g 1 1) by ring,
    mul_div_mul_left _ _ (by exact_mod_cast hc)]

theorem mob_mul {A B : M2} (hA : A.det ≠ 0) (hB : 0 < B.det) {z : ℂ} (hz : 0 < z.im) :
    mob (A * B) z = mob A (mob B z) := by
  unfold mob; rw [toR_mul]
  exact mobR_mul (by rw [toR_det]; exact_mod_cast hA) (by rw [toR_det]; exact_mod_cast hB) hz

theorem mob_im_pos {g : M2} (hd : 0 < g.det) {z : ℂ} (hz : 0 < z.im) : 0 < (mob g z).im :=
  im_pos (by rw [toR_det]; exact_mod_cast hd) hz

theorem mob_smul {g : M2} {c : ℚ} (hc : c ≠ 0) (z : ℂ) : mob (c • g) z = mob g z := by
  unfold mob
  rw [show toR (c • g) = (c : ℝ) • toR g by ext i j; simp]
  exact mobR_smul (by exact_mod_cast hc) z

theorem mob_one (z : ℂ) : mob 1 z = z := by
  unfold mob; rw [show toR 1 = 1 from map_one _]; exact mobR_one z

theorem mob_inv_mob {g : M2} (hd : 0 < g.det) {z : ℂ} (hz : 0 < z.im) : mob g⁻¹ (mob g z) = z := by
  have hu : IsUnit g.det := isUnit_iff_ne_zero.mpr hd.ne'
  rw [← mob_mul (by rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_ne_zero hd.ne') hd hz,
    Matrix.nonsing_inv_mul _ hu, mob_one]

theorem mob_mob_inv {g : M2} (hd : 0 < g.det) {z : ℂ} (hz : 0 < z.im) : mob g (mob g⁻¹ z) = z := by
  have hu : IsUnit g.det := isUnit_iff_ne_zero.mpr hd.ne'
  have hd' : 0 < g⁻¹.det := by rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_pos.mpr hd
  rw [← mob_mul hd.ne' hd' hz, Matrix.mul_nonsing_inv _ hu, mob_one]

/-! ## `e^{2Real.piiz}` and the cusp at `∞` -/

/-- `e(z) = e^{2Real.piiz}`. -/
def ee (z : ℂ) : ℂ := cexp (2 * Real.pi * I * z)

/-- `x + iy`. -/
def vl (x y : ℝ) : ℂ := (x : ℂ) + (y : ℂ) * I

@[simp] theorem vl_im (x y : ℝ) : (vl x y).im = y := by simp [vl]

theorem ee_add (u v : ℂ) : ee (u + v) = ee u * ee v := by
  simp only [ee, mul_add, Complex.exp_add]

theorem ee_ne (u : ℂ) : ee u ≠ 0 := Complex.exp_ne_zero _

theorem ee_neg_mul (u : ℂ) : ee u * ee (-u) = 1 := by
  rw [← ee_add, add_neg_cancel]; simp [ee]

theorem norm_ee (u : ℂ) : ‖ee u‖ = Real.exp (-(2 * Real.pi) * u.im) := by
  simp only [ee, Complex.norm_exp]; congr 1; simp

/-- `e(a(x+iy) + c) → 0` as `y → ∞`, for `a > 0`. -/
theorem ee_decay {a : ℝ} (ha : 0 < a) (c : ℂ) (x : ℝ) :
    Tendsto (fun y : ℝ => ee (a * vl x y + c)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have e : ∀ y : ℝ, ‖ee (a * vl x y + c)‖ = Real.exp (-(2 * Real.pi) * (a * y + c.im)) := by
    intro y; rw [norm_ee]; congr 2; simp [vl]
  simp_rw [e]
  apply Real.tendsto_exp_atBot.comp
  apply Tendsto.const_mul_atTop_of_neg (by linarith [Real.pi_pos])
  exact tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop ha)

/-- **The `q`-expansion at `∞`**: `f = q⁻¹ + O(1)`, i.e. `f(x+iy)·e(x+iy) → 1`. -/
def Qexp (f : ℂ → ℂ) : Prop :=
  ∀ x : ℝ, Tendsto (fun y : ℝ => f (vl x y) * ee (vl x y)) atTop (𝓝 1)

/-- `f ∘ g = ζ f` on the upper half plane. -/
def EigR (f : ℂ → ℂ) (g : MR) (ζ : ℂ) : Prop := ∀ z : ℂ, 0 < z.im → f (mobR g z) = ζ * f z

/-- `f ∘ g = ζ f` on the upper half plane, `g` rational. -/
def Eig (f : ℂ → ℂ) (g : M2) (ζ : ℂ) : Prop := ∀ z : ℂ, 0 < z.im → f (mob g z) = ζ * f z

/-- **Upper-triangular eigen-elements are translations.** If `β = (u v; 0 w)`, `uw > 0`, and
`f ∘ β = ζ f`, then `u = w` and `ζ · e(v/w) = 1`. -/
theorem up_scal {f : ℂ → ℂ} (F1 : Qexp f) {β : MR} (h10 : β 1 0 = 0) (hdet : 0 < β.det)
    {ζ : ℂ} (hβ : EigR f β ζ) : β 0 0 = β 1 1 ∧ ζ * ee (β 0 1 / β 1 1) = 1 := by
  set u := β 0 0
  set v := β 0 1
  set w := β 1 1
  have hdet' : 0 < u * w := by
    have := hdet; rw [Matrix.det_fin_two, h10] at this; simpa using this
  have hw : w ≠ 0 := by rintro hw; rw [hw] at hdet'; simp at hdet'
  have hwC : (w : ℂ) ≠ 0 := by exact_mod_cast hw
  set r := u / w with hr
  have hrpos : 0 < r := by
    rw [hr, show u / w = u * w / (w * w) by field_simp]
    exact div_pos hdet' (mul_self_pos.mpr hw)
  -- `β z = r z + v/w`
  have hβz : ∀ z : ℂ, mobR β z = (r : ℂ) * z + (v / w : ℝ) := by
    intro z; simp only [mobR, h10, Complex.ofReal_zero, zero_mul, zero_add]
    rw [hr]; push_cast
    change ((u : ℂ) * z + v) / w = (u : ℂ) / w * z + v / w
    field_simp
  have hvl : ∀ y : ℝ, mobR β (vl 0 y) = vl (v / w) (r * y) := by
    intro y; rw [hβz]; simp [vl]; ring
  -- the two limits
  have hA : Tendsto (fun y : ℝ => f (mobR β (vl 0 y)) * ee (mobR β (vl 0 y))) atTop (𝓝 1) := by
    simp_rw [hvl]
    exact (F1 (v / w)).comp (tendsto_id.const_mul_atTop hrpos)
  have hB := F1 0
  have hdiff : ∀ y : ℝ, mobR β (vl 0 y) - vl 0 y = ((r - 1 : ℝ) : ℂ) * vl 0 y + (v / w : ℝ) := by
    intro y; rw [hβz]; push_cast; ring
  have hfac : ∀ y : ℝ, 0 < y → f (mobR β (vl 0 y)) * ee (mobR β (vl 0 y)) =
      ζ * (f (vl 0 y) * ee (vl 0 y)) * ee (((r - 1 : ℝ) : ℂ) * vl 0 y + (v / w : ℝ)) := by
    intro y hy
    rw [hβ _ (by simpa using hy), ← hdiff,
      show mobR β (vl 0 y) = vl 0 y + (mobR β (vl 0 y) - vl 0 y) by ring, ee_add]
    simp only [add_sub_cancel_left]
    ring
  have hA' : Tendsto (fun y : ℝ => ζ * (f (vl 0 y) * ee (vl 0 y)) *
      ee (((r - 1 : ℝ) : ℂ) * vl 0 y + (v / w : ℝ))) atTop (𝓝 1) :=
    hA.congr' (by filter_upwards [eventually_gt_atTop 0] with y hy; exact hfac y hy)
  rcases lt_trichotomy r 1 with hlt | heq | hgt
  · -- `r < 1`
    exfalso
    have hζ : ζ ≠ 0 := by
      rintro rfl
      simp only [zero_mul] at hA'
      exact one_ne_zero (tendsto_nhds_unique hA' tendsto_const_nhds)
    have hD := ee_decay (show 0 < 1 - r by linarith) (-((v / w : ℝ) : ℂ)) 0
    have hB' : Tendsto (fun y : ℝ => f (vl 0 y) * ee (vl 0 y)) atTop (𝓝 0) := by
      have := (hA'.const_mul ζ⁻¹).mul hD
      simp only [mul_zero] at this
      refine this.congr (fun y => ?_)
      have h1 := ee_neg_mul (((r - 1 : ℝ) : ℂ) * vl 0 y + (v / w : ℝ))
      rw [show ((1 - r : ℝ) : ℂ) * vl 0 y + -((v / w : ℝ) : ℂ) =
        -(((r - 1 : ℝ) : ℂ) * vl 0 y + (v / w : ℝ)) by push_cast; ring]
      field_simp
      linear_combination (f (vl 0 y) * ee (vl 0 y)) * h1
    exact one_ne_zero (tendsto_nhds_unique hB hB')
  · -- `r = 1`
    have hu : u = w := by rw [hr] at heq; exact (div_eq_one_iff_eq hw).mp heq
    refine ⟨hu, ?_⟩
    have hlim : Tendsto (fun y : ℝ => ζ * (f (vl 0 y) * ee (vl 0 y)) *
        ee (((r - 1 : ℝ) : ℂ) * vl 0 y + (v / w : ℝ))) atTop
        (𝓝 (ζ * 1 * ee ((v / w : ℝ) : ℂ))) := by
      simp only [heq, sub_self, Complex.ofReal_zero, zero_mul, zero_add]
      exact (hB.const_mul ζ).mul_const _
    have := tendsto_nhds_unique hA' hlim
    rw [mul_one] at this; push_cast at this; exact this.symm
  · -- `r > 1`
    exfalso
    have hD := ee_decay (show 0 < r - 1 by linarith) ((v / w : ℝ) : ℂ) 0
    have h0 : Tendsto (fun y : ℝ => ζ * (f (vl 0 y) * ee (vl 0 y)) *
        ee (((r - 1 : ℝ) : ℂ) * vl 0 y + (v / w : ℝ))) atTop (𝓝 0) := by
      have := (hB.const_mul ζ).mul hD
      simpa using this
    exact one_ne_zero (tendsto_nhds_unique hA' h0)

/-- Under `Qexp`, `f` is unbounded near `∞`. -/
theorem unbounded {f : ℂ → ℂ} (F1 : Qexp f) (C Y : ℝ) :
    ∃ z : ℂ, 0 < z.im ∧ Y ≤ z.im ∧ C < ‖f z‖ := by
  by_contra hcon
  push_neg at hcon
  have hB := (F1 0).norm
  simp only [norm_one] at hB
  have hD := ee_decay (a := 1) one_pos 0 0
  have h0 : Tendsto (fun y : ℝ => ‖f (vl 0 y) * ee (vl 0 y)‖) atTop (𝓝 0) := by
    have hD' : Tendsto (fun y : ℝ => C * ‖ee (vl 0 y)‖) atTop (𝓝 0) := by
      have := (hD.norm).const_mul C
      simpa using this
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hD'
    filter_upwards [eventually_ge_atTop (max Y 1)] with y hy
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right
      (hcon _ (by simp; linarith [le_max_right Y 1]) (by simp; linarith [le_max_left Y 1]))
      (norm_nonneg _)
  exact one_ne_zero (tendsto_nhds_unique hB h0)

/-- `e(x) = 1` for real `x` forces `x ∈ ℤ`. -/
theorem ee_eq_one {x : ℝ} (h : ee (x : ℂ) = 1) : ∃ k : ℤ, x = k := by
  rw [ee, Complex.exp_eq_one_iff] at h
  obtain ⟨k, hk⟩ := h
  refine ⟨k, ?_⟩
  have hReal.pi : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have : (x : ℂ) = k := by
    apply mul_left_cancel₀ hReal.pi; rw [hk]; ring
  exact_mod_cast this

end MonsterCN.Moon
