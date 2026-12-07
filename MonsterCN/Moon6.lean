import MonsterCN.Moon5

/-!
# Moonshine group, part 6: coefficient vanishing and the cusp lemma

* `QExp2 f a₁ a₂` — `T_g = q⁻¹ + a₁ q + a₂ q² + O(q³)` (normalised: no constant term). With
  `a_m = tr(g | V♮_{m+1})` this is the grading of `V♮` (cited data).
* **`van_of`** — `a₁ ≠ 0 ⇒ h ∣ 2` and `a₂ ≠ 0 ⇒ h ∣ 3`: from `T^{t/h} ∈ G_g` (`T_th`), comparing the
  coefficients of `q` and `q²` in `T_g(τ + t/h) = e(−t/h) T_g(τ)`.
* `PoleAt f A` — `T_g ∘ A` is unbounded at `∞` (`T_g` has a pole at the cusp `A·∞`).
* **`cusp_lemma`** — `PoleAt f A ↔ A·∞ ∈ G_g·∞` (for `A ∈ SL₂(ℤ)`): the poles of the Hauptmodul are
  exactly the `G_g`-orbit of `∞`.
* `tyOf n h t = t·(n/h) mod n` — the anomaly type `t₀` of EMS (`t/h = t₀/n`); **`tyOf_order`**:
  it has order `h` in `ℤ/n`.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

noncomputable section

namespace MonsterCN.Moon

open Complex Filter Topology MonsterCN.TreeSpec MonsterCN.Assembly

variable {n h : ℕ} {t : ℤ} {f : ℂ → ℂ} {Ztw : ℤ → ℤ → ℂ → ℂ}

/-- `e(j t/h) = 1` forces `h ∣ j`. -/
theorem dvd_of_ee (I : Inputs n h t f Ztw) (j : ℤ) (hj : ee ((j : ℂ) * (t / h)) = 1) :
    (h : ℤ) ∣ j := by
  have hx : ee ((((j * t : ℤ) : ℝ) / (h : ℝ) : ℝ) : ℂ) = 1 := by
    rw [← hj]; congr 1; push_cast; ring
  obtain ⟨k, hk⟩ := ee_eq_one hx
  have hh0 : (h : ℝ) ≠ 0 := by exact_mod_cast I.h_pos.ne'
  have hdiv : (h : ℤ) ∣ j * t := ⟨k, by
    have : (((j * t : ℤ)) : ℝ) = (h : ℝ) * k := by rw [div_eq_iff hh0] at hk; rw [hk]; ring
    exact_mod_cast this⟩
  exact I.t_cop.symm.dvd_of_dvd_mul_right hdiv

/-- A complex number bounded by `K e^{−2πy}` for all `y ≥ 1` is zero. -/
theorem zero_of_small {X : ℂ} {K : ℝ}
    (hX : ∀ y : ℝ, 1 ≤ y → ‖X‖ ≤ K * Real.exp (-(2 * Real.pi) * y)) : X = 0 := by
  have ht : Tendsto (fun y : ℝ => K * Real.exp (-(2 * Real.pi) * y)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun y : ℝ => -(2 * Real.pi) * y) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (by linarith [Real.pi_pos])
    have := (Real.tendsto_exp_atBot.comp h1).const_mul K
    simpa using this
  have := ge_of_tendsto ht (eventually_atTop.mpr ⟨1, fun y hy => hX y hy⟩)
  exact norm_le_zero_iff.mp this

/-- `T_g = q⁻¹ + a₁ q + a₂ q² + O(q³)` at `∞`. -/
def QExp2 (f : ℂ → ℂ) (a1 a2 : ℂ) : Prop :=
  ∃ C : ℝ, ∀ z : ℂ, 1 ≤ z.im → ‖f z - (ee (-z) + a1 * ee z + a2 * ee (2 * z))‖ ≤ C * ‖ee z‖ ^ 3

theorem norm_ee_im (z : ℂ) : ‖ee z‖ = Real.exp (-(2 * Real.pi) * z.im) := norm_ee z

/-- **Coefficient vanishing** (paper II, step 6): `a₁ = 0` unless `h ∣ 2`, `a₂ = 0` unless `h ∣ 3`. -/
theorem van_of (I : Inputs n h t f Ztw) {a1 a2 : ℂ} (hq : QExp2 f a1 a2) :
    (a1 ≠ 0 → (h : ℤ) ∣ 2) ∧ (a2 ≠ 0 → (h : ℤ) ∣ 3) := by
  obtain ⟨-, ζ, -, hE⟩ := T_th I
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = (t : ℝ) / h := ⟨_, rfl⟩
  have hS : ((s : ℝ) : ℂ) = (t : ℂ) / h := by rw [hsdef]; push_cast; ring
  set S : ℂ := ((s : ℝ) : ℂ) with hSdef
  have hTq : ∀ z : ℂ, 0 < z.im → f (z + S) = ζ * f z := by
    intro z hz
    have := hE z hz
    rw [mob_Tq] at this
    have e : ((((t : ℚ) / h : ℚ)) : ℂ) = ((s : ℝ) : ℂ) := by rw [hsdef]; push_cast; ring
    rw [e] at this; exact this
  -- `ζ = e(−S)`
  have hζ1 : ζ * ee S = 1 := by
    obtain ⟨-, h2⟩ := up_scal I.qexp (β := toR (Tq ((t : ℚ) / h))) (by simp [Tq, toR])
      (by rw [toR_det, Tq_det]; norm_num) hE
    have e0 : (toR (Tq ((t : ℚ) / h))) 0 1 = s := by rw [toR_apply, hsdef]; simp [Tq]
    have e1 : (toR (Tq ((t : ℚ) / h))) 1 1 = 1 := by rw [toR_apply]; simp [Tq]
    simp only [e0, e1, Complex.ofReal_one, div_one] at h2
    exact h2
  have hζ : ζ = ee (-S) := by
    have := ee_neg_mul S
    calc ζ = ζ * (ee S * ee (-S)) := by rw [this, mul_one]
      _ = ee (-S) := by rw [← mul_assoc, hζ1, one_mul]
  have hnζ : ‖ζ‖ = 1 := by rw [hζ, norm_ee_im]; simp [hSdef]
  obtain ⟨C, hC⟩ := hq
  set C' := |C|
  have hC' : ∀ z : ℂ, 1 ≤ z.im →
      ‖f z - (ee (-z) + a1 * ee z + a2 * ee (2 * z))‖ ≤ C' * ‖ee z‖ ^ 3 := fun z hz =>
    (hC z hz).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
  -- the identity at `z = i y`
  have key : ∀ y : ℝ, 1 ≤ y →
      ‖a1 * (ee S - ζ) * ee (vl 0 y) + a2 * (ee (2 * S) - ζ) * ee (2 * vl 0 y)‖ ≤
        2 * C' * ‖ee (vl 0 y)‖ ^ 3 := by
    intro y hy
    set z := vl 0 y
    have hzi : z.im = y := by simp [z]
    have hz : 0 < z.im := by rw [hzi]; linarith
    have hw : (z + S).im = y := by simp [z, hSdef]
    have e1 := hTq z hz
    have hR1 := hC' z (by rw [hzi]; exact hy)
    have hR2 := hC' (z + S) (by rw [hw]; exact hy)
    have hq2 : ‖ee (z + S)‖ = ‖ee z‖ := by rw [norm_ee_im, norm_ee_im, hw, hzi]
    rw [hq2] at hR2
    set R1 := f z - (ee (-z) + a1 * ee z + a2 * ee (2 * z))
    set R2 := f (z + S) - (ee (-(z + S)) + a1 * ee (z + S) + a2 * ee (2 * (z + S)))
    have eq : a1 * (ee S - ζ) * ee z + a2 * (ee (2 * S) - ζ) * ee (2 * z) = ζ * R1 - R2 := by
      have a : ee (-(z + S)) = ee (-z) * ee (-S) := by rw [← ee_add]; ring_nf
      have b : ee (z + S) = ee z * ee S := ee_add z S
      have c : ee (2 * (z + S)) = ee (2 * z) * ee (2 * S) := by rw [← ee_add]; ring_nf
      simp only [R1, R2, a, b, c, e1, hζ]
      ring
    rw [eq]
    calc ‖ζ * R1 - R2‖ ≤ ‖ζ * R1‖ + ‖R2‖ := norm_sub_le _ _
      _ = ‖R1‖ + ‖R2‖ := by rw [norm_mul, hnζ, one_mul]
      _ ≤ C' * ‖ee z‖ ^ 3 + C' * ‖ee z‖ ^ 3 := add_le_add hR1 hR2
      _ = 2 * C' * ‖ee z‖ ^ 3 := by ring
  have hqpos : ∀ y : ℝ, 0 < ‖ee (vl 0 y)‖ := fun y => norm_pos_iff.mpr (ee_ne _)
  have hqe : ∀ y : ℝ, ‖ee (vl 0 y)‖ = Real.exp (-(2 * Real.pi) * y) := by
    intro y; rw [norm_ee_im]; simp
  have hqle : ∀ y : ℝ, 1 ≤ y → ‖ee (vl 0 y)‖ ≤ 1 := by
    intro y hy; rw [hqe y]
    have := mul_pos (by linarith [Real.pi_pos] : (0 : ℝ) < 2 * Real.pi) (by linarith : (0 : ℝ) < y)
    exact Real.exp_le_one_iff.mpr (by linarith)
  have hq2 : ∀ y : ℝ, ee (2 * vl 0 y) = ee (vl 0 y) * ee (vl 0 y) := by
    intro y; rw [← ee_add]; ring_nf
  -- coefficient of `q`
  obtain ⟨X, hXdef⟩ : ∃ X : ℂ, X = a1 * (ee S - ζ) := ⟨_, rfl⟩
  obtain ⟨Y, hYdef⟩ : ∃ Y : ℂ, Y = a2 * (ee (2 * S) - ζ) := ⟨_, rfl⟩
  simp only [← hXdef, ← hYdef] at key
  have hC0 : 0 ≤ C' := abs_nonneg C
  have X1 : X = 0 := by
    apply zero_of_small (K := 2 * C' + ‖Y‖)
    intro y hy
    have hk := key y hy
    rw [hq2 y] at hk
    rw [← hqe y]
    set q := ee (vl 0 y)
    set Q := ‖q‖
    have hQ := hqpos y
    have hQ1 := hqle y hy
    have hu : ‖X‖ * Q ≤ 2 * C' * Q ^ 3 + ‖Y‖ * (Q * Q) := by
      have := norm_sub_le (X * q + Y * (q * q)) (Y * (q * q))
      rw [add_sub_cancel_right, norm_mul X q, norm_mul Y (q * q), norm_mul q q] at this
      linarith
    have hQ3 : Q ^ 3 ≤ Q * Q := by
      have : Q ^ 3 = Q * Q * Q := by ring
      rw [this]; exact mul_le_of_le_one_right (mul_pos hQ hQ).le hQ1
    have h6 := mul_le_mul_of_nonneg_left hQ3 (by linarith : (0 : ℝ) ≤ 2 * C')
    have h4 : ‖X‖ * Q ≤ ((2 * C' + ‖Y‖) * Q) * Q := by
      calc ‖X‖ * Q ≤ 2 * C' * Q ^ 3 + ‖Y‖ * (Q * Q) := hu
        _ ≤ 2 * C' * (Q * Q) + ‖Y‖ * (Q * Q) := by linarith
        _ = ((2 * C' + ‖Y‖) * Q) * Q := by ring
    exact le_of_mul_le_mul_right h4 hQ
  -- coefficient of `q²`
  have X2 : Y = 0 := by
    apply zero_of_small (K := 2 * C')
    intro y hy
    have hk := key y hy
    rw [X1, zero_mul, zero_add, hq2 y, norm_mul Y, norm_mul (ee (vl 0 y))] at hk
    rw [← hqe y]
    set Q := ‖ee (vl 0 y)‖
    have hQ := hqpos y
    have h5 : ‖Y‖ * (Q * Q) ≤ (2 * C' * Q) * (Q * Q) := by
      calc ‖Y‖ * (Q * Q) ≤ 2 * C' * Q ^ 3 := hk
        _ = (2 * C' * Q) * (Q * Q) := by ring
    exact le_of_mul_le_mul_right h5 (mul_pos hQ hQ)
  rw [hXdef] at X1
  rw [hYdef] at X2
  refine ⟨fun ha1 => ?_, fun ha2 => ?_⟩
  · have h1 : ee S - ζ = 0 := by
      rcases mul_eq_zero.mp X1 with h | h
      · exact absurd h ha1
      · exact h
    have h2 : ee ((2 : ℤ) * ((t : ℂ) / h)) = 1 := by
      rw [← hS, show ((2 : ℤ) : ℂ) * S = S + S by push_cast; ring, ee_add]
      nth_rewrite 2 [show ee S = ζ by linear_combination h1]
      rw [hζ, ee_neg_mul]
    exact dvd_of_ee I 2 h2
  · have h1 : ee (2 * S) - ζ = 0 := by
      rcases mul_eq_zero.mp X2 with h | h
      · exact absurd h ha2
      · exact h
    have h2 : ee ((3 : ℤ) * ((t : ℂ) / h)) = 1 := by
      rw [← hS, show ((3 : ℤ) : ℂ) * S = 2 * S + S by push_cast; ring, ee_add,
        show ee (2 * S) = ζ by linear_combination h1, hζ, mul_comm, ee_neg_mul]
    exact dvd_of_ee I 3 h2

/-! ## The cusp lemma -/

/-- `T_g` has a pole at the cusp `A·∞`: `T_g ∘ A` is unbounded at `∞`. -/
def PoleAt (f : ℂ → ℂ) (A : ZM) : Prop :=
  ¬ ∃ C Y : ℝ, ∀ z : ℂ, 0 < z.im → Y ≤ z.im → ‖f (mob (zq A) z)‖ ≤ C

theorem norm_root {ζ : ℂ} (hh : 0 < h) (hζ : ζ ^ h = 1) : ‖ζ‖ = 1 := by
  have := congrArg norm hζ
  rw [norm_pow, norm_one] at this
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hh.ne').mp this

/-- **Cusp lemma.** For `A ∈ SL₂(ℤ)`, `T_g` has a pole at `A·∞` iff `A·∞ ∈ G_g·∞`. -/
theorem cusp_lemma (I : Inputs n h t f Ztw) (A : ZM) (hA : A.det = 1) :
    PoleAt f A ↔ ∃ g ∈ Gg f h, (g * zq A) 1 0 = 0 := by
  constructor
  · intro hp
    obtain ⟨δ, hδd, hδE, h10⟩ := I.hm A hA hp
    exact ⟨δ, ⟨hδd, 1, one_pow _, hδE⟩, h10⟩
  · rintro ⟨g, hg, h10⟩ ⟨C, Y, hCY⟩
    have hAd : 0 < (zq A).det := by rw [zq_det, hA]; norm_num
    obtain ⟨U, hU⟩ : ∃ U : M2, U = g * zq A := ⟨_, rfl⟩
    rw [← hU] at h10
    have hgd := hg.1
    have hUd : 0 < U.det := by rw [hU, Matrix.det_mul]; exact mul_pos hgd hAd
    obtain ⟨-, ζ, hζ, hE⟩ := Gg_inv I.h_pos hg
    have hgA : g⁻¹ * U = zq A := by
      rw [hU, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hgd.ne'),
        Matrix.one_mul]
    have hfA : ∀ z : ℂ, 0 < z.im → f (mob (zq A) z) = ζ * f (mob U z) := by
      intro z hz
      rw [← hgA, mob_mul (det_inv_pos hgd).ne' hUd hz, hE _ (mob_im_pos hUd hz)]
    have hdet : U.det = U 0 0 * U 1 1 := by rw [Matrix.det_fin_two, h10]; ring
    have hd : U 1 1 ≠ 0 := by intro h0; rw [hdet, h0, mul_zero] at hUd; exact lt_irrefl _ hUd
    have hrq : 0 < U 0 0 / U 1 1 := by
      have h1 : 0 < U 0 0 * U 1 1 := by rw [← hdet]; exact hUd
      have : U 0 0 / U 1 1 = (U 0 0 * U 1 1) / (U 1 1 * U 1 1) := by field_simp
      rw [this]; exact div_pos h1 (mul_self_pos.mpr hd)
    obtain ⟨r, hrdef⟩ : ∃ r : ℝ, r = ((U 0 0 / U 1 1 : ℚ) : ℝ) := ⟨_, rfl⟩
    have hr : 0 < r := by rw [hrdef]; exact_mod_cast hrq
    have hU1 : 0 < (U⁻¹).det := det_inv_pos hUd
    obtain ⟨w, hw, hYw, hfw⟩ := unbounded I.qexp C (max Y 1 * r)
    obtain ⟨z, hzdef⟩ : ∃ z : ℂ, z = mob U⁻¹ w := ⟨_, rfl⟩
    have hzpos : 0 < z.im := by rw [hzdef]; exact mob_im_pos hU1 hw
    have hUz : mob U z = w := by rw [hzdef]; exact mob_mob_inv hUd hw
    have him : (mob U z).im = r * z.im := by
      have e := im_mobR (toR U) z
      rw [mob, e, toR_det, toR_apply, toR_apply, h10, hdet, hrdef]
      have hd' : (U 1 1 : ℝ) ≠ 0 := by exact_mod_cast hd
      simp only [Rat.cast_zero, Complex.ofReal_zero, zero_mul, zero_add, Complex.normSq_ofReal]
      push_cast
      field_simp
    have hYz : Y ≤ z.im := by
      rw [hUz] at him
      have h1 : max Y 1 * r ≤ r * z.im := by rw [← him]; exact hYw
      have h2 : max Y 1 ≤ z.im := by
        rw [mul_comm] at h1
        exact le_of_mul_le_mul_left h1 hr
      exact (le_max_left _ _).trans h2
    have := hCY z hzpos hYz
    rw [hfA z hzpos, norm_mul, norm_root I.h_pos hζ, one_mul, hUz] at this
    linarith

/-! ## The anomaly type -/

/-- The anomaly type `t₀ ∈ [0, n)` with `t₀/n = t/h`. -/
def tyOf (n h : ℕ) (t : ℤ) : ℕ := ((t * ((n / h : ℕ) : ℤ)) % (n : ℤ)).toNat

theorem tyOf_lt (hn : 0 < n) : tyOf n h t < n := by
  unfold tyOf
  have h1 := Int.emod_lt_of_pos (t * ((n / h : ℕ) : ℤ)) (by exact_mod_cast hn : (0 : ℤ) < n)
  have h2 := Int.emod_nonneg (t * ((n / h : ℕ) : ℤ)) (by exact_mod_cast hn.ne' : (n : ℤ) ≠ 0)
  omega

/-- **The anomaly type has order `h`**: `n / gcd(n, t₀) = h`. -/
theorem tyOf_order (I : Inputs n h t f Ztw) : n / Nat.gcd n (tyOf n h t) = h := by
  obtain ⟨m, hm⟩ := I.h_dvd
  have hh := I.h_pos
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [h0, mul_zero] at hm; exact absurd hm I.n_pos.ne'
    · exact h0
  have hnm : n / h = m := by rw [hm, Nat.mul_div_cancel_left _ hh]
  unfold tyOf
  rw [hnm]
  have h2 := Int.emod_nonneg (t * (m : ℤ)) (by exact_mod_cast I.n_pos.ne' : (n : ℤ) ≠ 0)
  -- gcd(n, (t m) mod n) = gcd(n, t m) = m · gcd(h, t) = m
  have hg : Nat.gcd n ((t * (m : ℤ)) % (n : ℤ)).toNat = m := by
    have e1 : (((t * (m : ℤ)) % (n : ℤ)).toNat : ℤ) = (t * (m : ℤ)) % (n : ℤ) := Int.toNat_of_nonneg h2
    have e2 : Int.gcd (n : ℤ) ((t * (m : ℤ)) % (n : ℤ)) = Int.gcd (n : ℤ) (t * m) := by
      rw [Int.gcd_comm, Int.gcd_emod, Int.gcd_comm]
    have e3 : Int.gcd (n : ℤ) (t * m) = m := by
      rw [hm]; push_cast
      rw [show ((h : ℤ) * m) = m * h by ring, show t * (m : ℤ) = m * t by ring, Int.gcd_mul_left]
      have : Int.gcd (h : ℤ) t = 1 := Int.isCoprime_iff_gcd_eq_one.mp I.t_cop.symm
      simp [this]
    have : Nat.gcd n ((t * (m : ℤ)) % (n : ℤ)).toNat = Int.gcd (n : ℤ) ((t * (m : ℤ)) % (n : ℤ)) := by
      rw [← e1]; rfl
    rw [this, e2, e3]
  rw [hg, hm, Nat.mul_div_cancel _ hm0]

end MonsterCN.Moon
