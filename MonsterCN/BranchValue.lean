import Mathlib.NumberTheory.ModularForms.DedekindEta
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Branch values of the competitors `⟨Γ₀(12), T^{1/2}W₃⟩` and `⟨Γ₀(28), T^{1/2}W₇⟩` (paper step 15)

Let `X = ⟨Γ₀(m), T^{1/2}W_e⟩` (`(m, e) = (12, 3)` or `(28, 7)`) and `K = ⟨X, T^{1/2}⟩`, so that
`K = D₂⁻¹(Γ₀(m/2)+e)D₂` and `F_K(τ) = t(2τ) + c` is its normalised Hauptmodul, with the eta quotients
(Ligozat; Conway–Norton)
* `t(τ) = (η(τ)η(3τ)/(η(2τ)η(6τ)))⁶`, `c = 6` (the Hauptmodul of `Γ₀(6)+3`),
* `t(τ) = (η(τ)η(7τ)/(η(2τ)η(14τ)))³`, `c = 3` (the Hauptmodul of `Γ₀(14)+7`).

If `X` were the group of `T_g`, then `T_g ∘ k = −T_g` for every `k ∈ K ∖ X` (the sign is read off at
`∞` from `k = T^{1/2}`), so `T_g` vanishes at the fixed point `P` of an elliptic `k ∈ K ∖ X` and
`T_g² = F_K + 2a₁` gives `F_K(P) = −2a₁` (cited bridge, `Vnat.Model.branch`). The elliptic elements
`k = (3, 1; −12, −3) ∈ W₃Γ₀(12)` and `k = (−7, −2; 28, 7) ∈ W₇Γ₀(28)` fix
`P = −1/4 + i/(4√3)` resp. `P = −1/4 + i/(4√7)` (`fix12`, `fix28`); at `w = 2P = −1/2 + iy` the
nome `e^{2πiw} = −e^{−2πy}` is a negative real number.

This file proves, with Mathlib's Dedekind eta function `ModularForm.eta`, that the values are real
and **`F₁₂ := F_K(P) ∈ (−12, −4)`** and **`F₂₈ ∈ (−6, −4)`**
(`F12_bounds`, `F28_bounds`). The proof: the eta quotient at `w` is `−Y^r/R`, `r = 24/(1 + d)`, with
`R = e^{−2πy}` and `Y = ∏_{m ≥ 1} 1/((1 + q^m)(1 + q^{dm}))`, `q = −R`; the first factors are bounded
explicitly on an interval for `R` (from `π`, `√d` and Taylor bounds for `exp`), the tail by
`∏(1 − x_j) ≥ 1 − Σ x_j`.
-/

namespace MonsterCN.BranchValue

open Complex Filter Topology Finset ModularForm Function
open scoped Real

/-! ## 1. Finite products -/

/-- `∏_{n<N} (1 − x^{e n}) ≥ 1 − r^s (1 − r^N)/(1 − r)` when `|x| ≤ r ≤ 1/2`, `e n ≥ n + s`. -/
theorem prod_ge {x r : ℝ} (hx : |x| ≤ r) (hr : r ≤ 1 / 2) {e : ℕ → ℕ} {s : ℕ} (hs : 1 ≤ s)
    (he : ∀ n, n + s ≤ e n) (N : ℕ) :
    1 - r ^ s * (1 - r ^ N) / (1 - r) ≤ ∏ n ∈ range N, (1 - x ^ e n) := by
  have hr0 : 0 ≤ r := (abs_nonneg x).trans hx
  have h1r : 0 < 1 - r := by linarith
  have h1r' : 1 - r ≠ 0 := h1r.ne'
  induction N with
  | zero => simp
  | succ N ih =>
    rw [prod_range_succ]
    have hB : |x ^ e N| ≤ r ^ (N + s) := by
      rw [abs_pow]
      exact (pow_le_pow_left₀ (abs_nonneg x) hx _).trans
        (pow_le_pow_of_le_one hr0 (by linarith) (he N))
    have hrN : r ^ N ≤ 1 := pow_le_one₀ hr0 (by linarith)
    have hrN0 : 0 ≤ r ^ N := pow_nonneg hr0 _
    have hrs : r ^ s ≤ r := pow_le_of_le_one hr0 (by linarith) (by omega)
    have hrs0 : 0 ≤ r ^ s := pow_nonneg hr0 _
    have hB0 : 0 ≤ r ^ (N + s) := pow_nonneg hr0 _
    have hB1 : r ^ (N + s) ≤ 1 := pow_le_one₀ hr0 (by linarith)
    have key : 1 - r ^ s * (1 - r ^ (N + 1)) / (1 - r) =
        (1 - r ^ s * (1 - r ^ N) / (1 - r)) - r ^ (N + s) := by
      field_simp
      ring
    rw [key]
    set A := r ^ s * (1 - r ^ N) / (1 - r) with hA
    have hA0 : 0 ≤ A := div_nonneg (mul_nonneg hrs0 (by linarith)) h1r.le
    have hA1 : A ≤ 1 := by
      rw [hA, div_le_one h1r]
      nlinarith [mul_nonneg hrs0 hrN0]
    have hxl : 1 - r ^ (N + s) ≤ 1 - x ^ e N := by linarith [(abs_le.mp hB).2]
    calc 1 - A - r ^ (N + s) ≤ (1 - A) * (1 - r ^ (N + s)) := by nlinarith [mul_nonneg hA0 hB0]
      _ ≤ _ := mul_le_mul ih hxl (by linarith) (by linarith)

theorem prod_ge' {x r : ℝ} (hx : |x| ≤ r) (hr : r ≤ 1 / 2) {e : ℕ → ℕ} {s : ℕ} (hs : 1 ≤ s)
    (he : ∀ n, n + s ≤ e n) (N : ℕ) :
    1 - r ^ s / (1 - r) ≤ ∏ n ∈ range N, (1 - x ^ e n) := by
  have hr0 : 0 ≤ r := (abs_nonneg x).trans hx
  have h1r : 0 < 1 - r := by linarith
  refine le_trans ?_ (prod_ge hx hr hs he N)
  have : r ^ s * (1 - r ^ N) ≤ r ^ s := by
    nlinarith [pow_nonneg hr0 s, pow_nonneg hr0 N]
  have := div_le_div_of_nonneg_right this h1r.le
  linarith

/-- `h(m) = 1/((1 + q^m)(1 + q^{dm}))`. -/
noncomputable def hf (q : ℝ) (d m : ℕ) : ℝ := 1 / ((1 + q ^ m) * (1 + q ^ (d * m)))

theorem hf_bounds {q r : ℝ} (hq : |q| ≤ r) (hr : r ≤ 1 / 3) {d : ℕ} (hd : 1 ≤ d) {m : ℕ}
    (hm : 1 ≤ m) : (1 - r ^ m) ^ 2 ≤ hf q d m ∧ hf q d m ≤ 1 / (1 - r ^ m) ^ 2 := by
  have hr0 : 0 ≤ r := (abs_nonneg q).trans hq
  have h1 : |q ^ m| ≤ r ^ m := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hq _
  have h2 : |q ^ (d * m)| ≤ r ^ m := by
    rw [abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg _) hq _).trans
      (pow_le_pow_of_le_one hr0 (by linarith) (by nlinarith))
  have hrm : r ^ m ≤ 1 / 3 := (pow_le_of_le_one hr0 (by linarith) (by omega)).trans hr
  have hrm0 : 0 ≤ r ^ m := pow_nonneg hr0 _
  obtain ⟨a1, a2⟩ := abs_le.mp h1
  obtain ⟨b1, b2⟩ := abs_le.mp h2
  have hlo : (1 - r ^ m) ^ 2 ≤ (1 + q ^ m) * (1 + q ^ (d * m)) := by
    rw [sq]; exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have hhi : (1 + q ^ m) * (1 + q ^ (d * m)) ≤ (1 + r ^ m) ^ 2 := by
    rw [sq]; exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have hpos : 0 < (1 - r ^ m) ^ 2 := by nlinarith
  constructor
  · unfold hf
    rw [le_div_iff₀ (by linarith)]
    calc (1 - r ^ m) ^ 2 * ((1 + q ^ m) * (1 + q ^ (d * m)))
        ≤ (1 - r ^ m) ^ 2 * (1 + r ^ m) ^ 2 := mul_le_mul_of_nonneg_left hhi hpos.le
      _ = (1 - (r ^ m) ^ 2) ^ 2 := by ring
      _ ≤ 1 := pow_le_one₀ (by nlinarith) (by nlinarith)
  · unfold hf
    exact one_div_le_one_div_of_le hpos hlo

theorem hf_pos {q r : ℝ} (hq : |q| ≤ r) (hr : r ≤ 1 / 3) {d : ℕ} (hd : 1 ≤ d) {m : ℕ}
    (hm : 1 ≤ m) : 0 < hf q d m := by
  have hr0 : 0 ≤ r := (abs_nonneg q).trans hq
  have hrm : r ^ m ≤ 1 / 3 := (pow_le_of_le_one hr0 (by linarith) (by omega)).trans hr
  exact lt_of_lt_of_le (by nlinarith) (hf_bounds hq hr hd hm).1

/-- The tail `∏_{j<M} h(K + j + 1)` lies in `[(1 − S)², (1 − S)⁻²]`, `S = r^{K+1}/(1 − r)`. -/
theorem tail_bounds {q r : ℝ} (hq : |q| ≤ r) (hr : r ≤ 1 / 3) {d : ℕ} (hd : 1 ≤ d) (K M : ℕ) :
    (1 - r ^ (K + 1) / (1 - r)) ^ 2 ≤ ∏ j ∈ range M, hf q d (K + j + 1) ∧
      ∏ j ∈ range M, hf q d (K + j + 1) ≤ 1 / (1 - r ^ (K + 1) / (1 - r)) ^ 2 := by
  have hr0 : 0 ≤ r := (abs_nonneg q).trans hq
  have hL : 1 - r ^ (K + 1) / (1 - r) ≤ ∏ j ∈ range M, (1 - r ^ (K + j + 1)) :=
    prod_ge' (x := r) (abs_of_nonneg hr0).le (by linarith) (e := fun j => K + j + 1)
      (s := K + 1) (by omega) (fun n => by omega) M
  have hS : r ^ (K + 1) / (1 - r) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by linarith)]
    have := pow_le_of_le_one hr0 (by linarith : r ≤ 1) (n := K + 1) (by omega)
    linarith
  have hL0 : 0 < 1 - r ^ (K + 1) / (1 - r) := by linarith
  have hfac := fun j : ℕ => hf_bounds (m := K + j + 1) hq hr hd (by omega)
  have hrj : ∀ j : ℕ, 0 < 1 - r ^ (K + j + 1) := fun j => by
    have := pow_le_of_le_one hr0 (by linarith : r ≤ 1) (n := K + j + 1) (by omega)
    linarith
  constructor
  · calc (1 - r ^ (K + 1) / (1 - r)) ^ 2 ≤ (∏ j ∈ range M, (1 - r ^ (K + j + 1))) ^ 2 :=
          pow_le_pow_left₀ hL0.le hL 2
      _ = ∏ j ∈ range M, (1 - r ^ (K + j + 1)) ^ 2 := (prod_pow _ _ _).symm
      _ ≤ _ := Finset.prod_le_prod₀ (fun j _ => sq_nonneg _) (fun j _ => (hfac j).1)
  · calc ∏ j ∈ range M, hf q d (K + j + 1) ≤ ∏ j ∈ range M, (1 / (1 - r ^ (K + j + 1)) ^ 2) :=
          Finset.prod_le_prod₀ (fun j _ => (sq_nonneg _).trans (hfac j).1) (fun j _ => (hfac j).2)
      _ = 1 / (∏ j ∈ range M, (1 - r ^ (K + j + 1))) ^ 2 := by
          rw [prod_div_distrib, prod_const_one, prod_pow]
      _ ≤ _ := one_div_le_one_div_of_le (pow_pos hL0 2) (pow_le_pow_left₀ hL0.le hL 2)

/-- Bounds for the limit `Y` of `∏_{n<N} h(n+1)`: `H(1 − S)² ≤ Y ≤ H/(1 − S)²`. -/
theorem lim_bounds {q r Y : ℝ} (hq : |q| ≤ r) (hr : r ≤ 1 / 3) {d : ℕ} (hd : 1 ≤ d) (K : ℕ)
    (hY : Tendsto (fun N => ∏ n ∈ range N, hf q d (n + 1)) atTop (𝓝 Y)) :
    (∏ n ∈ range K, hf q d (n + 1)) * (1 - r ^ (K + 1) / (1 - r)) ^ 2 ≤ Y ∧
      Y ≤ (∏ n ∈ range K, hf q d (n + 1)) / (1 - r ^ (K + 1) / (1 - r)) ^ 2 := by
  have hY' := (tendsto_add_atTop_iff_nat K).mpr hY
  have hsplit : ∀ M, ∏ n ∈ range (M + K), hf q d (n + 1) =
      (∏ n ∈ range K, hf q d (n + 1)) * ∏ j ∈ range M, hf q d (K + j + 1) := by
    intro M; rw [Nat.add_comm, prod_range_add]
  have hH : 0 ≤ ∏ n ∈ range K, hf q d (n + 1) :=
    prod_nonneg fun n _ => (hf_pos hq hr hd (by omega)).le
  constructor
  · refine ge_of_tendsto' hY' fun M => ?_
    rw [hsplit]
    exact mul_le_mul_of_nonneg_left (tail_bounds hq hr hd K M).1 hH
  · refine le_of_tendsto' hY' fun M => ?_
    rw [hsplit]
    calc (∏ n ∈ range K, hf q d (n + 1)) * ∏ j ∈ range M, hf q d (K + j + 1)
        ≤ (∏ n ∈ range K, hf q d (n + 1)) * (1 / (1 - r ^ (K + 1) / (1 - r)) ^ 2) :=
          mul_le_mul_of_nonneg_left (tail_bounds hq hr hd K M).2 hH
      _ = _ := by ring

/-! ## 2. The eta quotients -/

local notation "𝕢" => Periodic.qParam

theorem qParam_mul (k : ℕ) (z : ℂ) : 𝕢 1 (k * z) = 𝕢 1 z ^ k := by
  simp only [Periodic.qParam, ← Complex.exp_natCast_mul]
  congr 1
  push_cast
  ring

/-- `A_k(z) = ∏' (1 − q^{k(n+1)})`, `q = e^{2πiz}`. -/
noncomputable def Ak (z : ℂ) (k : ℕ) : ℂ := ∏' n : ℕ, (1 - (𝕢 1 z ^ k) ^ (n + 1))

theorem eta_mul (k : ℕ) (z : ℂ) : ModularForm.eta (k * z) = 𝕢 24 (k * z) * Ak z k := by
  simp only [ModularForm.eta, eta_q, Ak, qParam_mul]

/-- `(η(z)η(dz)/(η(2z)η(2dz)))^e = q⁻¹ (A₁A_d/(A₂A_{2d}))^e` when `e(1 + d) = 24`. -/
theorem eta_ratio (z : ℂ) (d d2 e : ℕ) (hd2 : d2 = 2 * d) (he : e * (1 + d) = 24) :
    (ModularForm.eta ((1 : ℕ) * z) * ModularForm.eta (d * z) / (ModularForm.eta ((2 : ℕ) * z) * ModularForm.eta (d2 * z))) ^ e =
      (𝕢 1 z)⁻¹ * (Ak z 1 * Ak z d / (Ak z 2 * Ak z d2)) ^ e := by
  rw [eta_mul, eta_mul, eta_mul, eta_mul]
  have hsplit : ∀ a b c g A B C G : ℂ,
      a * A * (b * B) / (c * C * (g * G)) = (a * b / (c * g)) * (A * B / (C * G)) := by
    intros; ring
  rw [hsplit, mul_pow]
  congr 1
  simp only [Periodic.qParam]
  rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_sub, ← Complex.exp_natCast_mul,
    ← Complex.exp_neg]
  congr 1
  have : (e : ℂ) * (1 + d) = 24 := by exact_mod_cast he
  subst hd2
  push_cast
  linear_combination (-(2 * π * I * z) / 24) * this

/-- A real nome gives a real product: `∏' (1 − c^{n+1}) = a`, the limit of the real partial
products. -/
theorem A_real (c : ℝ) (hc : |c| < 1) :
    ∃ a : ℝ, (∏' n : ℕ, (1 - (c : ℂ) ^ (n + 1))) = a ∧
      Tendsto (fun N => ∏ n ∈ range N, (1 - c ^ (n + 1))) atTop (𝓝 a) := by
  have hn : ‖(c : ℂ)‖ < 1 := by rwa [Complex.norm_real, Real.norm_eq_abs]
  have ht := (multipliable_one_sub_pow hn).hasProd.tendsto_prod_nat
  set A := ∏' n : ℕ, (1 - (c : ℂ) ^ (n + 1))
  have hp : ∀ N, (∏ n ∈ range N, (1 - (c : ℂ) ^ (n + 1))) =
      ((∏ n ∈ range N, (1 - c ^ (n + 1)) : ℝ) : ℂ) := by
    intro N; push_cast; rfl
  simp_rw [hp] at ht
  have hre := (Complex.continuous_re.tendsto A).comp ht
  have him := (Complex.continuous_im.tendsto A).comp ht
  simp only [Function.comp_def, Complex.ofReal_re, Complex.ofReal_im] at hre him
  have h0 : A.im = 0 := tendsto_nhds_unique him tendsto_const_nhds
  exact ⟨A.re, Complex.ext (by simp) (by simp [h0]), hre⟩

theorem qParam_point (y : ℝ) : 𝕢 1 (-1 / 2 + y * I) = ((-Real.exp (-(2 * π * y)) : ℝ) : ℂ) := by
  simp only [Periodic.qParam, Complex.ofReal_one, div_one]
  have : 2 * (π : ℂ) * I * (-1 / 2 + y * I) = -(π * I) + ((-(2 * π * y) : ℝ) : ℂ) := by
    push_cast
    linear_combination (2 * π * y : ℂ) * Complex.I_sq
  rw [this, Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I, ← Complex.ofReal_exp]
  push_cast
  ring

theorem part_ge {q R : ℝ} (hq : |q| = R) (hR : R ≤ 1 / 3) {k : ℕ} (hk : 1 ≤ k) (N : ℕ) :
    1 / 2 ≤ ∏ n ∈ range N, (1 - (q ^ k) ^ (n + 1)) := by
  have hR0 : 0 ≤ R := hq ▸ abs_nonneg q
  have h : 1 - R ^ 1 / (1 - R) ≤ ∏ n ∈ range N, (1 - (q ^ k) ^ (n + 1)) :=
    prod_ge' (x := q ^ k) (r := R)
      (by rw [abs_pow, hq]; exact pow_le_of_le_one hR0 (by linarith) (by omega)) (by linarith)
      (e := fun n => n + 1) (s := 1) le_rfl (fun n => le_rfl) N
  have : R ^ 1 / (1 - R) ≤ 1 / 2 := by
    rw [pow_one, div_le_iff₀ (by linarith)]; linarith
  linarith

theorem partial_eq {q : ℝ} (hq : |q| < 1) {d : ℕ} (hd : 1 ≤ d) (N : ℕ) :
    (∏ n ∈ range N, (1 - (q ^ 1) ^ (n + 1))) * (∏ n ∈ range N, (1 - (q ^ d) ^ (n + 1))) /
      ((∏ n ∈ range N, (1 - (q ^ 2) ^ (n + 1))) * ∏ n ∈ range N, (1 - (q ^ (2 * d)) ^ (n + 1))) =
      ∏ n ∈ range N, hf q d (n + 1) := by
  rw [← prod_mul_distrib, ← prod_mul_distrib, ← prod_div_distrib]
  refine prod_congr rfl fun n _ => ?_
  have hu : |q ^ (n + 1)| < 1 := by rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg _) hq (by omega)
  have hv : |q ^ (d * (n + 1))| < 1 := by
    rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg _) hq (by positivity)
  obtain ⟨u1, u2⟩ := abs_lt.mp hu
  obtain ⟨v1, v2⟩ := abs_lt.mp hv
  have e1 : (q ^ 1) ^ (n + 1) = q ^ (n + 1) := by rw [pow_one]
  have e2 : (q ^ d) ^ (n + 1) = q ^ (d * (n + 1)) := (pow_mul _ _ _).symm
  have e3 : (q ^ 2) ^ (n + 1) = (q ^ (n + 1)) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm]
  have e4 : (q ^ (2 * d)) ^ (n + 1) = (q ^ (d * (n + 1))) ^ 2 := by
    rw [← pow_mul, ← pow_mul]; congr 1; ring
  rw [e1, e2, e3, e4, hf]
  rw [div_eq_div_iff (by
      have : 0 < (1 - (q ^ (n + 1)) ^ 2) * (1 - (q ^ (d * (n + 1))) ^ 2) := by
        apply mul_pos <;> nlinarith
      exact this.ne')
    (by
      have : 0 < (1 + q ^ (n + 1)) * (1 + q ^ (d * (n + 1))) := by
        apply mul_pos <;> linarith
      exact this.ne')]
  ring

/-- **The eta quotient at `w = −1/2 + iy` is real**: it equals `−Y^e/R`, `R = e^{−2πy}`,
`Y = lim ∏_{n<N} h(n+1)` with `q = −R`. -/
theorem value_eq (y : ℝ) (d e : ℕ) (hd : 1 ≤ d) (he : e * (1 + d) = 24)
    (hR : Real.exp (-(2 * π * y)) ≤ 1 / 3) :
    ∃ Y : ℝ, Tendsto (fun N => ∏ n ∈ range N, hf (-Real.exp (-(2 * π * y))) d (n + 1)) atTop (𝓝 Y) ∧
      (ModularForm.eta ((1 : ℕ) * (-1 / 2 + y * I)) * ModularForm.eta (d * (-1 / 2 + y * I)) /
          (ModularForm.eta ((2 : ℕ) * (-1 / 2 + y * I)) * ModularForm.eta ((2 * d : ℕ) * (-1 / 2 + y * I)))) ^ e =
        ((-(Y ^ e / Real.exp (-(2 * π * y))) : ℝ) : ℂ) := by
  set R := Real.exp (-(2 * π * y)) with hRdef
  set q : ℝ := -R with hqdef
  have hR0 : 0 < R := Real.exp_pos _
  have hqa : |q| = R := by rw [hqdef, abs_neg, abs_of_pos hR0]
  have hq1 : |q| < 1 := by rw [hqa]; linarith
  have hqP : 𝕢 1 (-1 / 2 + y * I) = (q : ℂ) := qParam_point y
  have hreal : ∀ k : ℕ, 1 ≤ k → ∃ a : ℝ, Ak (-1 / 2 + y * I) k = a ∧ 1 / 2 ≤ a ∧
      Tendsto (fun N => ∏ n ∈ range N, (1 - (q ^ k) ^ (n + 1))) atTop (𝓝 a) := by
    intro k hk
    have hc : |q ^ k| < 1 := by rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg _) hq1 (by omega)
    obtain ⟨a, ha, ht⟩ := A_real (q ^ k) hc
    refine ⟨a, ?_, ge_of_tendsto' ht (part_ge hqa hR hk), ht⟩
    rw [Ak, hqP, ← ha, Complex.ofReal_pow]
  obtain ⟨a1, h1, -, t1⟩ := hreal 1 le_rfl
  obtain ⟨ad, hd', -, td⟩ := hreal d hd
  obtain ⟨a2, h2, p2, t2⟩ := hreal 2 (by norm_num)
  obtain ⟨a2d, h2d, p2d, t2d⟩ := hreal (2 * d) (by omega)
  have hden : a2 * a2d ≠ 0 := (mul_pos (by linarith) (by linarith)).ne'
  have hT := (t1.mul td).div (t2.mul t2d) hden
  have hT' : Tendsto (fun N => ∏ n ∈ range N, hf q d (n + 1)) atTop
      (𝓝 (a1 * ad / (a2 * a2d))) := hT.congr fun N => partial_eq hq1 hd N
  refine ⟨a1 * ad / (a2 * a2d), hT', ?_⟩
  rw [eta_ratio _ d (2 * d) e rfl he, hqP, h1, hd', h2, h2d, hqdef]
  push_cast
  ring

/-! ## 3. Numerical bounds -/

theorem exp_lo_hi {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    (∑ m ∈ range 8, a ^ m / m.factorial) - a ^ 8 * (9 / (40320 * 8)) ≤ Real.exp a ∧
      Real.exp a ≤ (∑ m ∈ range 8, a ^ m / m.factorial) + a ^ 8 * (9 / (40320 * 8)) := by
  have h := Real.exp_bound (x := a) (by rwa [abs_of_nonneg ha0]) (n := 8) (by norm_num)
  rw [abs_of_nonneg ha0] at h
  norm_num [Nat.factorial] at h
  constructor <;> linarith [(abs_le.mp h).1, (abs_le.mp h).2]

/-- `e^{−π/√3} ∈ [0.162, 0.164]`. -/
theorem R12_bounds :
    0.162 ≤ Real.exp (-(2 * π * (1 / (2 * √3)))) ∧ Real.exp (-(2 * π * (1 / (2 * √3)))) ≤ 0.164 := by
  have hs1 : (1.73205 : ℝ) < √3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs2 : √3 < (1.73206 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs0 : (0 : ℝ) < √3 := by linarith
  have ht : 2 * π * (1 / (2 * √3)) = π / √3 := by field_simp
  have hp1 := Real.pi_gt_d4
  have hp2 := Real.pi_lt_d4
  have hlo : (1.8137 : ℝ) ≤ π / √3 := by rw [le_div_iff₀ hs0]; nlinarith
  have hhi : π / √3 ≤ (1.8139 : ℝ) := by rw [div_le_iff₀ hs0]; nlinarith
  have e1 := exp_lo_hi (a := 0.90685) (by norm_num) (by norm_num)
  have e2 := exp_lo_hi (a := 0.90695) (by norm_num) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at e1 e2
  have x1 : Real.exp 1.8137 = Real.exp 0.90685 * Real.exp 0.90685 := by
    rw [← Real.exp_add]; norm_num
  have x2 : Real.exp 1.8139 = Real.exp 0.90695 * Real.exp 0.90695 := by
    rw [← Real.exp_add]; norm_num
  have m1 : Real.exp 1.8137 ≤ Real.exp (π / √3) := Real.exp_le_exp.mpr hlo
  have m2 : Real.exp (π / √3) ≤ Real.exp 1.8139 := Real.exp_le_exp.mpr hhi
  have p1 : (6.0976 : ℝ) ≤ Real.exp 1.8137 := by rw [x1]; nlinarith [e1.1]
  have p2 : Real.exp 1.8139 ≤ (6.1728 : ℝ) := by
    rw [x2]; nlinarith [e2.2, Real.exp_pos 0.90695]
  rw [ht, Real.exp_neg]
  have hE : 0 < Real.exp (π / √3) := Real.exp_pos _
  constructor
  · rw [le_inv_comm₀ (by norm_num) hE]; norm_num; linarith
  · rw [inv_le_comm₀ hE (by norm_num)]; norm_num; linarith

/-- `e^{−π/√7} ∈ [0.30, 0.31]`. -/
theorem R28_bounds :
    0.30 ≤ Real.exp (-(2 * π * (1 / (2 * √7)))) ∧ Real.exp (-(2 * π * (1 / (2 * √7)))) ≤ 0.31 := by
  have hs1 : (2.6457 : ℝ) < √7 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs2 : √7 < (2.6458 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs0 : (0 : ℝ) < √7 := by linarith
  have ht : 2 * π * (1 / (2 * √7)) = π / √7 := by field_simp
  have hp1 := Real.pi_gt_d4
  have hp2 := Real.pi_lt_d4
  have hlo : (1.1873 : ℝ) ≤ π / √7 := by rw [le_div_iff₀ hs0]; nlinarith
  have hhi : π / √7 ≤ (1.1875 : ℝ) := by rw [div_le_iff₀ hs0]; nlinarith
  have e1 := exp_lo_hi (a := 0.59365) (by norm_num) (by norm_num)
  have e2 := exp_lo_hi (a := 0.59375) (by norm_num) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at e1 e2
  have x1 : Real.exp 1.1873 = Real.exp 0.59365 * Real.exp 0.59365 := by
    rw [← Real.exp_add]; norm_num
  have x2 : Real.exp 1.1875 = Real.exp 0.59375 * Real.exp 0.59375 := by
    rw [← Real.exp_add]; norm_num
  have m1 : Real.exp 1.1873 ≤ Real.exp (π / √7) := Real.exp_le_exp.mpr hlo
  have m2 : Real.exp (π / √7) ≤ Real.exp 1.1875 := Real.exp_le_exp.mpr hhi
  have p1 : (3.2259 : ℝ) ≤ Real.exp 1.1873 := by rw [x1]; nlinarith [e1.1]
  have p2 : Real.exp 1.1875 ≤ (3.3333 : ℝ) := by
    rw [x2]; nlinarith [e2.2, Real.exp_pos 0.59375]
  rw [ht, Real.exp_neg]
  have hE : 0 < Real.exp (π / √7) := Real.exp_pos _
  constructor
  · rw [le_inv_comm₀ (by norm_num) hE]; norm_num; linarith
  · rw [inv_le_comm₀ hE (by norm_num)]; norm_num; linarith

/-! ## 4. The two branch values -/

theorem two_dec {R b : ℝ} (h0 : 0 ≤ R) (hb : R ≤ b) (hb1 : b ≤ 1) (j k : ℕ) :
    (1 - b ^ j) * (1 - b ^ k) ≤ (1 - R ^ j) * (1 - R ^ k) :=
  mul_le_mul (by linarith [pow_le_pow_left₀ h0 hb j]) (by linarith [pow_le_pow_left₀ h0 hb k])
    (by linarith [pow_le_one₀ (h0.trans hb) hb1 (n := k)])
    (by linarith [pow_le_one₀ h0 (hb.trans hb1) (n := j)])

theorem two_inc {R b : ℝ} (h0 : 0 ≤ R) (hb : R ≤ b) (j k : ℕ) :
    (1 + R ^ j) * (1 + R ^ k) ≤ (1 + b ^ j) * (1 + b ^ k) :=
  mul_le_mul (by linarith [pow_le_pow_left₀ h0 hb j]) (by linarith [pow_le_pow_left₀ h0 hb k])
    (by linarith [pow_nonneg h0 k]) (by linarith [pow_nonneg (h0.trans hb) j])

theorem hf_of {q : ℝ} {d m : ℕ} {D lo hi c1 c2 : ℝ} (hD : (1 + q ^ m) * (1 + q ^ (d * m)) = D)
    (h1 : lo ≤ D) (h2 : D ≤ hi) (hlo : 0 < lo) (hc0 : 0 ≤ c1) (hc1 : c1 * hi ≤ 1)
    (hc2 : 1 ≤ c2 * lo) : c1 ≤ hf q d m ∧ hf q d m ≤ c2 := by
  have hD0 : 0 < D := hlo.trans_le h1
  have hc2' : 0 ≤ c2 := by
    by_contra h; rw [not_le] at h; nlinarith
  unfold hf
  rw [hD, le_div_iff₀ hD0, div_le_iff₀ hD0]
  exact ⟨by nlinarith, by nlinarith⟩

theorem mul_iv {x y lx ux ly uy : ℝ} (hx : lx ≤ x ∧ x ≤ ux) (hy : ly ≤ y ∧ y ≤ uy) (hlx : 0 ≤ lx)
    (hly : 0 ≤ ly) : lx * ly ≤ x * y ∧ x * y ≤ ux * uy :=
  ⟨mul_le_mul hx.1 hy.1 hly (hlx.trans hx.1),
    mul_le_mul hx.2 hy.2 (hly.trans hy.1) ((hlx.trans hx.1).trans hx.2)⟩

/-- From bounds `H ∈ [Hl, Hh]` and `S ≤ s` to bounds for `Y`. -/
theorem Y_iv {Y H S Hl Hh s : ℝ} (hY : H * (1 - S) ^ 2 ≤ Y ∧ Y ≤ H / (1 - S) ^ 2)
    (hH : Hl ≤ H ∧ H ≤ Hh) (hHl : 0 ≤ Hl) (hS0 : 0 ≤ S) (hS : S ≤ s) (hs : s < 1) :
    Hl * (1 - s) ^ 2 ≤ Y ∧ Y ≤ Hh / (1 - s) ^ 2 := by
  have h1 : (1 - s) ^ 2 ≤ (1 - S) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have h2 : (1 - S) ^ 2 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have hp : 0 < (1 - s) ^ 2 := by nlinarith
  have hp' : 0 < (1 - S) ^ 2 := lt_of_lt_of_le hp h1
  have hY0 : 0 ≤ Y := le_trans (mul_nonneg (hHl.trans hH.1) hp'.le) hY.1
  constructor
  · calc Hl * (1 - s) ^ 2 ≤ H * (1 - S) ^ 2 := mul_le_mul hH.1 h1 hp.le (hHl.trans hH.1)
      _ ≤ Y := hY.1
  · rw [le_div_iff₀ hp]
    have := hY.2
    rw [le_div_iff₀ hp'] at this
    nlinarith [mul_le_mul_of_nonneg_left h1 hY0]

/-- `w = 2P = −1/2 + i/(2√3)`. -/
noncomputable def w12 : ℂ := -1 / 2 + ((1 / (2 * √3) : ℝ) : ℂ) * I

/-- `w = 2P = −1/2 + i/(2√7)`. -/
noncomputable def w28 : ℂ := -1 / 2 + ((1 / (2 * √7) : ℝ) : ℂ) * I

/-- `P = w/2 = −1/4 + i/(4√3)` is the fixed point of the elliptic `(3, 1; −12, −3) ∈ W₃Γ₀(12)`:
`(3P + 1)/(−12P − 3) = P ⟺ 12P² + 6P + 1 = 0`. -/
theorem fix12 : 12 * (w12 / 2) ^ 2 + 6 * (w12 / 2) + 1 = 0 := by
  have hb : (((1 / (2 * √3) : ℝ) : ℂ)) ^ 2 = 1 / 12 := by
    have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have : (1 / (2 * √3) : ℝ) ^ 2 = 1 / 12 := by
      rw [div_pow, mul_pow, h3]; norm_num
    rw [← Complex.ofReal_pow, this]; norm_num
  unfold w12
  linear_combination (-3 : ℂ) * hb + (3 * (((1 / (2 * √3) : ℝ) : ℂ)) ^ 2) * Complex.I_sq

/-- `P = w/2 = −1/4 + i/(4√7)` is the fixed point of the elliptic `(−7, −2; 28, 7) ∈ W₇Γ₀(28)`:
`(−7P − 2)/(28P + 7) = P ⟺ 28P² + 14P + 2 = 0`. -/
theorem fix28 : 28 * (w28 / 2) ^ 2 + 14 * (w28 / 2) + 2 = 0 := by
  have hb : (((1 / (2 * √7) : ℝ) : ℂ)) ^ 2 = 1 / 28 := by
    have h7 : (√7 : ℝ) ^ 2 = 7 := Real.sq_sqrt (by norm_num)
    have : (1 / (2 * √7) : ℝ) ^ 2 = 1 / 28 := by
      rw [div_pow, mul_pow, h7]; norm_num
    rw [← Complex.ofReal_pow, this]; norm_num
  unfold w28
  linear_combination (-7 : ℂ) * hb + (7 * (((1 / (2 * √7) : ℝ) : ℂ)) ^ 2) * Complex.I_sq

/-- `F_K(P_X)` for `X = ⟨Γ₀(12), T^{1/2}W₃⟩`: `t(w) + 6`, `t = (η(τ)η(3τ)/(η(2τ)η(6τ)))⁶`. -/
noncomputable def F12 : ℂ :=
  (ModularForm.eta w12 * ModularForm.eta (3 * w12) /
    (ModularForm.eta (2 * w12) * ModularForm.eta (6 * w12))) ^ 6 + 6

/-- `F_K(P_X)` for `X = ⟨Γ₀(28), T^{1/2}W₇⟩`: `t(w) + 3`, `t = (η(τ)η(7τ)/(η(2τ)η(14τ)))³`. -/
noncomputable def F28 : ℂ :=
  (ModularForm.eta w28 * ModularForm.eta (7 * w28) /
    (ModularForm.eta (2 * w28) * ModularForm.eta (14 * w28))) ^ 3 + 3

/-- **`F_K(P_X)` is real and lies in `(−12, −4)`** (its value is `−10`). -/
theorem F12_bounds : ∃ v : ℝ, F12 = v ∧ -12 < v ∧ v < -4 := by
  obtain ⟨hR1, hR2⟩ := R12_bounds
  set R := Real.exp (-(2 * π * (1 / (2 * √3)))) with hRdef
  have hR0 : 0 ≤ R := by linarith
  obtain ⟨Y, hY, hv⟩ := value_eq (1 / (2 * √3)) 3 6 (by norm_num) (by norm_num) (by linarith)
  have e6 : ((2 * 3 : ℕ) : ℂ) = 6 := by norm_num
  simp only [Nat.cast_one, one_mul, Nat.cast_ofNat, e6] at hv
  refine ⟨6 - Y ^ 6 / R, ?_, ?_⟩
  · rw [← hRdef] at hv
    rw [F12, w12, hv]; push_cast; ring
  have hq : |(-R)| ≤ R := by rw [abs_neg, abs_of_nonneg hR0]
  have hL := lim_bounds hq (by linarith) (d := 3) (by norm_num) 3 hY
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, zero_add,
    Nat.reduceAdd] at hL
  have hR1' : R ≤ 1 := by linarith
  have a0 : (0 : ℝ) ≤ 0.162 := by norm_num
  have f1 := hf_of (q := -R) (d := 3) (m := 1) (c1 := 1.1984) (c2 := 1.2016) (by ring)
    (two_dec hR0 hR2 (by norm_num) 1 3) (two_dec a0 hR1 hR1' 1 3) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have f2 := hf_of (q := -R) (d := 3) (m := 2) (c1 := 0.9737) (c2 := 0.9745) (by ring)
    (two_inc a0 hR1 2 6) (two_inc hR0 hR2 2 6) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have f3 := hf_of (q := -R) (d := 3) (m := 3) (c1 := 1.0042) (c2 := 1.0045) (by ring)
    (two_dec hR0 hR2 (by norm_num) 3 9) (two_dec a0 hR1 hR1' 3 9) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hH := mul_iv (mul_iv f1 f2 (by norm_num) (by norm_num)) f3 (by norm_num) (by norm_num)
  have hS : R ^ 4 / (1 - R) ≤ 0.0009 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith [pow_le_pow_left₀ hR0 hR2 4]
  have hS0 : 0 ≤ R ^ 4 / (1 - R) := div_nonneg (by positivity) (by linarith)
  have hYb := Y_iv hL hH (by norm_num) hS0 hS (by norm_num)
  have hRpos : 0 < R := by linarith
  have hY0 : 0 ≤ Y := le_trans (by norm_num) hYb.1
  constructor
  · have h6 := pow_le_pow_left₀ hY0 hYb.2 6
    have : Y ^ 6 / R < 18 := by
      rw [div_lt_iff₀ hRpos]
      have : ((1.2016 : ℝ) * 0.9745 * 1.0045 / (1 - 0.0009) ^ 2) ^ 6 <
          18 * 0.162 := by norm_num
      nlinarith
    linarith
  · have h6 := pow_le_pow_left₀ (by norm_num) hYb.1 6
    have : 10 < Y ^ 6 / R := by
      rw [lt_div_iff₀ hRpos]
      have : 10 * 0.164 < ((1.1984 : ℝ) * 0.9737 * 1.0042 * (1 - 0.0009) ^ 2) ^ 6 := by norm_num
      nlinarith
    linarith

/-- **`F_K(P_X)` is real and lies in `(−6, −4)`** (its value is `−5`). -/
theorem F28_bounds : ∃ v : ℝ, F28 = v ∧ -6 < v ∧ v < -4 := by
  obtain ⟨hR1, hR2⟩ := R28_bounds
  set R := Real.exp (-(2 * π * (1 / (2 * √7)))) with hRdef
  have hR0 : 0 ≤ R := by linarith
  obtain ⟨Y, hY, hv⟩ := value_eq (1 / (2 * √7)) 7 3 (by norm_num) (by norm_num) (by linarith)
  have e14 : ((2 * 7 : ℕ) : ℂ) = 14 := by norm_num
  simp only [Nat.cast_one, one_mul, Nat.cast_ofNat, e14] at hv
  refine ⟨3 - Y ^ 3 / R, ?_, ?_⟩
  · rw [← hRdef] at hv
    rw [F28, w28, hv]; push_cast; ring
  have hq : |(-R)| ≤ R := by rw [abs_neg, abs_of_nonneg hR0]
  have hL := lim_bounds hq (by linarith) (d := 7) (by norm_num) 4 hY
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, zero_add,
    Nat.reduceAdd] at hL
  have hR1' : R ≤ 1 := by linarith
  have a0 : (0 : ℝ) ≤ 0.30 := by norm_num
  have f1 := hf_of (q := -R) (d := 7) (m := 1) (c1 := 1.4288) (c2 := 1.4497) (by ring)
    (two_dec hR0 hR2 (by norm_num) 1 7) (two_dec a0 hR1 hR1' 1 7) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have f2 := hf_of (q := -R) (d := 7) (m := 2) (c1 := 0.9123) (c2 := 0.9175) (by ring)
    (two_inc a0 hR1 2 14) (two_inc hR0 hR2 2 14) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have f3 := hf_of (q := -R) (d := 7) (m := 3) (c1 := 1.0277) (c2 := 1.0308) (by ring)
    (two_dec hR0 hR2 (by norm_num) 3 21) (two_dec a0 hR1 hR1' 3 21) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have f4 := hf_of (q := -R) (d := 7) (m := 4) (c1 := 0.9908) (c2 := 0.9920) (by ring)
    (two_inc a0 hR1 4 28) (two_inc hR0 hR2 4 28) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have hH := mul_iv (mul_iv (mul_iv f1 f2 (by norm_num) (by norm_num)) f3 (by norm_num)
    (by norm_num)) f4 (by norm_num) (by norm_num)
  have hS : R ^ 5 / (1 - R) ≤ 0.0042 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith [pow_le_pow_left₀ hR0 hR2 5]
  have hS0 : 0 ≤ R ^ 5 / (1 - R) := div_nonneg (by positivity) (by linarith)
  have hYb := Y_iv hL hH (by norm_num) hS0 hS (by norm_num)
  have hRpos : 0 < R := by linarith
  have hY0 : 0 ≤ Y := le_trans (by norm_num) hYb.1
  constructor
  · have h3 := pow_le_pow_left₀ hY0 hYb.2 3
    have : Y ^ 3 / R < 9 := by
      rw [div_lt_iff₀ hRpos]
      have : ((1.4497 : ℝ) * 0.9175 * 1.0308 * 0.9920 / (1 - 0.0042) ^ 2) ^ 3 < 9 * 0.30 := by
        norm_num
      nlinarith
    linarith
  · have h3 := pow_le_pow_left₀ (by norm_num) hYb.1 3
    have : 7 < Y ^ 3 / R := by
      rw [lt_div_iff₀ hRpos]
      have : 7 * 0.31 < ((1.4288 : ℝ) * 0.9123 * 1.0277 * 0.9908 * (1 - 0.0042) ^ 2) ^ 3 := by
        norm_num
      nlinarith
    linarith

end MonsterCN.BranchValue
