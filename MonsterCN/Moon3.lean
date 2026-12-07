import MonsterCN.Moon2

/-!
# Moonshine group, part 3: `MHyp` from the cited moonshine-module inputs

`G_g` is **defined** from the McKay–Thompson series `f = T_g` (`Gg f h`): the rational matrices
of positive determinant with `f ∘ γ = ζ f` for an `h`-th root of unity `ζ`
(= `Γ_g ⟨T^{1/h}⟩` of the paper, step 6). The structure `Inputs` lists the cited facts about
`V♮` in the analytic form in which the paper uses them (paper II, §2 and steps 1–6):

* `qexp`   — `T_g = q⁻¹ + O(1)` at `∞` (grading of `V♮`: `V♮₀ = ℂ1`).
* `ems_w`  — `T_g` is invariant under `Γ₀(nh)` (EMS, Weil representation; step 4).
* `dlm`    — `T_g ∘ γ = σ · Z(g^c, g^d)` for `γ ∈ SL₂(ℤ)` (Dong–Li–Mason).
* `pos`    — `Z(g^c, g^d)·q → 0` at `∞` when `n ∤ c` (positivity `ρ(V(g^c)) > 0`, step 2).
* `ems_s`  — `T_g(−1/τ) = Z(g, 1)(τ)` (EMS Prop 5.5).
* `spec`   — `Z(g,1)(τ + n) = e(t/h) Z(g,1)(τ)` (spectrum of `L₀` on `V(g)` in `t₀/n² + ℤ/n`,
             `t/h = t₀/n` in lowest terms).
* `hm`     — Hauptmodul property at the cusps (Borcherds + Carnahan, step 1): if `T_g ∘ A` is
             unbounded at `∞` (`A ∈ SL₂(ℤ)`), then `A·∞ ∈ Γ_g·∞`. This is the Hauptmodul
             property at the cusps, with `Γ_g ⊆ ℝˣ·GL₂⁺(ℚ)`
             (`Γ_g` lies in the normaliser of some `Γ₀(N)`, which is rational up to scalars:
             Helling; Conway–McKay–Sebbar), so the element `δ` is taken rational.

**`mhyp_of_inputs`** derives every field of `MHyp n h (Gg f h)`, including the finiteness of
`[G_g : Γ₀(n|h)]`, which is therefore no longer cited.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

noncomputable section

namespace MonsterCN.Moon

open Complex Filter Topology MonsterCN.TreeSpec MonsterCN.Assembly

def Sq : M2 := !![0, -1; 1, 0]
def Tq (x : ℚ) : M2 := !![1, x; 0, 1]
def Lz (n : ℕ) (e : ℤ) : ZM := !![1, 0; e * n, 1]

/-- **The cited inputs** about `f = T_g` (see the module docstring). -/
structure Inputs (n h : ℕ) (t : ℤ) (f : ℂ → ℂ) (Ztw : ℤ → ℤ → ℂ → ℂ) : Prop where
  n_pos : 0 < n
  h_pos : 0 < h
  h_dvd : h ∣ n
  t_cop : IsCoprime t h
  qexp : Qexp f
  ems_w : ∀ A : ZM, A.det = 1 → ((n * h : ℕ) : ℤ) ∣ A 1 0 → Eig f (zq A) 1
  dlm : ∀ A : ZM, A.det = 1 → ∃ σ : ℂ, ∀ z : ℂ, 0 < z.im →
    f (mob (zq A) z) = σ * Ztw (A 1 0) (A 1 1) z
  pos : ∀ c d : ℤ, ¬ (n : ℤ) ∣ c → ∀ x : ℝ,
    Tendsto (fun y : ℝ => Ztw c d (vl x y) * ee (vl x y)) atTop (𝓝 0)
  ems_s : ∀ z : ℂ, 0 < z.im → f (mob Sq z) = Ztw 1 0 z
  spec : ∀ z : ℂ, 0 < z.im → Ztw 1 0 (z + n) = ee ((t : ℂ) / h) * Ztw 1 0 z
  hm : ∀ A : ZM, A.det = 1 →
    (¬ ∃ C Y : ℝ, ∀ z : ℂ, 0 < z.im → Y ≤ z.im → ‖f (mob (zq A) z)‖ ≤ C) →
    ∃ δ : M2, 0 < δ.det ∧ Eig f δ 1 ∧ (δ * zq A) 1 0 = 0

/-- **The moonshine group** `G_g = {γ ∈ GL₂⁺(ℚ) : f ∘ γ = ζ f, ζ^h = 1}`. -/
def Gg (f : ℂ → ℂ) (h : ℕ) : Set M2 := {g | 0 < g.det ∧ ∃ ζ : ℂ, ζ ^ h = 1 ∧ Eig f g ζ}

variable {n h : ℕ} {t : ℤ} {f : ℂ → ℂ} {Ztw : ℤ → ℤ → ℂ → ℂ}

/-! ## Group structure -/

theorem det_inv_pos {a : M2} (ha : 0 < a.det) : 0 < a⁻¹.det := by
  rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_pos.mpr ha

theorem eig_mul {a b : M2} {ζ η : ℂ} (hA : Eig f a ζ) (hB : Eig f b η) (ha : a.det ≠ 0)
    (hb : 0 < b.det) : Eig f (a * b) (ζ * η) := by
  intro z hz
  rw [mob_mul ha hb hz, hA _ (mob_im_pos hb hz), hB z hz]; ring

theorem eig_inv {a : M2} {ζ : ℂ} (hA : Eig f a ζ) (hζ : ζ ≠ 0) (ha : 0 < a.det) :
    Eig f a⁻¹ ζ⁻¹ := by
  intro z hz
  have := hA _ (mob_im_pos (det_inv_pos ha) hz)
  rw [mob_mob_inv ha hz] at this
  rw [this, ← mul_assoc, inv_mul_cancel₀ hζ, one_mul]

theorem ne_zero_of_pow {ζ : ℂ} (hh : 0 < h) (hζ : ζ ^ h = 1) : ζ ≠ 0 := by
  rintro rfl; rw [zero_pow hh.ne'] at hζ; exact zero_ne_one hζ

theorem Gg_mul (hh : 0 < h) {a b : M2} (ha : a ∈ Gg f h) (hb : b ∈ Gg f h) : a * b ∈ Gg f h := by
  obtain ⟨ha0, ζ, hζ, hA⟩ := ha
  obtain ⟨hb0, η, hη, hB⟩ := hb
  exact ⟨by rw [Matrix.det_mul]; exact mul_pos ha0 hb0, ζ * η, by rw [mul_pow, hζ, hη, one_mul],
    eig_mul hA hB ha0.ne' hb0⟩

theorem Gg_inv (hh : 0 < h) {a : M2} (ha : a ∈ Gg f h) : a⁻¹ ∈ Gg f h := by
  obtain ⟨ha0, ζ, hζ, hA⟩ := ha
  exact ⟨det_inv_pos ha0, ζ⁻¹, by rw [inv_pow, hζ, inv_one], eig_inv hA (ne_zero_of_pow hh hζ) ha0⟩

theorem Gg_one : (1 : M2) ∈ Gg f h :=
  ⟨by simp, 1, one_pow _, fun z _ => by rw [mob_one, one_mul]⟩

theorem Gg_smul {g : M2} {c : ℚ} (hc : c ≠ 0) (hg : g ∈ Gg f h) : c • g ∈ Gg f h := by
  obtain ⟨hg0, ζ, hζ, hE⟩ := hg
  refine ⟨?_, ζ, hζ, fun z hz => by rw [mob_smul hc]; exact hE z hz⟩
  rw [Matrix.det_smul]; simp only [Fintype.card_fin]
  exact mul_pos (by positivity) hg0

/-! ## `e(·)` facts -/

theorem ee_int (k : ℤ) : ee (k : ℂ) = 1 := by
  rw [ee, show 2 * (Real.pi : ℂ) * I * k = k * (2 * Real.pi * I) by ring]
  exact Complex.exp_int_mul_two_pi_mul_I k

theorem ee_pow (u : ℂ) (m : ℕ) : ee u ^ m = ee (m * u) := by
  rw [ee, ee, ← Complex.exp_nat_mul]; ring_nf

theorem ee_root (hh : 0 < h) (k : ℤ) : ee ((k : ℂ) * (t / h)) ^ h = 1 := by
  have : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  rw [ee_pow, show (h : ℂ) * ((k : ℂ) * (t / h)) = ((k * t : ℤ) : ℂ) by
    push_cast; field_simp]
  exact ee_int _

/-! ## Translations, `Γ₀(nh)` -/

theorem mob_Tq (x : ℚ) (z : ℂ) : mob (Tq x) z = z + x := by
  simp [mob, mobR, Tq, toR]

theorem Tq_mul (x y : ℚ) : Tq x * Tq y = Tq (x + y) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Tq, Matrix.mul_apply, Fin.sum_univ_two]; ring

theorem Tq_inv (x : ℚ) : (Tq x)⁻¹ = Tq (-x) :=
  Matrix.inv_eq_left_inv (by rw [Tq_mul, neg_add_cancel]; ext i j; fin_cases i <;> fin_cases j <;> simp [Tq])

theorem Tq_det (x : ℚ) : (Tq x).det = 1 := by simp [Tq, Matrix.det_fin_two]

theorem gam_nh (I : Inputs n h t f Ztw) (A : ZM) (hd : A.det = 1) (hA : ((n * h : ℕ) : ℤ) ∣ A 1 0) :
    zq A ∈ Gg f h :=
  ⟨by rw [zq_det, hd]; norm_num, 1, one_pow _, I.ems_w A hd hA⟩

theorem zq_T (k : ℤ) : zq !![1, k; 0, 1] = Tq k := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Tq]

theorem period (I : Inputs n h t f Ztw) (k : ℤ) (z : ℂ) (hz : 0 < z.im) : f (z + k) = f z := by
  have := I.ems_w !![1, k; 0, 1] (by simp [Matrix.det_fin_two]) (by simp) z hz
  rw [zq_T, mob_Tq, one_mul] at this; exact_mod_cast this

theorem Tq_int (I : Inputs n h t f Ztw) (k : ℤ) : Tq k ∈ Gg f h := by
  rw [← zq_T]; exact gam_nh I _ (by simp [Matrix.det_fin_two]) (by simp)

theorem Tq_zpow (hh : 0 < h) {x : ℚ} (hx : Tq x ∈ Gg f h) (j : ℤ) : Tq (j * x) ∈ Gg f h := by
  induction j using Int.induction_on with
  | zero =>
    rw [show ((0 : ℤ) : ℚ) * x = 0 by simp, show Tq 0 = 1 by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Tq]]
    exact Gg_one
  | succ i ih =>
    rw [show ((i + 1 : ℤ) : ℚ) * x = i * x + x by push_cast; ring, ← Tq_mul]
    exact Gg_mul hh ih hx
  | pred i ih =>
    rw [show ((-(i : ℤ) - 1 : ℤ) : ℚ) * x = (-(i : ℤ) : ℤ) * x + -x by push_cast; ring, ← Tq_mul,
      ← Tq_inv]
    exact Gg_mul hh ih (Gg_inv hh hx)

/-! ## Upper-triangular elements -/

theorem up_char (I : Inputs n h t f Ztw) {g : M2} (hg : g ∈ Gg f h) (h10 : g 1 0 = 0) :
    g 0 0 = g 1 1 ∧ ∃ k : ℤ, (h : ℚ) * (g 0 1 / g 1 1) = k := by
  obtain ⟨hd, ζ, hζ, hE⟩ := hg
  obtain ⟨h1, h2⟩ := up_scal I.qexp (β := toR g) (by simp [h10])
    (by rw [toR_det]; exact_mod_cast hd) hE
  simp only [toR_apply] at h1 h2
  refine ⟨by exact_mod_cast h1, ?_⟩
  have h3 := congrArg (· ^ h) h2
  simp only [mul_pow, hζ, one_mul, one_pow] at h3
  rw [ee_pow] at h3
  obtain ⟨k, hk⟩ := ee_eq_one (x := (h : ℝ) * ((g 0 1 : ℝ) / (g 1 1 : ℝ))) (by push_cast at h3 ⊢; exact h3)
  exact ⟨k, by exact_mod_cast hk⟩

/-- `Stab_{G_g}(∞) ⊆ Γ₀(n|h)·ℚˣ`. -/
theorem up_mem (I : Inputs n h t f Ztw) {g : M2} (hg : g ∈ Gg f h) (h10 : g 1 0 = 0) :
    g ∈ G0nh n h := by
  obtain ⟨h1, k, hk⟩ := up_char I hg h10
  have hd := hg.1
  have hw : g 1 1 ≠ 0 := by
    rintro hw; rw [Matrix.det_fin_two, h10, hw] at hd; simp at hd
  have hq : (h : ℚ) ≠ 0 := by exact_mod_cast I.h_pos.ne'
  refine ⟨g 1 1, hw, 1, k, 0, 1, by simp, ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [h10, h1]
  rw [← hk]; field_simp

/-- **Translations in `G_g` lie in `(1/h)ℤ`.** -/
theorem trans_of (I : Inputs n h t f Ztw) (x : ℚ) (hx : !![1, x; 0, 1] ∈ Gg f h) :
    ∃ z : ℤ, x = z / h := by
  obtain ⟨-, k, hk⟩ := up_char I hx (by simp)
  have hq : (h : ℚ) ≠ 0 := by exact_mod_cast I.h_pos.ne'
  refine ⟨k, ?_⟩
  simp at hk; field_simp; linear_combination hk

/-! ## `G_g ∩ ℚˣ SL₂(ℤ) ⊆ Γ₀(n)` -/

theorem sl2_of (I : Inputs n h t f Ztw) (g : M2) (hg : g ∈ Gg f h) (c : ℚ) (hc : c ≠ 0) (U : M2)
    (hU : ∀ i j, ∃ z : ℤ, U i j = z) (hUd : U.det = 1) (he : g = c • U) :
    ∃ z : ℤ, U 1 0 = z ∧ (n : ℤ) ∣ z := by
  choose A hA using hU
  have hAU : zq (Matrix.of A) = U := by ext i j; simp [hA]
  have hAd : (Matrix.of A).det = 1 := by
    have := zq_det (Matrix.of A); rw [hAU, hUd] at this; exact_mod_cast this.symm
  refine ⟨A 1 0, hA 1 0, ?_⟩
  by_contra hnd
  obtain ⟨σ, hσ⟩ := I.dlm _ hAd
  obtain ⟨-, ζ, hζ, hE⟩ := hg
  have hP := I.pos (A 1 0) (A 1 1) hnd 0
  have h1 : Tendsto (fun y : ℝ => f (vl 0 y) * ee (vl 0 y)) atTop (𝓝 (ζ⁻¹ * (σ * 0))) := by
    refine ((hP.const_mul σ).const_mul ζ⁻¹).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with y hy
    have hz : 0 < (vl 0 y).im := by simpa using hy
    have e1 := hσ _ hz
    have e2 := hE _ hz
    rw [he, mob_smul hc, ← hAU] at e2
    simp only [Matrix.of_apply] at e1
    rw [← mul_assoc σ, ← e1, e2, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (ne_zero_of_pow I.h_pos hζ),
      one_mul]
  simp only [mul_zero] at h1
  exact one_ne_zero (tendsto_nhds_unique (I.qexp 0) h1)

/-! ## The character on `Γ₀(n)` -/

theorem mob_Sq (z : ℂ) : mob Sq z = -1 / z := by simp [mob, mobR, Sq, toR]

theorem Sq_det : Sq.det = 1 := by simp [Sq, Matrix.det_fin_two]

theorem spec_iter (I : Inputs n h t f Ztw) (k : ℤ) (u : ℂ) (hu : 0 < u.im) :
    Ztw 1 0 (u + k * n) = ee ((k : ℂ) * (t / h)) * Ztw 1 0 u := by
  induction k using Int.induction_on generalizing u with
  | zero => simp [ee]
  | succ i ih =>
    have := I.spec (u + ((i : ℤ) : ℂ) * n) (by simpa using hu)
    rw [show u + (((i : ℤ) + 1 : ℤ) : ℂ) * n = u + ((i : ℤ) : ℂ) * n + n by push_cast; ring, this,
      ih u hu, ← mul_assoc, ← ee_add]
    congr 2; push_cast; ring
  | pred i ih =>
    have := I.spec (u + ((-(i : ℤ) - 1 : ℤ) : ℂ) * n) (by simpa using hu)
    rw [show u + ((-(i : ℤ) - 1 : ℤ) : ℂ) * n + n = u + ((-(i : ℤ) : ℤ) : ℂ) * n by push_cast; ring,
      ih u hu] at this
    have h1 := ee_neg_mul ((t : ℂ) / h)
    have e : ee ((((-(i : ℤ) - 1 : ℤ)) : ℂ) * (t / h)) =
        ee (-((t : ℂ) / h)) * ee ((((-(i : ℤ)) : ℤ) : ℂ) * (t / h)) := by
      rw [← ee_add]; congr 1; push_cast; ring
    rw [e, mul_assoc, this, ← mul_assoc, mul_comm (ee _) (ee ((t : ℂ) / h)), h1, one_mul]

theorem Lz_det (e : ℤ) : (Lz n e).det = 1 := by simp [Lz, Matrix.det_fin_two]

theorem Sq_Sq {z : ℂ} (hz : z ≠ 0) : mob Sq (mob Sq z) = z := by
  rw [mob_Sq, mob_Sq]; field_simp

/-- `f ∘ L_e = e(-e t/h) f`, `L_e = (1 0; en 1) = S T^{-en} S⁻¹`. -/
theorem eig_L (I : Inputs n h t f Ztw) (e : ℤ) :
    Eig f (zq (Lz n e)) (ee (-(e : ℂ) * (t / h))) := by
  intro z hz
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  have hS : 0 < (mob Sq z).im := mob_im_pos (by rw [Sq_det]; norm_num) hz
  have hw : 0 < (mob Sq z + ((-e : ℤ) : ℂ) * n).im := by simpa using hS
  have hden : (e : ℂ) * n * z + 1 ≠ 0 := by
    have := den_ne (g := toR (zq (Lz n e))) (by rw [toR_det, zq_det, Lz_det]; norm_num) hz
    simpa [Lz, toR] using this
  have lhs : mob (zq (Lz n e)) z = z / ((e : ℂ) * n * z + 1) := by
    simp [mob, mobR, toR, Lz]
  have key : -1 / z + ((-e : ℤ) : ℂ) * n = -(((e : ℂ) * n * z + 1) / z) := by
    push_cast; field_simp; ring
  have hL : mob (zq (Lz n e)) z = mob Sq (mob Sq z + ((-e : ℤ) : ℂ) * n) := by
    rw [lhs, mob_Sq, mob_Sq, key, div_neg, neg_div, neg_neg, one_div_div]
  rw [hL, I.ems_s _ hw, spec_iter I (-e) _ hS, ← I.ems_s _ hS, Sq_Sq hz0]
  push_cast; ring_nf

theorem Lz_mul (e e' : ℤ) : Lz n e * Lz n e' = Lz n (e + e') := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Lz, Matrix.mul_apply, Fin.sum_univ_two]; ring

theorem Lz_mem (I : Inputs n h t f Ztw) (e : ℤ) : zq (Lz n e) ∈ Gg f h := by
  refine ⟨by rw [zq_det, Lz_det]; norm_num, _, ?_, eig_L I e⟩
  rw [show -(e : ℂ) * (t / h) = ((-e : ℤ) : ℂ) * (t / h) by push_cast; ring]
  exact ee_root I.h_pos _

theorem Lz_zero : Lz n 0 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [Lz]

/-- **`Γ₀(n) ⊆ G_g`.** -/
theorem gam0_mem (I : Inputs n h t f Ztw) (A : ZM) (hd : A.det = 1) (hA : (n : ℤ) ∣ A 1 0) :
    zq A ∈ Gg f h := by
  obtain ⟨C, hC⟩ := hA
  have hcop : IsCoprime (A 1 1) (h : ℤ) := by
    have : IsCoprime (A 1 1) (n : ℤ) := ⟨A 0 0, -(A 0 1 * C), by
      rw [Matrix.det_fin_two, hC] at hd; linear_combination hd⟩
    exact this.of_isCoprime_of_dvd_right (Int.natCast_dvd_natCast.mpr I.h_dvd)
  obtain ⟨u, v, huv⟩ := hcop
  set e := -C * u
  set A' := A * Lz n e
  have hA' : zq A' ∈ Gg f h := by
    refine gam_nh I A' (by simp [A', Matrix.det_mul, hd, Lz_det]) ⟨C * v, ?_⟩
    simp only [A', Lz, Matrix.mul_apply, Fin.sum_univ_two]; simp [hC, e]; push_cast
    linear_combination -(n : ℤ) * C * huv
  have : A = A' * Lz n (-e) := by
    simp only [A']; rw [Matrix.mul_assoc, Lz_mul, add_neg_cancel, Lz_zero, Matrix.mul_one]
  rw [this, zq_mul]
  exact Gg_mul I.h_pos hA' (Lz_mem I _)

/-! ## `T^{1/h} ∈ G_g` (Hauptmodul step) -/

theorem T_th (I : Inputs n h t f Ztw) : Tq ((t : ℚ) / h) ∈ Gg f h := by
  obtain ⟨ζ1, hζ1def⟩ : ∃ ζ : ℂ, ζ = ee (-((t : ℂ) / h)) := ⟨_, rfl⟩
  have hL : Eig f (zq (Lz n 1)) ζ1 := by
    have := eig_L I 1
    rw [show -(((1 : ℤ)) : ℂ) * ((t : ℂ) / h) = -((t : ℂ) / h) by push_cast; ring] at this
    rw [hζ1def]; exact this
  have hζ1 : ζ1 ≠ 0 := by rw [hζ1def]; exact ee_ne _
  -- `f ∘ L₁` is unbounded
  have hunb : ¬ ∃ C Y : ℝ, ∀ z : ℂ, 0 < z.im → Y ≤ z.im → ‖f (mob (zq (Lz n 1)) z)‖ ≤ C := by
    rintro ⟨C, Y, hCY⟩
    obtain ⟨z, hz, hYz, hfz⟩ := unbounded I.qexp (C / ‖ζ1‖) Y
    have h1 := hCY z hz hYz
    rw [hL z hz, norm_mul] at h1
    rw [div_lt_iff₀ (norm_pos_iff.mpr hζ1)] at hfz
    nlinarith
  obtain ⟨δq, hδqd, hδqE, h10q⟩ := I.hm _ (Lz_det 1) hunb
  obtain ⟨δ, hδdef⟩ : ∃ δ : MR, δ = toR δq := ⟨_, rfl⟩
  have hδd : 0 < δ.det := by rw [hδdef, toR_det]; exact_mod_cast hδqd
  have hδE : EigR f δ 1 := by rw [hδdef]; exact hδqE
  have h10 : (δ * toR (zq (Lz n 1))) 1 0 = 0 := by
    rw [hδdef, ← toR_mul, toR_apply, h10q]; simp
  have hLd : 0 < (toR (zq (Lz n 1))).det := by rw [toR_det, zq_det, Lz_det]; norm_num
  obtain ⟨β, hβdef⟩ : ∃ β : MR, β = δ * toR (zq (Lz n 1)) := ⟨_, rfl⟩
  rw [← hβdef] at h10
  have hβd : 0 < β.det := by rw [hβdef, Matrix.det_mul]; exact mul_pos hδd hLd
  have hβE : EigR f β ζ1 := by
    intro z hz
    rw [hβdef, mobR_mul hδd.ne' hLd hz, hδE _ (im_pos hLd hz), one_mul]
    exact hL z hz
  obtain ⟨h00, h2⟩ := up_scal I.qexp h10 hβd hβE
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = β 0 1 / β 1 1 := ⟨_, rfl⟩
  have h2' : ζ1 * ee (s : ℂ) = 1 := by rw [hsdef]; push_cast; exact h2
  have hw : β 1 1 ≠ 0 := by
    rintro hw; rw [Matrix.det_fin_two, h10, hw] at hβd; simp at hβd
  -- `s ≡ t/h (mod 1)`
  obtain ⟨k, hk⟩ : ∃ k : ℤ, s - (t : ℝ) / h = k := by
    apply ee_eq_one
    have h3 : ee ((s : ℂ) + -((t : ℂ) / h)) = 1 := by rw [ee_add, ← hζ1def, mul_comm]; exact h2'
    rw [← h3]; congr 1; push_cast; ring
  have hβz : ∀ u : ℂ, mobR β u = u + s := by
    intro u
    have : (β 1 1 : ℂ) ≠ 0 := by exact_mod_cast hw
    simp only [mobR, h10, h00, Complex.ofReal_zero, zero_mul, zero_add]
    rw [hsdef]; push_cast; field_simp
  refine ⟨by rw [Tq_det]; norm_num, ζ1, ?_, ?_⟩
  · rw [hζ1def, show -((t : ℂ) / h) = ((-1 : ℤ) : ℂ) * (t / h) by push_cast; ring]
    exact ee_root I.h_pos _
  · intro z hz
    rw [mob_Tq]
    have hz' : 0 < (z + ((-k : ℤ) : ℂ)).im := by simpa using hz
    have h5 := hβE _ hz'
    rw [hβz, period I (-k) z hz] at h5
    rw [← h5]; congr 1
    have h6 : (s : ℂ) = (t : ℂ) / h + k := by
      have := congrArg (fun x : ℝ => (x : ℂ)) hk; push_cast at this; linear_combination this
    rw [h6]; push_cast; ring

theorem T_inv_h (I : Inputs n h t f Ztw) (j : ℤ) : Tq ((j : ℚ) / h) ∈ Gg f h := by
  obtain ⟨u, v, huv⟩ := I.t_cop
  have hq : (h : ℚ) ≠ 0 := by exact_mod_cast I.h_pos.ne'
  have h1 : Tq (1 / h) ∈ Gg f h := by
    have e : (1 : ℚ) / h = (u : ℚ) * ((t : ℚ) / h) + (v : ℤ) := by
      have : (u : ℚ) * t + v * h = 1 := by exact_mod_cast huv
      field_simp; linear_combination -this
    rw [e, ← Tq_mul]
    exact Gg_mul I.h_pos (Tq_zpow I.h_pos (T_th I) u) (Tq_int I v)
  have := Tq_zpow I.h_pos h1 j
  rwa [mul_one_div] at this

/-! ## `Γ₀(n|h) ⊆ G_g` -/

theorem zq_Lz (e : ℤ) : zq (Lz n e) = !![1, 0; (e : ℚ) * n, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Lz]

theorem G0nh_sub (I : Inputs n h t f Ztw) : G0nh n h ⊆ Gg f h := by
  rintro g ⟨c, hc, a, b, x, d, hdet, rfl⟩
  apply Gg_smul hc
  set m : ℕ := n / h
  have hn : (n : ℚ) = m * h := by simp only [m]; exact_mod_cast (Nat.div_mul_cancel I.h_dvd).symm
  have hq : (h : ℚ) ≠ 0 := by exact_mod_cast I.h_pos.ne'
  have hcop : IsCoprime a ((m : ℤ) * b) := ⟨d, -x, by linear_combination hdet⟩
  obtain ⟨e, he⟩ := exists_coprime_shift a ((m : ℤ) * b) I.h_pos hcop
  obtain ⟨u, v, huv⟩ := he
  have huvQ : (u : ℚ) * (a + m * b * e) + v * h = 1 := by exact_mod_cast huv
  set A0 : ZM := !![a + m * b * e, b * v; n * (x + d * e), m * (x + d * e) * (-b * u) + d]
  have hY : !![(a : ℚ), b / h; n * x, d] * zq (Lz n e) * Tq (((-b * u : ℤ) : ℚ) / h) = zq A0 := by
    rw [zq_Lz, Tq, Matrix.mul_fin_two, Matrix.mul_fin_two]
    ext i j; fin_cases i <;> fin_cases j
    · simp [A0]; rw [hn]; field_simp
    · simp [A0]; rw [hn]; field_simp; linear_combination (-(b : ℚ)) * huvQ
    · simp [A0]; rw [hn]; ring
    · simp [A0]; rw [hn]; field_simp
  have hXd : (!![(a : ℚ), b / h; n * x, d]).det = 1 := by
    rw [Matrix.det_fin_two_of, hn, show (b : ℚ) / h * (m * h * x) = m * b * x by field_simp]
    exact_mod_cast hdet
  have hdetY : A0.det = 1 := by
    have := congrArg Matrix.det hY
    rw [zq_det, Matrix.det_mul, Matrix.det_mul, Tq_det, zq_det, Lz_det, hXd] at this
    simp at this; exact_mod_cast this.symm
  have hY0 : zq A0 ∈ Gg f h := gam0_mem I A0 hdetY ⟨x + d * e, by simp [A0]⟩
  have hX : !![(a : ℚ), b / h; n * x, d] =
      zq A0 * Tq (-(((-b * u : ℤ) : ℚ) / h)) * zq (Lz n (-e)) := by
    rw [← hY, Matrix.mul_assoc (_ * zq (Lz n e)), Tq_mul, add_neg_cancel,
      show Tq 0 = 1 by ext i j; fin_cases i <;> fin_cases j <;> simp [Tq], Matrix.mul_one,
      Matrix.mul_assoc, ← zq_mul, Lz_mul, add_neg_cancel, Lz_zero, zq_one, Matrix.mul_one]
  rw [hX]
  refine Gg_mul I.h_pos (Gg_mul I.h_pos hY0 ?_) (Lz_mem I _)
  have := T_inv_h I (b * u)
  rw [show (((b * u : ℤ)) : ℚ) / h = -(((-b * u : ℤ) : ℚ) / h) by push_cast; ring] at this
  exact this

end MonsterCN.Moon
