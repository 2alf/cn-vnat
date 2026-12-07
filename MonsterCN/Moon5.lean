import MonsterCN.Moon4

/-!
# Moonshine group, part 5: `h ∣ 24` (paper II, step 5)

From the cited inputs `Inputs n h t f Ztw`:

* `eig_unique`  — the eigenvalue of `γ` on `f = T_g` is unique (`f ≢ 0` by `Qexp`);
* `sq_cong`     — for `d` coprime to `n`, `h ∣ d² − 1`. With `γ = (a b; n d) ∈ Γ₀(n)`,
  `γ L₁ = M γ` where `M = γ L₁ γ⁻¹ = (1+bdn, −b²n; d²n, 1−bdn)`, and `M L_{−d²} ∈ Γ₀(nh)`; so the
  character values give `e(−t/h) = e(−d²t/h)`, i.e. `h ∣ (d²−1)t`, and `t` is a unit mod `h`;
* `h_dvd_24`    — hence `h ∣ 24` (for `n < 120`, by a finite check on the residues mod `h`).

So the pair `(n, h)` of every Monster class is one of the 190 pairs of the classification.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

noncomputable section

namespace MonsterCN.Moon

open Complex MonsterCN.TreeSpec MonsterCN.Assembly

variable {n h : ℕ} {t : ℤ} {f : ℂ → ℂ} {Ztw : ℤ → ℤ → ℂ → ℂ}

/-- The eigenvalue of an element on `f` is unique. -/
theorem eig_unique (F1 : Qexp f) {g : M2} {a b : ℂ} (ha : Eig f g a) (hb : Eig f g b) : a = b := by
  obtain ⟨z, hz, -, hfz⟩ := unbounded F1 0 0
  have h1 := ha z hz
  rw [hb z hz] at h1
  have : f z ≠ 0 := by intro h0; rw [h0, norm_zero] at hfz; exact lt_irrefl _ hfz
  exact (mul_right_cancel₀ this h1).symm

/-- **`h ∣ d² − 1`** for every `d` coprime to `n`. -/
theorem sq_cong (I : Inputs n h t f Ztw) (d : ℤ) (hd : IsCoprime d n) : (h : ℤ) ∣ d ^ 2 - 1 := by
  obtain ⟨u, v, huv⟩ := hd
  -- γ = (a b; n d) with a d − b n = 1
  obtain ⟨a, b, hab⟩ : ∃ a b : ℤ, a * d - b * n = 1 := ⟨u, -v, by linear_combination huv⟩
  let γ : ZM := !![a, b; (n : ℤ), d]
  let M : ZM := !![1 + b * d * n, -(b * b * n); d * d * n, 1 - b * d * n]
  have hγ : γ.det = 1 := by simp [γ, Matrix.det_fin_two]; linear_combination hab
  have hM : M.det = 1 := by simp [M, Matrix.det_fin_two]; ring
  have hcomm : γ * Lz n 1 = M * γ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [γ, M, Lz, Matrix.mul_apply, Fin.sum_univ_two] <;>
      first | ring1 | linear_combination (-(b * n)) * hab | linear_combination (-(d * n)) * hab
  -- eigenvalues
  obtain ⟨-, ζ, hζ, hEγ⟩ := gam0_mem I γ hγ (by simp [γ])
  have hγpos : 0 < (zq γ).det := by rw [zq_det, hγ]; norm_num
  have hMpos : 0 < (zq M).det := by rw [zq_det, hM]; norm_num
  have hL1 := eig_L I 1
  have hMLd : Eig f (zq (M * Lz n (-(d * d)))) 1 := by
    refine I.ems_w _ (by rw [Matrix.det_mul, hM, Lz_det]; norm_num) ⟨b * d * d * d * (n / h : ℕ), ?_⟩
    obtain ⟨k, hk⟩ := I.h_dvd
    have hk' : ((n / h : ℕ) : ℤ) = k := by
      rw [hk, Nat.mul_div_cancel_left _ I.h_pos]
    rw [hk']
    simp only [M, Lz, Matrix.mul_apply, Fin.sum_univ_two]; simp
    rw [hk]; push_cast; ring
  have hMeq : M = (M * Lz n (-(d * d))) * Lz n (d * d) := by
    rw [Matrix.mul_assoc, Lz_mul, neg_add_cancel, Lz_zero, Matrix.mul_one]
  have hEM : Eig f (zq M) (1 * ee (-((d * d : ℤ) : ℂ) * (t / h))) := by
    rw [hMeq, zq_mul]
    exact eig_mul hMLd (eig_L I (d * d))
      (by rw [zq_det, Matrix.det_mul, hM, Lz_det]; norm_num)
      (by rw [zq_det, Lz_det]; norm_num)
  have e1 : Eig f (zq (γ * Lz n 1)) (ζ * ee (-((1 : ℤ) : ℂ) * (t / h))) := by
    rw [zq_mul]; exact eig_mul hEγ hL1 hγpos.ne' (by rw [zq_det, Lz_det]; norm_num)
  have e2 : Eig f (zq (γ * Lz n 1)) (1 * ee (-((d * d : ℤ) : ℂ) * (t / h)) * ζ) := by
    rw [hcomm, zq_mul]; exact eig_mul hEM hEγ hMpos.ne' hγpos
  have heq := eig_unique I.qexp e1 e2
  have hζ0 : ζ ≠ 0 := ne_zero_of_pow I.h_pos hζ
  have hee : ee (-((1 : ℤ) : ℂ) * (t / h)) = ee (-((d * d : ℤ) : ℂ) * (t / h)) := by
    apply mul_left_cancel₀ hζ0; rw [heq]; ring
  -- e((d² − 1) t / h) = 1
  have hx : ee ((((d ^ 2 - 1) * t : ℤ) : ℝ) / (h : ℝ) : ℝ) = 1 := by
    have h2 := ee_neg_mul (((d * d : ℤ) : ℂ) * (t / h))
    have : ((((((d ^ 2 - 1) * t : ℤ) : ℝ) / (h : ℝ) : ℝ)) : ℂ) =
        ((d * d : ℤ) : ℂ) * (t / h) + -((1 : ℤ) : ℂ) * (t / h) := by
      push_cast; ring
    rw [this, ee_add, hee, show -((d * d : ℤ) : ℂ) * (t / h) = -(((d * d : ℤ) : ℂ) * (t / h)) by ring, h2]
  obtain ⟨k, hk⟩ := ee_eq_one hx
  have hh0 : (h : ℝ) ≠ 0 := by exact_mod_cast I.h_pos.ne'
  have hdiv : (h : ℤ) ∣ (d ^ 2 - 1) * t := by
    refine ⟨k, ?_⟩
    have : (((d ^ 2 - 1) * t : ℤ) : ℝ) = (h : ℝ) * k := by
      rw [div_eq_iff hh0] at hk; rw [hk]; ring
    exact_mod_cast this
  exact (I.t_cop.symm.dvd_of_dvd_mul_right hdiv)

/-- Finite fact: if `h < 120` and every unit `r` mod `h` has `r² ≡ 1`, then `h ∣ 24`. -/
theorem dvd24_check : ∀ h < 120, 0 < h →
    (∀ r < h, Nat.gcd r h = 1 → (r * r) % h = 1 % h) → h ∣ 24 := by
  decide +kernel

/-- **`h ∣ 24`** (paper II, step 5). -/
theorem h_dvd_24 (I : Inputs n h t f Ztw) (hn : n < 120) : h ∣ 24 := by
  have hh := I.h_pos
  have hhn : h ≤ n := Nat.le_of_dvd I.n_pos I.h_dvd
  refine dvd24_check h (by omega) hh fun r _ hr => ?_
  have hcop : IsCoprime (r : ℤ) (h : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]; exact_mod_cast hr
  obtain ⟨e, he⟩ := exists_coprime_shift (r : ℤ) (h : ℤ) I.n_pos hcop
  have hsq := sq_cong I _ he
  -- (r + h e)² − 1 ≡ r² − 1 (mod h)
  have h2 : (h : ℤ) ∣ (r : ℤ) * r - 1 := by
    have hre : (r : ℤ) * r - 1 = ((r : ℤ) + h * e) ^ 2 - 1 - h * (2 * r * e + h * e * e) := by ring
    rw [hre]; exact dvd_sub hsq (dvd_mul_right _ _)
  have h3 := (Int.modEq_iff_dvd.mpr h2).symm
  unfold Int.ModEq at h3
  exact_mod_cast h3

end MonsterCN.Moon
