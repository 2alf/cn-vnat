import MonsterCN.Moon1

/-!
# Moonshine group, part 2: arithmetic of `Γ(N)`, `Γ₀(n)` and `Γ₀(n|h)`

* `exists_coprime_shift`: `gcd(a, M) = 1 ⇒ ∃ e, gcd(a + M e, h) = 1`.
* `gamma_trans`: `Γ(N)` is transitive on primitive vectors with the same residues mod `N`.
* `prim_vec`: every nonzero rational vector is a rational multiple of a primitive integer vector.
* `G0nh_mul`: `Γ₀(n|h)·ℚˣ` is closed under products; `zq_G0nh`: `Γ₀(n) ⊆ Γ₀(n|h)`.
* `conj_G0nh`: for rational invertible `k`, `k⁻¹ Γ(M) k ⊆ Γ₀(n|h)` for some `M > 0`.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

noncomputable section

namespace MonsterCN.Moon

open MonsterCN.TreeSpec MonsterCN.Assembly

/-! ## A coprime shift -/

theorem exists_coprime_shift (a M : ℤ) {h : ℕ} (hh : 0 < h) (hc : IsCoprime a M) :
    ∃ e : ℤ, IsCoprime (a + M * e) h := by
  classical
  set P : Finset ℕ := h.primeFactors.filter (fun p => ¬ (p : ℤ) ∣ a)
  set e : ℤ := ∏ p ∈ P, (p : ℤ)
  refine ⟨e, ?_⟩
  rw [Int.isCoprime_iff_gcd_eq_one]
  by_contra hne
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
  have hpI : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have h1 : (p : ℤ) ∣ a + M * e :=
    (Int.natCast_dvd_natCast.mpr hpd).trans (Int.gcd_dvd_left _ _)
  have h2 : (p : ℤ) ∣ (h : ℤ) := (Int.natCast_dvd_natCast.mpr hpd).trans (Int.gcd_dvd_right _ _)
  have hph : p ∣ h := Int.natCast_dvd_natCast.mp h2
  have hpmem : p ∈ h.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hph, hh.ne'⟩
  by_cases hpa : (p : ℤ) ∣ a
  · have hpe : ¬ (p : ℤ) ∣ e := by
      intro hd
      obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hpI _).mp hd
      have hq' := (Finset.mem_filter.mp hq)
      have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq'.1
      have : p = q := (Nat.prime_dvd_prime_iff_eq hp hqp).mp (Int.natCast_dvd_natCast.mp hpq)
      exact hq'.2 (this ▸ hpa)
    have hpM : ¬ (p : ℤ) ∣ M := fun hd => hpI.not_unit (hc.isUnit_of_dvd' hpa hd)
    have : (p : ℤ) ∣ M * e := by
      have := dvd_sub h1 hpa; simpa using this
    rcases hpI.dvd_or_dvd this with h3 | h3
    · exact hpM h3
    · exact hpe h3
  · have hpP : p ∈ P := Finset.mem_filter.mpr ⟨hpmem, hpa⟩
    have hpe : (p : ℤ) ∣ e := Finset.dvd_prod_of_mem _ hpP
    apply hpa
    have := dvd_sub h1 (dvd_mul_of_dvd_right hpe M)
    simpa using this

/-! ## Primitive vectors and `Γ(N)` -/

theorem prim_vec (p q : ℚ) (hpq : p ≠ 0 ∨ q ≠ 0) :
    ∃ l : ℚ, l ≠ 0 ∧ ∃ a c : ℤ, IsCoprime a c ∧ p = l * a ∧ q = l * c := by
  set P : ℤ := p.num * q.den
  set Q : ℤ := q.num * p.den
  have hPQ : P ≠ 0 ∨ Q ≠ 0 := by
    rcases hpq with h | h
    · left; exact mul_ne_zero (Rat.num_ne_zero.mpr h) (by exact_mod_cast q.den_nz)
    · right; exact mul_ne_zero (Rat.num_ne_zero.mpr h) (by exact_mod_cast p.den_nz)
  have hG : 0 < Int.gcd P Q := Int.gcd_pos_iff.mpr hPQ
  set G := Int.gcd P Q
  obtain ⟨a, ha⟩ : (G : ℤ) ∣ P := Int.gcd_dvd_left _ _
  obtain ⟨c, hc⟩ : (G : ℤ) ∣ Q := Int.gcd_dvd_right _ _
  have hcop : IsCoprime a c := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have h1 := Int.gcd_ediv_gcd_ediv_gcd (i := P) (j := Q) hG
    rw [show P / (G : ℤ) = a by rw [ha]; exact Int.mul_ediv_cancel_left _ (by exact_mod_cast hG.ne'),
      show Q / (G : ℤ) = c by rw [hc]; exact Int.mul_ediv_cancel_left _ (by exact_mod_cast hG.ne')] at h1
    exact h1
  have hD : (p.den : ℚ) * q.den ≠ 0 := by positivity
  refine ⟨(G : ℚ) / (p.den * q.den), div_ne_zero (by exact_mod_cast hG.ne') hD, a, c, hcop, ?_, ?_⟩
  · have hP : (P : ℚ) = G * a := by exact_mod_cast ha
    have hP2 : p * (p.den * q.den) = G * a := by
      rw [← hP]; simp only [P]; push_cast; rw [← mul_assoc, Rat.mul_den_eq_num]
    rw [div_mul_eq_mul_div, eq_div_iff hD]; exact hP2
  · have hQ : (Q : ℚ) = G * c := by exact_mod_cast hc
    have hQ2 : q * (p.den * q.den) = G * c := by
      rw [← hQ]; simp only [Q]; push_cast
      rw [mul_comm (p.den : ℚ), ← mul_assoc, Rat.mul_den_eq_num]
    rw [div_mul_eq_mul_div, eq_div_iff hD]; exact hQ2

/-- **`Γ(N)` acts transitively on primitive vectors with given residues mod `N`.** -/
theorem gamma_trans (N : ℕ) {a1 c1 a2 c2 : ℤ} (h1 : IsCoprime a1 c1) (h2 : IsCoprime a2 c2)
    (ha : (N : ℤ) ∣ a1 - a2) (hc : (N : ℤ) ∣ c1 - c2) :
    ∃ ε : ZM, ε.det = 1 ∧ (∀ i j, (N : ℤ) ∣ (ε - 1) i j) ∧
      ε 0 0 * a1 + ε 0 1 * c1 = a2 ∧ ε 1 0 * a1 + ε 1 1 * c1 = c2 := by
  obtain ⟨d1, x1, e1⟩ := h1
  obtain ⟨d2, x2, e2⟩ := h2
  obtain ⟨b1, rfl⟩ : ∃ b, x1 = -b := ⟨-x1, by ring⟩
  obtain ⟨b2, rfl⟩ : ∃ b, x2 = -b := ⟨-x2, by ring⟩
  have e1' : a1 * d1 - b1 * c1 = 1 := by linear_combination e1
  have e2' : a2 * d2 - b2 * c2 = 1 := by linear_combination e2
  -- `ε = σ₂ Tᵏ adj σ₁`, `k = d₁(b₁ - b₂) - b₁(d₁ - d₂)`
  refine ⟨!![a2 * d1 - (b2 + (d1 * (b1 - b2) - b1 * (d1 - d2)) * a2) * c1,
      -(a2 * b1) + (b2 + (d1 * (b1 - b2) - b1 * (d1 - d2)) * a2) * a1;
      c2 * d1 - (d2 + (d1 * (b1 - b2) - b1 * (d1 - d2)) * c2) * c1,
      -(c2 * b1) + (d2 + (d1 * (b1 - b2) - b1 * (d1 - d2)) * c2) * a1], ?_, ?_, ?_, ?_⟩
  · rw [Matrix.det_fin_two_of]
    linear_combination (a2 * d2 - b2 * c2) * e1' + e2'
  · have ha' : ((a2 : ℤ) : ZMod N) = a1 := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr ha
    have hc' : ((c2 : ℤ) : ZMod N) = c1 := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr hc
    have E1 : ((a1 : ZMod N)) * d1 - b1 * c1 = 1 := by
      have := congrArg (Int.cast (R := ZMod N)) e1'; push_cast at this; exact this
    have E2 : ((a1 : ZMod N)) * d2 - b2 * c1 = 1 := by
      have := congrArg (Int.cast (R := ZMod N)) e2'; push_cast at this; rw [ha', hc'] at this; exact this
    intro i j
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    fin_cases i <;> fin_cases j
    · simp [Matrix.sub_apply]; push_cast; simp only [ha', hc']
      linear_combination (1 + (c1 : ZMod N) * b2) * E1 - (c1 : ZMod N) * b1 * E2
    · simp [Matrix.sub_apply]; push_cast; simp only [ha', hc']
      linear_combination (-(a1 : ZMod N) * b2) * E1 + (a1 : ZMod N) * b1 * E2
    · simp [Matrix.sub_apply]; push_cast; simp only [ha', hc']
      linear_combination ((c1 : ZMod N) * d2) * E1 - (c1 : ZMod N) * d1 * E2
    · simp [Matrix.sub_apply]; push_cast; simp only [ha', hc']
      linear_combination (1 - (a1 : ZMod N) * d2) * E1 + (a1 : ZMod N) * d1 * E2
  · simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons]
    linear_combination a2 * e1'
  · simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons]
    linear_combination c2 * e1'

/-! ## `Γ₀(n|h)·ℚˣ` -/

section G0nh

variable {n h : ℕ}

theorem G0nh_mul (hh : 0 < h) (hhn : h ∣ n) {A B : M2} (hA : A ∈ G0nh n h) (hB : B ∈ G0nh n h) :
    A * B ∈ G0nh n h := by
  obtain ⟨c1, hc1, a1, b1, x1, d1, h1, rfl⟩ := hA
  obtain ⟨c2, hc2, a2, b2, x2, d2, h2, rfl⟩ := hB
  set m : ℕ := n / h
  have hn : (n : ℚ) = m * h := by
    simp only [m]; exact_mod_cast (Nat.div_mul_cancel hhn).symm
  have hq : (h : ℚ) ≠ 0 := by exact_mod_cast hh.ne'
  refine ⟨c1 * c2, mul_ne_zero hc1 hc2, a1 * a2 + m * b1 * x2, a1 * b2 + b1 * d2,
    x1 * a2 + d1 * x2, m * x1 * b2 + d1 * d2, ?_, ?_⟩
  · linear_combination (a2 * d2 - (m : ℤ) * b2 * x2) * h1 + h2
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, hn] <;> field_simp <;> ring

/-- `Γ₀(n) ⊆ Γ₀(n|h)`. -/
theorem zq_G0nh (hh : 0 < h) (hhn : h ∣ n) (A : ZM) (hd : A.det = 1) (hA : (n : ℤ) ∣ A 1 0) :
    zq A ∈ G0nh n h := by
  obtain ⟨x, hx⟩ := hA
  set m : ℕ := n / h
  have hn : (n : ℤ) = m * h := by simp only [m]; exact_mod_cast (Nat.div_mul_cancel hhn).symm
  have hq : (h : ℚ) ≠ 0 := by exact_mod_cast hh.ne'
  refine ⟨1, one_ne_zero, A 0 0, h * A 0 1, x, A 1 1, ?_, ?_⟩
  · rw [Matrix.det_fin_two, hx, hn] at hd; linear_combination hd
  · ext i j; fin_cases i <;> fin_cases j <;> simp [hx] <;> field_simp

theorem den_mul_int (q : ℚ) {L : ℕ} (hL : q.den ∣ L) : ∃ z : ℤ, (L : ℚ) * q = z := by
  obtain ⟨t, rfl⟩ := hL
  refine ⟨t * q.num, ?_⟩
  push_cast
  rw [show (q.den : ℚ) * t * q = t * (q * q.den) by ring, Rat.mul_den_eq_num]

/-- **Conjugation.** For a rational invertible `k` there is `M > 0` with `k⁻¹ Γ(M) k ⊆ Γ₀(n|h)`. -/
theorem conj_G0nh (hn : 0 < n) (hh : 0 < h) (hhn : h ∣ n) (k : M2) (hk : k.det ≠ 0) :
    ∃ M : ℕ, 0 < M ∧ ∀ η : ZM, η.det = 1 → (∀ i j, (M : ℤ) ∣ (η - 1) i j) →
      k⁻¹ * zq η * k ∈ G0nh n h := by
  classical
  set L : ℕ := ∏ i : Fin 2, ∏ j : Fin 2, ((k i j).den * (k⁻¹ i j).den) with hLdef
  have hLpos : 0 < L := Finset.prod_pos fun i _ => Finset.prod_pos fun j _ =>
    Nat.mul_pos (k i j).den_pos (k⁻¹ i j).den_pos
  have hdv : ∀ i j, (k i j).den ∣ L ∧ (k⁻¹ i j).den ∣ L := by
    intro i j
    have : (k i j).den * (k⁻¹ i j).den ∣ L :=
      (Finset.dvd_prod_of_mem (fun j => (k i j).den * (k⁻¹ i j).den) (Finset.mem_univ j)).trans
        (Finset.dvd_prod_of_mem (fun i => ∏ j : Fin 2, ((k i j).den * (k⁻¹ i j).den)) (Finset.mem_univ i))
    exact ⟨(dvd_mul_right _ _).trans this, (dvd_mul_left _ _).trans this⟩
  choose K1 hK1 using fun i j => den_mul_int (k i j) (hdv i j).1
  choose K2 hK2 using fun i j => den_mul_int (k⁻¹ i j) (hdv i j).2
  have eK1 : zq (Matrix.of K1) = (L : ℚ) • k := by ext i j; simp [hK1]
  have eK2 : zq (Matrix.of K2) = (L : ℚ) • k⁻¹ := by ext i j; simp [hK2]
  refine ⟨n * L * L, Nat.mul_pos (Nat.mul_pos hn hLpos) hLpos, ?_⟩
  intro η hη hM
  choose X hX using hM
  set R : ZM := 1 + (n : ℤ) • (Matrix.of K2 * Matrix.of X * Matrix.of K1)
  have hu : IsUnit k.det := isUnit_iff_ne_zero.mpr hk
  have hηX : zq η = 1 + ((n * L * L : ℕ) : ℚ) • zq (Matrix.of X) := by
    ext i j
    have e : η i j = (1 : ZM) i j + ((n * L * L : ℕ) : ℤ) * X i j := by
      have := hX i j; rw [Matrix.sub_apply] at this; linarith
    simp only [zq_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, e]
    push_cast
    fin_cases i <;> fin_cases j <;> simp
  have hzqR : zq R = 1 + (n : ℚ) • (zq (Matrix.of K2) * zq (Matrix.of X) * zq (Matrix.of K1)) := by
    rw [← zq_mul, ← zq_mul]
    ext i j
    simp only [R, zq_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_add,
      Int.cast_mul, Int.cast_natCast]
    fin_cases i <;> fin_cases j <;> simp
  have hR : k⁻¹ * zq η * k = zq R := by
    rw [hηX, hzqR, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.nonsing_inv_mul _ hu,
      Matrix.mul_smul, Matrix.smul_mul, eK1, eK2]
    congr 1
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
    congr 1; push_cast; ring
  rw [hR]
  apply zq_G0nh hh hhn
  · have h1 : (zq R).det = 1 := by
      rw [← hR, Matrix.det_mul, Matrix.det_mul, zq_det, hη, Matrix.det_nonsing_inv,
        Ring.inverse_eq_inv']
      push_cast; field_simp
    rw [zq_det] at h1; exact_mod_cast h1
  · simp only [R, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    simp

end G0nh

end MonsterCN.Moon
