import MonsterCN.RaySpec
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The elementary core of strong approximation for `SL₂(ℤ_(p))`

The orbit certificates use the local generators `T = (1 1; 0 1)` and `L = (1 0; 1 1)` (conjugated to
the centre). Here:

* `congr_act` — two `p`-integral matrices that agree modulo `p^{N+1}` act identically on every
  lattice `X` with `p^N ℤ_(p)² ⊆ X ⊆ ℤ_(p)²` (the ball of radius `N` around the root);
* `sl2_word` — every `s ∈ SL₂(ℤ_(p))` agrees modulo `p^N` with a word in integer powers of `T`
  and `L`.

Together: on any finite set of vertices near the root, every element of `SL₂(ℤ_(p))` acts as a
word in the generators — the statement that replaces strong approximation in the orbit argument.
-/

set_option linter.unusedSectionVars false

namespace MonsterCN.LocalGen

open MonsterCN.TreeSpec

variable {p : ℕ} [hp : Fact p.Prime]

/-- `1 + p r` is a `p`-adic unit for `p`-integral `r`. -/
theorem punit_one_add {r : ℚ} (hr : PInt p r) : PUnit p (1 + p * r) := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  -- write `r = n / d` with `p ∤ d`
  set n := r.num
  set d := r.den
  have hd : ¬ p ∣ d := hr
  have hr' : r = (n : ℚ) / d := (Rat.num_div_den r).symm
  have hd0 : (d : ℚ) ≠ 0 := by exact_mod_cast r.den_nz
  have hnum : ¬ (p : ℤ) ∣ (d + p * n : ℤ) := by
    intro h
    have : (p : ℤ) ∣ (d : ℤ) := by
      have h2 : (p : ℤ) ∣ (p : ℤ) * n := dvd_mul_right _ _
      have := (Int.dvd_add_right h2).mp (by simpa [add_comm] using h)
      exact this
    exact hd (Int.natCast_dvd_natCast.mp this)
  have heq : 1 + (p : ℚ) * r = ((d + p * n : ℤ) : ℚ) / (d : ℕ) := by
    rw [hr']; push_cast; field_simp
  rw [heq]
  have hU := (RaySpec.punit_int (p := p) hnum).mul (PUnit.natCast hd).inv
  rwa [div_eq_mul_inv]

/-- **Congruence lemma.** If `s, s'` are `p`-integral with `s` invertible over `ℤ_(p)`, and
`s' ≡ s (mod p^{N+1})`, then `s'` and `s` act identically on every lattice `X` with
`X ⊆ ℤ_(p)²` and `p^N ℤ_(p)² ⊆ X` (i.e. `p^N X⁻¹` is `p`-integral). -/
theorem congr_act (N : ℕ) (X s s' : M2) (hXd : X.det ≠ 0) (hX : ∀ i j, PInt p (X i j))
    (hXi : ∀ i j, PInt p ((p : ℚ) ^ N * X⁻¹ i j))
    (hs : ∀ i j, PInt p (s i j)) (hds : PUnit p s.det)
    (hss : ∀ i j, PInt p ((s' - s) i j / (p : ℚ) ^ (N + 1))) :
    LEq p (s' * X) (s * X) := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hsd : s.det ≠ 0 := hds.1
  -- `E = (s' − s) / p^{N+1}` is `p`-integral; `s⁻¹` is `p`-integral
  set E : M2 := ((p : ℚ) ^ (N + 1))⁻¹ • (s' - s) with hE
  have hEe : ∀ i j, PInt p (E i j) := by
    intro i j; rw [hE, Matrix.smul_apply, smul_eq_mul, mul_comm, ← div_eq_mul_inv]; exact hss i j
  have hsinv : ∀ i j, PInt p (s⁻¹ i j) := by
    intro i j
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, Matrix.adjugate_fin_two]
    fin_cases i <;> fin_cases j <;> simp only [smul_eq_mul] <;>
      first | exact hds.2.2.mul (hs _ _) | exact hds.2.2.mul (hs _ _).neg |
        (simp; first | exact hds.2.2.mul (hs _ _) | exact hds.2.2.mul (hs _ _).neg)
  -- `F = (p^N X⁻¹) s⁻¹ E X`, so `s'X = sX (1 + p F)`
  set Y : M2 := (p : ℚ) ^ N • X⁻¹ with hY
  have hYe : ∀ i j, PInt p (Y i j) := by
    intro i j; rw [hY, Matrix.smul_apply, smul_eq_mul]; exact hXi i j
  set F : M2 := Y * s⁻¹ * E * X with hF
  have hFe : ∀ i j, PInt p (F i j) :=
    mat_entries_mul (mat_entries_mul (mat_entries_mul hYe hsinv) hEe) hX
  have hkey : s' * X = s * X * (1 + (p : ℚ) • F) := by
    have hsinv1 : s * s⁻¹ = 1 := Matrix.mul_nonsing_inv s (isUnit_iff_ne_zero.mpr hsd)
    have hXinv1 : X * X⁻¹ = 1 := Matrix.mul_nonsing_inv X (isUnit_iff_ne_zero.mpr hXd)
    have hs' : s' = s + (p : ℚ) ^ (N + 1) • E := by
      rw [hE, smul_smul, mul_inv_cancel₀ (pow_ne_zero _ hp0), one_smul]; abel
    rw [hs', hF, hY, Matrix.mul_add, Matrix.mul_one, Matrix.add_mul]
    congr 1
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← Matrix.mul_assoc]
    rw [show s * X * X⁻¹ = s by rw [Matrix.mul_assoc, hXinv1, Matrix.mul_one],
      show s * s⁻¹ = 1 from hsinv1, Matrix.one_mul, pow_succ, mul_comm]
  set M : M2 := 1 + (p : ℚ) • F with hM
  have hMe : ∀ i j, PInt p (M i j) := by
    intro i j
    rw [hM, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have h1 : PInt p ((1 : M2) i j) := one_entries i j
    exact h1.add ((PInt.natCast p).mul (hFe i j))
  have hdM : PUnit p M.det := by
    rw [hM, Matrix.det_fin_two]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq,
      Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
      Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), zero_add]
    have : (1 + (p : ℚ) * F 0 0) * (1 + (p : ℚ) * F 1 1) - (p : ℚ) * F 0 1 * ((p : ℚ) * F 1 0) =
        1 + (p : ℚ) * (F 0 0 + F 1 1 + (p : ℚ) * (F 0 0 * F 1 1 - F 0 1 * F 1 0)) := by ring
    rw [this]
    exact punit_one_add (((hFe 0 0).add (hFe 1 1)).add ((PInt.natCast p).mul
      (((hFe 0 0).mul (hFe 1 1)).sub ((hFe 0 1).mul (hFe 1 0)))))
  rw [hkey]
  exact LEq.mul_right hMe hdM

/-! ## Words in `T` and `L` -/

/-- Upper / lower elementary matrices with a rational parameter. -/
def eU (x : ℚ) : M2 := !![1, x; 0, 1]
def eL (x : ℚ) : M2 := !![1, 0; x, 1]

/-- A word: `(true, x)` is `eU x`, `(false, x)` is `eL x`. -/
def wordQ : List (Bool × ℚ) → M2
  | [] => 1
  | (b, x) :: w => (if b then eU x else eL x) * wordQ w

/-- Congruence of matrices modulo `p^N`. -/
def Cong (p N : ℕ) (A B : M2) : Prop := ∀ i j, PInt p ((A - B) i j / (p : ℚ) ^ N)

theorem approx_int (N : ℕ) {x : ℚ} (hx : PInt p x) :
    ∃ a : ℤ, PInt p ((x - a) / (p : ℚ) ^ N) := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hd : ¬ p ∣ x.den := hx
  have hcop : IsCoprime (x.den : ℤ) ((p : ℤ) ^ N) := by
    apply IsCoprime.pow_right
    rw [Int.isCoprime_iff_gcd_eq_one]
    have := (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr hd))
    simpa [Int.gcd_natCast_natCast] using this
  obtain ⟨u, v, huv⟩ := hcop
  refine ⟨x.num * u, ?_⟩
  have hd0 : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
  have : (x - ((x.num * u : ℤ) : ℚ)) / (p : ℚ) ^ N = ((x.num * v : ℤ) : ℚ) / (x.den : ℕ) := by
    have huv' : (u : ℚ) * x.den + v * (p : ℚ) ^ N = 1 := by exact_mod_cast huv
    nth_rewrite 1 [← Rat.num_div_den x]
    push_cast
    field_simp
    first
    | linear_combination (x.num : ℚ) * huv'
    | linear_combination (-(x.num : ℚ)) * huv'
    | linear_combination (-2 * (x.num : ℚ)) * huv'
    | linear_combination (2 * (x.num : ℚ)) * huv'
  rw [this]; exact PInt.div_natCast _ hd

theorem eU_entries {x : ℚ} (hx : PInt p x) : ∀ i j, PInt p (eU x i j) := by
  intro i j; fin_cases i <;> fin_cases j <;> simp [eU, PInt.one, PInt.zero, hx]

theorem eL_entries {x : ℚ} (hx : PInt p x) : ∀ i j, PInt p (eL x i j) := by
  intro i j; fin_cases i <;> fin_cases j <;> simp [eL, PInt.one, PInt.zero, hx]

theorem wordQ_entries : ∀ w : List (Bool × ℚ), (∀ x ∈ w, PInt p x.2) →
    ∀ i j, PInt p (wordQ w i j)
  | [], _ => by intro i j; simpa [wordQ] using one_entries (p := p) i j
  | (b, x) :: w, h => by
    have hx : PInt p x := h (b, x) (by simp)
    have hw := wordQ_entries w (fun y hy => h y (by simp [hy]))
    simp only [wordQ]
    split_ifs
    · exact mat_entries_mul (eU_entries hx) hw
    · exact mat_entries_mul (eL_entries hx) hw

/-- Products respect congruence (all factors `p`-integral). -/
theorem Cong.mul {N : ℕ} {A A' B B' : M2} (hA : Cong p N A A') (hB : Cong p N B B')
    (hB' : ∀ i j, PInt p (B i j)) (hA' : ∀ i j, PInt p (A' i j)) :
    Cong p N (A * B) (A' * B') := by
  intro i j
  have : (A * B - A' * B') i j / (p : ℚ) ^ N =
      ((A - A') i 0 / (p : ℚ) ^ N) * B 0 j + ((A - A') i 1 / (p : ℚ) ^ N) * B 1 j +
      (A' i 0 * ((B - B') 0 j / (p : ℚ) ^ N) + A' i 1 * ((B - B') 1 j / (p : ℚ) ^ N)) := by
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two]; ring
  rw [this]
  exact (((hA i 0).mul (hB' 0 j)).add ((hA i 1).mul (hB' 1 j))).add
    (((hA' i 0).mul (hB 0 j)).add ((hA' i 1).mul (hB 1 j)))

/-- Every `p`-integral rational word is congruent to an integer word. -/
theorem wordQ_approx (N : ℕ) : ∀ w : List (Bool × ℚ), (∀ x ∈ w, PInt p x.2) →
    ∃ w' : List (Bool × ℤ), Cong p N (wordQ w) (wordQ (w'.map fun y => (y.1, (y.2 : ℚ))))
  | [], _ => ⟨[], by intro i j; simp [wordQ, PInt.zero]⟩
  | (b, x) :: w, h => by
    have hx : PInt p x := h (b, x) (by simp)
    have hw : ∀ y ∈ w, PInt p y.2 := fun y hy => h y (by simp [hy])
    obtain ⟨w', hw'⟩ := wordQ_approx N w hw
    obtain ⟨a, ha⟩ := approx_int N hx
    refine ⟨(b, a) :: w', ?_⟩
    simp only [List.map_cons, wordQ]
    split_ifs
    · refine Cong.mul (fun i j => ?_) hw' (wordQ_entries w hw) (eU_entries (PInt.intCast a))
      fin_cases i <;> fin_cases j <;> simp [eU, PInt.zero, ha]
    · refine Cong.mul (fun i j => ?_) hw' (wordQ_entries w hw) (eL_entries (PInt.intCast a))
      fin_cases i <;> fin_cases j <;> simp [eL, PInt.zero, ha]

theorem unit_case (t : M2) (ht : ∀ i j, PInt p (t i j)) (hdt : t.det = 1)
    (ha : PUnit p (t 0 0)) :
    ∃ w : List (Bool × ℚ), (∀ x ∈ w, PInt p x.2) ∧ t = wordQ w := by
  have ha0 := ha.1
  refine ⟨[(false, t 1 0 / t 0 0), (true, t 0 0 * t 0 1), (true, t 0 0), (false, -(t 0 0)⁻¹),
    (true, t 0 0), (true, -1), (false, 1), (true, -1)], ?_, ?_⟩
  · intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (ht 1 0).mul ha.2.2
    · exact ha.2.1.mul (ht 0 1)
    · exact ha.2.1
    · exact ha.2.2.neg
    · exact ha.2.1
    · exact PInt.one.neg
    · exact PInt.one
    · exact PInt.one.neg
  · have hdt' : t 0 0 * t 1 1 - t 0 1 * t 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact hdt
    ext i j
    fin_cases i <;> fin_cases j <;> simp [wordQ, eU, eL, Matrix.mul_apply, Fin.sum_univ_two] <;>
      (try field_simp) <;>
      first | ring1 | linear_combination hdt' | linear_combination (-1 : ℚ) * hdt' |
        linear_combination t 0 0 * hdt' | linear_combination (-(t 0 0)) * hdt'

/-- **Elementary factorisation.** Every `s ∈ SL₂(ℤ_(p))` is a word in `eU`, `eL` with
`p`-integral parameters. -/
theorem sl2_elem (s : M2) (hs : ∀ i j, PInt p (s i j)) (hdet : s.det = 1) :
    ∃ w : List (Bool × ℚ), (∀ x ∈ w, PInt p x.2) ∧ s = wordQ w := by
  by_cases ha : PUnit p (s 0 0)
  · exact unit_case s hs hdet ha
  · have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
    have hdiv : ∀ x : ℚ, PInt p x → ¬ PUnit p x → PInt p (x / p) := by
      intro x hx hnu
      by_cases h0 : x = 0
      · rw [h0, zero_div]; exact PInt.zero
      · exact TreeSpec.PInt.div_p_of_not_unit hx h0 (fun hi => hnu ⟨h0, hx, hi⟩)
    have hc : PUnit p (s 1 0) := by
      by_contra hc
      apply TreeSpec.not_pint_inv_p (p := p)
      have h1 : (p : ℚ)⁻¹ = (s 0 0 / p) * s 1 1 - s 0 1 * (s 1 0 / p) := by
        rw [Matrix.det_fin_two] at hdet
        have : (s 0 0 / p) * s 1 1 - s 0 1 * (s 1 0 / p) = (s 0 0 * s 1 1 - s 0 1 * s 1 0) / p := by
          ring
        rw [this, hdet, one_div]
      rw [h1]
      exact ((hdiv _ (hs 0 0) ha).mul (hs 1 1)).sub ((hs 0 1).mul (hdiv _ (hs 1 0) hc))
    set t := eU 1 * s with ht
    have hte : ∀ i j, PInt p (t i j) := mat_entries_mul (eU_entries PInt.one) hs
    have htd : t.det = 1 := by rw [ht, Matrix.det_mul, hdet]; simp [eU, Matrix.det_fin_two_of]
    have ht00 : PUnit p (t 0 0) := by
      have e : t 0 0 = s 0 0 + s 1 0 := by
        simp [ht, eU, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
      rw [e]
      by_contra hn
      apply TreeSpec.not_pint_inv_p (p := p)
      have h3 : PInt p (s 1 0 / p) := by
        have : s 1 0 / p = (s 0 0 + s 1 0) / p - s 0 0 / p := by ring
        rw [this]; exact (hdiv _ ((hs 0 0).add (hs 1 0)) hn).sub (hdiv _ (hs 0 0) ha)
      have h4 : (p : ℚ)⁻¹ = (s 1 0 / p) * (s 1 0)⁻¹ := by field_simp [hc.1]
      rw [h4]; exact h3.mul hc.2.2
    obtain ⟨w, hw, hwt⟩ := unit_case t hte htd ht00
    refine ⟨(true, -1) :: w, ?_, ?_⟩
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact PInt.one.neg
      · exact hw x hx
    · simp only [wordQ, if_true]
      rw [← hwt, ht, ← Matrix.mul_assoc]
      have : eU (-1) * eU 1 = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [eU, Matrix.mul_apply, Fin.sum_univ_two]
      rw [this, Matrix.one_mul]

/-- **`SL₂(ℤ_(p))` is approximated by integer words in `T`, `L`.** -/
theorem sl2_word (N : ℕ) (s : M2) (hs : ∀ i j, PInt p (s i j)) (hdet : s.det = 1) :
    ∃ w : List (Bool × ℤ), Cong p N s (wordQ (w.map fun y => (y.1, (y.2 : ℚ)))) := by
  obtain ⟨w, hw, rfl⟩ := sl2_elem s hs hdet
  exact wordQ_approx N w hw

theorem wordQ_det : ∀ w : List (Bool × ℚ), (wordQ w).det = 1
  | [] => by simp [wordQ]
  | (b, x) :: w => by
    simp only [wordQ, Matrix.det_mul, wordQ_det w, mul_one]
    split_ifs <;> simp [eU, eL, Matrix.det_fin_two_of]

/-- **Local orbit theorem (vertex centre).** Let `σ` send the root to the centre `c`. A matrix
`s` of determinant `1` fixing `c` acts on every lattice `X` within distance `N` of `c` exactly
like `σ w σ⁻¹` for an integer word `w` in `T`, `L` — i.e. like a word in the conjugated local
generators of the certificate. -/
theorem local_word (N : ℕ) (σ s : M2) (hσ : σ.det ≠ 0) (hs : s.det = 1)
    (hfix : LEq p (s * σ) σ) :
    ∃ w : List (Bool × ℤ), ∀ X : M2, X.det ≠ 0 →
      (∀ i j, PInt p ((σ⁻¹ * X) i j)) → (∀ i j, PInt p ((p : ℚ) ^ N * (σ⁻¹ * X)⁻¹ i j)) →
      LEq p (s * X) (σ * wordQ (w.map fun y => (y.1, (y.2 : ℚ))) * σ⁻¹ * X) := by
  have hσ1 : σ * σ⁻¹ = 1 := Matrix.mul_nonsing_inv σ (isUnit_iff_ne_zero.mpr hσ)
  have hσ2 : σ⁻¹ * σ = 1 := Matrix.nonsing_inv_mul σ (isUnit_iff_ne_zero.mpr hσ)
  obtain ⟨c, hc, M, hM, hdM, he⟩ := hfix
  -- `t = σ⁻¹ s σ = c M` lies in `SL₂(ℤ_(p))`
  set t := σ⁻¹ * s * σ with htdef
  have ht : t = c • M := by
    rw [htdef, Matrix.mul_assoc, he, Matrix.mul_smul, ← Matrix.mul_assoc, hσ2, Matrix.one_mul]
  have htdet : t.det = 1 := by
    rw [htdef, Matrix.det_mul, Matrix.det_mul, hs, mul_one, ← Matrix.det_mul, hσ2, Matrix.det_one]
  have hcU : PUnit p c := by
    apply PUnit.of_sq
    have : c ^ 2 = (M.det)⁻¹ := by
      have h := htdet; rw [ht, Matrix.det_smul] at h; simp at h
      field_simp [hdM.1]; linear_combination h
    rw [this]; exact hdM.inv
  have hte : ∀ i j, PInt p (t i j) := by
    intro i j; rw [ht, Matrix.smul_apply, smul_eq_mul]; exact hcU.2.1.mul (hM i j)
  -- approximate `t` by a word modulo `p^{N+1}`
  obtain ⟨w, hw⟩ := sl2_word (p := p) (N + 1) t hte htdet
  refine ⟨w, fun X hXd hX hXi => ?_⟩
  set W := wordQ (w.map fun y => (y.1, (y.2 : ℚ))) with hW
  have hWe : ∀ i j, PInt p (W i j) :=
    wordQ_entries _ (by
      intro y hy
      obtain ⟨z, -, rfl⟩ := List.mem_map.mp hy
      exact PInt.intCast _)
  have hWd : PUnit p W.det := by rw [hW, wordQ_det]; exact PUnit.one
  have hcong : ∀ i j, PInt p ((t - W) i j / (p : ℚ) ^ (N + 1)) := hw
  have hXd' : (σ⁻¹ * X).det ≠ 0 := by
    have h0 : σ⁻¹.det * σ.det = 1 := by rw [← Matrix.det_mul, hσ2, Matrix.det_one]
    rw [Matrix.det_mul]
    exact mul_ne_zero (left_ne_zero_of_mul_eq_one h0) hXd
  have h1 := congr_act (p := p) N (σ⁻¹ * X) W t hXd' hX hXi hWe hWd hcong
  -- multiply by `σ` on the left
  have h2 := h1.mul_left σ
  have e1 : σ * (t * (σ⁻¹ * X)) = s * X := by
    rw [htdef]
    simp only [← Matrix.mul_assoc]
    rw [hσ1, Matrix.one_mul, Matrix.mul_assoc s σ σ⁻¹, hσ1, Matrix.mul_one]
  have e2 : σ * (W * (σ⁻¹ * X)) = σ * W * σ⁻¹ * X := by simp only [Matrix.mul_assoc]
  rw [e1, e2] at h2
  exact h2

end MonsterCN.LocalGen
