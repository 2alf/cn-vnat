import MonsterCN.Serre

/-!
# Outside the level, only the root is fixed

At a prime `ℓ`, a lattice class fixed by `T = (1 1; 0 1)` and `L_m = (1 0; m 1)` with `m` an
`ℓ`-adic unit is the class of the root `ℤ_(ℓ)²` (`root_of_fixed`). Hence a group containing
`Γ₀(m)` that fixes a vertex at `ℓ ∤ m` fixes the root there, i.e. lies in `ℚ^× GL₂(ℤ_(ℓ))`.
-/

set_option linter.unusedSectionVars false

namespace MonsterCN.RootFix

open MonsterCN.TreeSpec MonsterCN.Serre

variable {p : ℕ} [hp : Fact p.Prime]

/-- A nonzero element of minimal valuation divides all the others. -/
theorem min_val : ∀ L : List ℚ, (∃ a ∈ L, a ≠ 0) → ∃ c ∈ L, c ≠ 0 ∧ ∀ a ∈ L, PInt p (a / c)
  | [], h => by simp at h
  | a :: L, h => by
    by_cases hL : ∃ b ∈ L, b ≠ 0
    · obtain ⟨c', hc'L, hc'0, hc'⟩ := min_val L hL
      by_cases ha : a = 0
      · refine ⟨c', List.mem_cons_of_mem a hc'L, hc'0, ?_⟩
        intro b hb; rcases List.mem_cons.mp hb with rfl | hb
        · rw [ha, zero_div]; exact PInt.zero
        · exact hc' b hb
      · rcases le_or_gt (val p a) (val p c') with hv | hv
        · refine ⟨a, List.mem_cons_self, ha, ?_⟩
          intro b hb; rcases List.mem_cons.mp hb with rfl | hb
          · rw [div_self ha]; exact PInt.one
          · have h1 := hc' b hb
            have h2 : PInt p (c' / a) := pint_div_of_val hc'0 ha hv
            have : b / a = (b / c') * (c' / a) := by field_simp
            rw [this]; exact h1.mul h2
        · refine ⟨c', List.mem_cons_of_mem a hc'L, hc'0, ?_⟩
          intro b hb; rcases List.mem_cons.mp hb with rfl | hb
          · exact pint_div_of_val ha hc'0 hv.le
          · exact hc' b hb
    · push Not at hL
      obtain ⟨b, hb, hb0⟩ := h
      have ha : a ≠ 0 := by
        rcases List.mem_cons.mp hb with rfl | hb
        · exact hb0
        · exact absurd (hL b hb) hb0
      refine ⟨a, List.mem_cons_self, ha, ?_⟩
      intro b' hb'; rcases List.mem_cons.mp hb' with rfl | hb'
      · rw [div_self ha]; exact PInt.one
      · rw [hL b' hb', zero_div]; exact PInt.zero

def Tm : M2 := !![1, 1; 0, 1]
def Lm (m : ℚ) : M2 := !![1, 0; m, 1]

/-- An invariant span: `g` maps `Lat X` into itself when `g X ≈ X` with `det g = 1`. -/
theorem lat_invariant {g X : M2} (hXd : X.det ≠ 0) (hg : g.det = 1) (h : LEq p (g * X) X) :
    ∀ v ∈ Lat p X, g.mulVec v ∈ Lat p X := by
  have hgX : (g * X).det ≠ 0 := by rw [Matrix.det_mul, hg, one_mul]; exact hXd
  have e : Lat p (g * X) = Lat p X := by
    apply Lat_eq_of_LEq h
    rw [Matrix.det_mul, hg, one_mul, div_self hXd]; exact PUnit.one
  intro v hv
  rw [← e]; exact (Lat_mul_left g X _).mpr ⟨v, hv, rfl⟩

/-- **Only the root is fixed by `T` and `L_m` (`m` a unit).** -/
theorem root_of_fixed (m : ℚ) (hm : PUnit p m) (X : M2) (hXd : X.det ≠ 0)
    (hT : LEq p (Tm * X) X) (hL : LEq p (Lm m * X) X) : LEq p X 1 := by
  have hTd : (Tm : M2).det = 1 := by simp [Tm, Matrix.det_fin_two_of]
  have hLd : (Lm m).det = 1 := by simp [Lm, Matrix.det_fin_two_of]
  have iT := lat_invariant hXd hTd hT
  have iL := lat_invariant hXd hLd hL
  set Λ := Lat p X with hΛ
  -- `(y, 0) ∈ Λ` and `(0, x) ∈ Λ` for `(x, y) ∈ Λ`
  have sub : ∀ a b : Fin 2 → ℚ, a ∈ Λ → b ∈ Λ → a - b ∈ Λ := by
    intro a b ha hb
    obtain ⟨u, hu, rfl⟩ := ha
    obtain ⟨w, hw, rfl⟩ := hb
    refine ⟨u - w, fun i => (hu i).sub (hw i), by rw [Matrix.mulVec_sub]⟩
  have smul : ∀ (c : ℚ) (a : Fin 2 → ℚ), PInt p c → a ∈ Λ → c • a ∈ Λ := by
    intro c a hc ha
    obtain ⟨u, hu, rfl⟩ := ha
    exact ⟨c • u, PV.smul hc hu, by rw [Matrix.mulVec_smul]⟩
  have hx : ∀ v ∈ Λ, ![v 1, 0] ∈ Λ := by
    intro v hv
    have := sub _ _ (iT v hv) hv
    convert this using 1
    ext i; fin_cases i <;> simp [Tm, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.vecHead,
      Matrix.vecTail]
  have hy : ∀ v ∈ Λ, ![0, v 0] ∈ Λ := by
    intro v hv
    have := smul m⁻¹ _ hm.2.2 (sub _ _ (iL v hv) hv)
    convert this using 1
    ext i; fin_cases i <;> simp [Lm, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.vecHead,
      Matrix.vecTail] <;> field_simp [hm.1]
  -- every entry `a` of `X` has `(a, 0) ∈ Λ` and `(0, a) ∈ Λ`
  have col : ∀ j : Fin 2, (fun i => X i j) ∈ Λ := by
    intro j
    refine ⟨Pi.single j 1, ?_, ?_⟩
    · intro k; by_cases hk : k = j
      · subst hk; simpa using PInt.one
      · simp [hk, PInt.zero]
    · ext i; fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have both : ∀ i j : Fin 2, ![X i j, 0] ∈ Λ ∧ ![0, X i j] ∈ Λ := by
    intro i j
    have hc := col j
    fin_cases i
    · have h1 := hy _ hc
      have h2 := hx _ h1
      exact ⟨by simpa using h2, by simpa using h1⟩
    · have h1 := hx _ hc
      have h2 := hy _ h1
      exact ⟨by simpa using h1, by simpa using h2⟩
  -- a generator `c` of the ideal of entries
  obtain ⟨c, hcL, hc0, hcd⟩ := min_val (p := p) [X 0 0, X 0 1, X 1 0, X 1 1] (by
    by_contra hall; push Not at hall
    apply hXd; rw [Matrix.det_fin_two]
    simp at hall; rw [hall.1, hall.2.1, hall.2.2.1, hall.2.2.2]; ring)
  have hent : ∀ i j, PInt p (X i j / c) := by
    intro i j; fin_cases i <;> fin_cases j <;> exact hcd _ (by simp)
  have hcΛ : ![c, 0] ∈ Λ ∧ ![0, c] ∈ Λ := by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcL
    rcases hcL with rfl | rfl | rfl | rfl
    · exact both 0 0
    · exact both 0 1
    · exact both 1 0
    · exact both 1 1
  have heq : Lat p X = Lat p (c • (1 : M2)) := by
    apply le_antisymm
    · rintro _ ⟨u, hu, rfl⟩
      refine ⟨c⁻¹ • X.mulVec u, ?_, ?_⟩
      · intro i
        simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        have : c⁻¹ * (X i 0 * u 0 + X i 1 * u 1) = (X i 0 / c) * u 0 + (X i 1 / c) * u 1 := by
          field_simp
        rw [this]; exact ((hent i 0).mul (hu 0)).add ((hent i 1).mul (hu 1))
      · rw [Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul, mul_inv_cancel₀ hc0, one_smul]
    · rintro _ ⟨u, hu, rfl⟩
      have h1 := smul (u 0) _ (hu 0) hcΛ.1
      have h2 := smul (u 1) _ (hu 1) hcΛ.2
      have := Λ.add_mem h1 h2
      convert this using 1
      ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  have hcd1 : (c • (1 : M2)).det ≠ 0 := by
    rw [Matrix.det_smul]; simp [hc0]
  exact (LEq_of_Lat_eq hXd hcd1 heq).trans (LEq.smul hc0)

end MonsterCN.RootFix
