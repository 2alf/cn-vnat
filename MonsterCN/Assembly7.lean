import MonsterCN.Assembly6

/-!
# Assembly, part 7: from the moonshine group `G_g` to `G' = D G_g D⁻¹`

The classification (`classify_generic`) is stated for `G' ⊇ Γ₀(m)`. The paper obtains `G'` by
conjugating the group `G_g = Γ_g·Γ₀(n)` of a Monster element by `D = diag(h, 1)`. `MHyp n h G`
lists the facts about `G_g` derived in the paper (paper, Proposition 4.1):

* `G` is a group of rational matrices of positive determinant;
* `Γ₀(n|h) ⊆ G` up to scalars (`G0nh`);
* `G` is a finite union of cosets of `Γ₀(n|h)` (finiteness);
* `Stab_G(∞)` consists of translations by `(1/h)ℤ`;
* `G ∩ PSL₂(ℤ) ⊆ Γ₀(n)` (for scalar multiples of determinant-one integer matrices).

`ghyp_of` proves that these give every hypothesis of `GHyp (n/h) h` for `conjD h G = D G D⁻¹`;
in particular width one at `∞` and `G' ∩ Stab(D L₁) ⊆ Γ₀(m)·scalars` are now theorems.
-/

set_option linter.unusedSectionVars false

namespace MonsterCN.Assembly

open MonsterCN.Tree MonsterCN.TreeSpec MonsterCN.Classify

/-- `Γ₀(n|h)` up to nonzero scalars: `c • (a, b/h; n c', d)` with `ad − (n/h) b c' = 1`. -/
def G0nh (n h : ℕ) : Set M2 :=
  {g | ∃ c : ℚ, c ≠ 0 ∧ ∃ a b c' d : ℤ, a * d - ((n / h : ℕ) : ℤ) * b * c' = 1 ∧
    g = c • !![(a : ℚ), b / h; n * c', d]}

/-- **The derived facts about the moonshine group `G_g`** (paper, steps 3–6). -/
structure MHyp (n h : ℕ) (G : Set M2) : Prop where
  det_pos : ∀ g ∈ G, 0 < g.det
  mul : ∀ a ∈ G, ∀ b ∈ G, a * b ∈ G
  inv : ∀ a ∈ G, a⁻¹ ∈ G
  gamma0 : G0nh n h ⊆ G
  fin : ∃ reps : List M2, (∀ r ∈ reps, r ∈ G) ∧ ∀ g ∈ G, ∃ r ∈ reps, ∃ γ ∈ G0nh n h, g = r * γ
  trans : ∀ x : ℚ, !![1, x; 0, 1] ∈ G → ∃ z : ℤ, x = z / h
  sl2 : ∀ g ∈ G, ∀ c : ℚ, c ≠ 0 → ∀ U : M2, (∀ i j, ∃ z : ℤ, U i j = z) → U.det = 1 →
    g = c • U → ∃ z : ℤ, U 1 0 = z ∧ (n : ℤ) ∣ z

/-- `D G D⁻¹`, `D = diag(h, 1)`. -/
def conjD (h : ℕ) (G : Set M2) : Set M2 := {g | (Dh h)⁻¹ * g * Dh h ∈ G}

section Conj

variable {h : ℕ}

def Di (h : ℕ) : M2 := !![(h : ℚ)⁻¹, 0; 0, 1]

theorem Di_mul_D (hh : 0 < h) : Di h * Dh h = 1 := by
  have : (h : ℚ) ≠ 0 := by exact_mod_cast hh.ne'
  ext i j; fin_cases i <;> fin_cases j <;> simp [Di, Dh, this]

theorem D_mul_Di (hh : 0 < h) : Dh h * Di h = 1 := by
  have : (h : ℚ) ≠ 0 := by exact_mod_cast hh.ne'
  ext i j; fin_cases i <;> fin_cases j <;> simp [Di, Dh, this]

theorem Dinv (hh : 0 < h) : (Dh h)⁻¹ = Di h := Matrix.inv_eq_left_inv (Di_mul_D hh)

theorem conj_down (hh : 0 < h) (M : M2) :
    Di h * M * Dh h = !![M 0 0, M 0 1 / h; M 1 0 * h, M 1 1] := by
  have : (h : ℚ) ≠ 0 := by exact_mod_cast hh.ne'
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Di, Dh, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct] <;> field_simp

theorem conj_up (hh : 0 < h) (M : M2) :
    Dh h * M * Di h = !![M 0 0, M 0 1 * h; M 1 0 / h, M 1 1] := by
  have : (h : ℚ) ≠ 0 := by exact_mod_cast hh.ne'
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Di, Dh, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct] <;> field_simp

theorem conj_det (hh : 0 < h) (M : M2) : (Di h * M * Dh h).det = M.det := by
  rw [Matrix.det_mul, Matrix.det_mul, mul_comm, ← mul_assoc, ← Matrix.det_mul, D_mul_Di hh,
    Matrix.det_one, one_mul]

theorem conj_up_det (hh : 0 < h) (M : M2) : (Dh h * M * Di h).det = M.det := by
  rw [Matrix.det_mul, Matrix.det_mul, mul_comm, ← mul_assoc, ← Matrix.det_mul, Di_mul_D hh,
    Matrix.det_one, one_mul]

theorem cD_mul (hh : 0 < h) (A B : M2) :
    Di h * (A * B) * Dh h = (Di h * A * Dh h) * (Di h * B * Dh h) := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (Dh h) (Di h), D_mul_Di hh, Matrix.one_mul]

theorem cD_inv (hh : 0 < h) (A : M2) : Di h * A⁻¹ * Dh h = (Di h * A * Dh h)⁻¹ := by
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← Dinv hh,
    Matrix.nonsing_inv_nonsing_inv _ (by
      rw [Dh, Matrix.det_fin_two_of]; simp only [mul_one, mul_zero, sub_zero]
      exact isUnit_iff_ne_zero.mpr (by exact_mod_cast hh.ne')), Matrix.mul_assoc]

end Conj

/-- **The derived facts about `G_g` give every hypothesis of the classification for
`G' = D G_g D⁻¹`.** -/
theorem ghyp_of {n h : ℕ} (hn : 0 < n) (hh : 0 < h) (hhn : h ∣ n) {G : Set M2}
    (H : MHyp n h G) : GHyp (n / h) h (conjD h G) := by
  have hq : (h : ℚ) ≠ 0 := by exact_mod_cast hh.ne'
  obtain ⟨m, rfl⟩ := hhn
  have hmh : h * m / h = m := Nat.mul_div_cancel_left m hh
  rw [hmh]
  have mem : ∀ g, g ∈ conjD h G ↔ Di h * g * Dh h ∈ G := fun g => by
    simp only [conjD, Dinv hh, Set.mem_setOf_eq]
  have back : ∀ g, Dh h * (Di h * g * Dh h) * Di h = g := fun g => by
    simp only [← Matrix.mul_assoc]
    rw [D_mul_Di hh, Matrix.one_mul, Matrix.mul_assoc, D_mul_Di hh, Matrix.mul_one]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- determinant
    intro g hg
    rw [mem] at hg
    have := H.det_pos _ hg
    rwa [conj_det hh] at this
  · intro a ha b hb
    rw [mem] at ha hb ⊢
    rw [cD_mul hh]; exact H.mul _ ha _ hb
  · intro a ha
    rw [mem] at ha ⊢
    rw [cD_inv hh]; exact H.inv _ ha
  · -- `Γ₀(m) ⊆ G'`
    rintro g ⟨c, hc, γ, hint, hdet, ⟨z, hz, k, hk⟩, rfl⟩
    rw [mem]
    apply H.gamma0
    obtain ⟨a, ha⟩ := hint 0 0
    obtain ⟨b, hb⟩ := hint 0 1
    obtain ⟨d, hd⟩ := hint 1 1
    refine ⟨c, hc, a, b, k, d, ?_, ?_⟩
    · have hdet' := hdet
      rw [Matrix.det_fin_two, ha, hb, hd, hz, hk] at hdet'
      push_cast at hdet'
      rw [hmh]
      have : ((a * d - (m : ℤ) * b * k : ℤ) : ℚ) = 1 := by push_cast; linarith
      exact_mod_cast this
    · rw [Matrix.mul_smul, Matrix.smul_mul, conj_down hh]
      congr 1
      ext i j; fin_cases i <;> fin_cases j <;> simp [ha, hb, hd, hz, hk] <;> push_cast <;> ring
  · -- finiteness
    obtain ⟨reps, hrG, hrep⟩ := H.fin
    refine ⟨reps.map fun r => Dh h * r * Di h, ?_, ?_⟩
    · intro r' hr'
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
      rw [mem]
      have e : Di h * (Dh h * r * Di h) * Dh h = r := by
        simp only [← Matrix.mul_assoc]
        rw [Di_mul_D hh, Matrix.one_mul, Matrix.mul_assoc, Di_mul_D hh, Matrix.mul_one]
      rw [e]; exact hrG r hr
    · intro g hg
      rw [mem] at hg
      obtain ⟨r, hr, γ, hγ, he⟩ := hrep _ hg
      refine ⟨Dh h * r * Di h, List.mem_map.mpr ⟨r, hr, rfl⟩, Dh h * γ * Di h, ?_, ?_⟩
      · obtain ⟨c, hc, a, b, k, d, hdet, rfl⟩ := hγ
        rw [hmh] at hdet
        refine ⟨c, hc, !![(a : ℚ), b; (m * k : ℤ), d], ?_, ?_, ⟨m * k, by simp, dvd_mul_right _ _⟩, ?_⟩
        · intro i j; fin_cases i <;> fin_cases j
          · exact ⟨a, by simp⟩
          · exact ⟨b, by simp⟩
          · exact ⟨m * k, by simp⟩
          · exact ⟨d, by simp⟩
        · rw [Matrix.det_fin_two_of]
          have : ((a * d - (m : ℤ) * b * k : ℤ) : ℚ) = 1 := by rw [hdet]; norm_num
          push_cast at this ⊢; linarith
        · rw [Matrix.mul_smul, Matrix.smul_mul, conj_up hh]
          congr 1
          ext i j; fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> push_cast <;> ring
      · rw [← back g, he]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (Di h) (Dh h), Di_mul_D hh, Matrix.one_mul]
  · -- width one
    intro x hx
    rw [mem] at hx
    have e : Di h * !![1, x; 0, 1] * Dh h = !![1, x / h; 0, 1] := by
      rw [conj_down hh]; ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [e] at hx
    obtain ⟨z, hz⟩ := H.trans _ hx
    exact ⟨z, by field_simp at hz; linarith⟩
  · -- `G' ∩ Stab(D L₁) ⊆ Γ₀(m)·scalars`
    rintro g hg ⟨c, hc, U, hU, hUd, he⟩
    rw [mem] at hg
    have hg0 : Di h * g * Dh h = c • U := by
      rw [Matrix.mul_assoc, he, Matrix.mul_smul, ← Matrix.mul_assoc, Di_mul_D hh, Matrix.one_mul]
    obtain ⟨z, hz, k, hk⟩ := H.sl2 _ hg c hc U hU hUd hg0
    obtain ⟨a, ha⟩ := hU 0 0
    obtain ⟨b, hb⟩ := hU 0 1
    obtain ⟨d, hd⟩ := hU 1 1
    refine ⟨c, hc, Dh h * U * Di h, ?_, by rw [conj_up_det hh]; exact hUd,
      ⟨m * k, by rw [conj_up hh, hz, hk]; simp; field_simp, dvd_mul_right _ _⟩, ?_⟩
    · intro i j
      rw [conj_up hh]
      fin_cases i <;> fin_cases j
      · exact ⟨a, by simp [ha]⟩
      · exact ⟨b * h, by simp [hb]⟩
      · exact ⟨m * k, by simp [hz, hk]; field_simp⟩
      · exact ⟨d, by simp [hd]⟩
    · rw [← back g, hg0, Matrix.mul_smul, Matrix.smul_mul]

end MonsterCN.Assembly
