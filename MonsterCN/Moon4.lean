import MonsterCN.Moon3

/-!
# Moonshine group, part 4: finiteness and `MHyp`

**`fin_of`**: `G_g` is a finite union of cosets `r·Γ₀(n|h)`. Proof (no analytic input beyond
`qexp` and `ems_w`): the stabiliser of `∞` in `G_g` lies in `Γ₀(n|h)·ℚˣ` (`up_mem`); `Γ(nh)`
is transitive on primitive vectors with given residues (`gamma_trans`), so `G_g·∞` meets finitely
many `Γ(nh)`-classes; and each double coset `Γ(nh)·g₂·Γ₀(n|h)` is a finite union of left cosets
(`conj_G0nh`).

**`mhyp_of_inputs`**: every field of `MHyp n h (Gg f h)` from the cited inputs `Inputs`.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

noncomputable section

namespace MonsterCN.Moon

open Complex Filter Topology MonsterCN.TreeSpec MonsterCN.Assembly

variable {n h : ℕ} {t : ℤ} {f : ℂ → ℂ} {Ztw : ℤ → ℤ → ℂ → ℂ}

/-- Reduction of an integer matrix mod `M`. -/
def resM (M : ℕ) (A : ZM) : Matrix (Fin 2) (Fin 2) (ZMod M) := (Int.castRingHom (ZMod M)).mapMatrix A

theorem resM_mul (M : ℕ) (A B : ZM) : resM M (A * B) = resM M A * resM M B := map_mul _ _ _

theorem cong_one_iff (M : ℕ) (A : ZM) : (∀ i j, (M : ℤ) ∣ (A - 1) i j) ↔ resM M A = 1 := by
  constructor
  · intro hA; ext i j
    have := (ZMod.intCast_eq_intCast_iff_dvd_sub ((1 : ZM) i j) (A i j) M).mpr
      (by have := hA i j; rwa [Matrix.sub_apply] at this)
    simp only [resM, RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast]
    rw [← this]; fin_cases i <;> fin_cases j <;> simp
  · intro hA i j
    rw [Matrix.sub_apply, ← ZMod.intCast_eq_intCast_iff_dvd_sub]
    have := congrFun (congrFun hA i) j
    simp only [resM, RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast] at this
    rw [this]; fin_cases i <;> fin_cases j <;> simp

/-- **Finiteness of `[G_g : Γ₀(n|h)]`.** -/
theorem fin_of (I : Inputs n h t f Ztw) :
    ∃ reps : List M2, (∀ r ∈ reps, r ∈ Gg f h) ∧
      ∀ g ∈ Gg f h, ∃ r ∈ reps, ∃ γ ∈ G0nh n h, g = r * γ := by
  classical
  have hN : 0 < n * h := Nat.mul_pos I.n_pos I.h_pos
  haveI : NeZero (n * h) := ⟨hN.ne'⟩
  -- primitive first columns
  have hpv : ∀ g : M2, ∃ l : ℚ, ∃ a c : ℤ, (g 0 0 ≠ 0 ∨ g 1 0 ≠ 0) →
      l ≠ 0 ∧ IsCoprime a c ∧ g 0 0 = l * a ∧ g 1 0 = l * c := by
    intro g
    by_cases hg : g 0 0 ≠ 0 ∨ g 1 0 ≠ 0
    · obtain ⟨l, hl, a, c, hac, h1, h2⟩ := prim_vec _ _ hg
      exact ⟨l, a, c, fun _ => ⟨hl, hac, h1, h2⟩⟩
    · exact ⟨1, 0, 0, fun h' => absurd h' hg⟩
  choose lam pa pc hpv using hpv
  have hcol : ∀ g ∈ Gg f h, g 0 0 ≠ 0 ∨ g 1 0 ≠ 0 := by
    intro g hg; by_contra hc; push_neg at hc
    have := hg.1; rw [Matrix.det_fin_two, hc.1, hc.2] at this; simp at this
  -- one representative per residue class of the primitive first column
  have hrep : ∀ k : ZMod (n * h) × ZMod (n * h), ∃ r : M2, r ∈ Gg f h ∧
      ((∃ g ∈ Gg f h, ((pa g : ZMod (n * h)), (pc g : ZMod (n * h))) = k) →
        ((pa r : ZMod (n * h)), (pc r : ZMod (n * h))) = k) := by
    intro k
    by_cases hk : ∃ g ∈ Gg f h, ((pa g : ZMod (n * h)), (pc g : ZMod (n * h))) = k
    · obtain ⟨g, hg, hgk⟩ := hk; exact ⟨g, hg, fun _ => hgk⟩
    · exact ⟨1, Gg_one, fun h' => absurd h' hk⟩
  choose rep hrepG hrepk using hrep
  have hM : ∀ k, ∃ M : ℕ, 0 < M ∧ ∀ η : ZM, η.det = 1 → (∀ i j, (M : ℤ) ∣ (η - 1) i j) →
      (rep k)⁻¹ * zq η * rep k ∈ G0nh n h :=
    fun k => conj_G0nh I.n_pos I.h_pos I.h_dvd _ (hrepG k).1.ne'
  choose Mk hMpos hMk using hM
  set M : ℕ := ∏ k, Mk k
  have hMpos' : 0 < M := Finset.prod_pos fun k _ => hMpos k
  haveI : NeZero M := ⟨hMpos'.ne'⟩
  -- one element of `Γ(nh)` per residue class mod `M`
  have hrho : ∀ r : Matrix (Fin 2) (Fin 2) (ZMod M), ∃ ρ : ZM,
      (ρ.det = 1 ∧ ∀ i j, ((n * h : ℕ) : ℤ) ∣ (ρ - 1) i j) ∧
      ((∃ ε : ZM, (ε.det = 1 ∧ ∀ i j, ((n * h : ℕ) : ℤ) ∣ (ε - 1) i j) ∧ resM M ε = r) →
        resM M ρ = r) := by
    intro r
    by_cases hr : ∃ ε : ZM, (ε.det = 1 ∧ ∀ i j, ((n * h : ℕ) : ℤ) ∣ (ε - 1) i j) ∧ resM M ε = r
    · obtain ⟨ε, hε, her⟩ := hr; exact ⟨ε, hε, fun _ => her⟩
    · exact ⟨1, ⟨by simp, fun i j => by simp⟩, fun h' => absurd h' hr⟩
  choose rho hrhoG hrhor using hrho
  have hGN : ∀ ρ : ZM, (ρ.det = 1 ∧ ∀ i j, ((n * h : ℕ) : ℤ) ∣ (ρ - 1) i j) → zq ρ ∈ Gg f h := by
    rintro ρ ⟨hd, hc⟩
    exact gam_nh I ρ hd (by have := hc 1 0; simpa using this)
  set F : (ZMod (n * h) × ZMod (n * h)) × Matrix (Fin 2) (Fin 2) (ZMod M) → M2 :=
    fun p => zq (rho p.2) * rep p.1
  refine ⟨(Finset.univ.image F).toList, ?_, ?_⟩
  · intro r hr
    rw [Finset.mem_toList, Finset.mem_image] at hr
    obtain ⟨p, -, rfl⟩ := hr
    exact Gg_mul I.h_pos (hGN _ (hrhoG _)) (hrepG _)
  intro g hg
  set k := ((pa g : ZMod (n * h)), (pc g : ZMod (n * h)))
  have hk2 := hrepk k ⟨g, hg, rfl⟩
  set g2 := rep k
  have hg2 := hrepG k
  have hu2 : IsUnit g2.det := isUnit_iff_ne_zero.mpr hg2.1.ne'
  obtain ⟨hl1, hc1, h1a, h1c⟩ := hpv g (hcol g hg)
  obtain ⟨hl2, hc2, h2a, h2c⟩ := hpv g2 (hcol g2 hg2)
  have hka : ((n * h : ℕ) : ℤ) ∣ pa g - pa g2 :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (congrArg Prod.fst hk2)
  have hkc : ((n * h : ℕ) : ℤ) ∣ pc g - pc g2 :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (congrArg Prod.snd hk2)
  obtain ⟨ε, hεd, hεc, hε0, hε1⟩ := gamma_trans (n * h) hc1 hc2 hka hkc
  have hε0Q : (ε 0 0 : ℚ) * pa g + ε 0 1 * pc g = pa g2 := by exact_mod_cast hε0
  have hε1Q : (ε 1 0 : ℚ) * pa g + ε 1 1 * pc g = pc g2 := by exact_mod_cast hε1
  have hεG : zq ε ∈ Gg f h := hGN ε ⟨hεd, hεc⟩
  set β := g2⁻¹ * zq ε * g
  have hv0 : (zq ε * g) 0 0 = lam g / lam g2 * g2 0 0 := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two, zq_apply]
    rw [h1a, h1c, h2a, show lam g / lam g2 * (lam g2 * (pa g2 : ℚ)) = lam g * pa g2 by field_simp]
    linear_combination (lam g) * hε0Q
  have hv1 : (zq ε * g) 1 0 = lam g / lam g2 * g2 1 0 := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two, zq_apply]
    rw [h1a, h1c, h2c, show lam g / lam g2 * (lam g2 * (pc g2 : ℚ)) = lam g * pc g2 by field_simp]
    linear_combination (lam g) * hε1Q
  have h10 : β 1 0 = 0 := by
    have e : β 1 0 = lam g / lam g2 * (g2⁻¹ * g2) 1 0 := by
      simp only [β, Matrix.mul_assoc]
      rw [Matrix.mul_apply, Fin.sum_univ_two, hv0, hv1, Matrix.mul_apply, Fin.sum_univ_two]
      ring
    rw [e, Matrix.nonsing_inv_mul _ hu2]; simp
  have hβG : β ∈ Gg f h := Gg_mul I.h_pos (Gg_mul I.h_pos (Gg_inv I.h_pos hg2) hεG) hg
  have hβ0 : β ∈ G0nh n h := up_mem I hβG h10
  -- `ε' = ε⁻¹`
  set ε' := Matrix.adjugate ε
  have hε'd : ε'.det = 1 := by simp [ε', Matrix.det_adjugate, hεd]
  have hε'c : ∀ i j, ((n * h : ℕ) : ℤ) ∣ (ε' - 1) i j := by
    rw [cong_one_iff] at hεc ⊢
    simp only [resM] at hεc ⊢
    rw [RingHom.map_adjugate, hεc, Matrix.adjugate_one]
  have hε'ε : zq ε' * zq ε = 1 := by
    rw [← zq_mul, Matrix.adjugate_mul, hεd, one_smul, zq_one]
  have hg_eq : g = zq ε' * g2 * β := by
    rw [Matrix.mul_assoc (zq ε'), show g2 * β = zq ε * g by
      simp only [β, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu2, Matrix.one_mul],
      ← Matrix.mul_assoc, hε'ε, Matrix.one_mul]
  -- choose the representative of `ε'` mod `M`
  set r := resM M ε'
  have hρr : resM M (rho r) = r := hrhor r ⟨ε', ⟨hε'd, hε'c⟩, rfl⟩
  obtain ⟨hρd, -⟩ := hrhoG r
  set η := Matrix.adjugate (rho r) * ε'
  have hηd : η.det = 1 := by simp [η, Matrix.det_mul, Matrix.det_adjugate, hρd, hε'd]
  have hηM : ∀ i j, (M : ℤ) ∣ (η - 1) i j := by
    rw [cong_one_iff]
    simp only [η, resM_mul]
    rw [show resM M (Matrix.adjugate (rho r)) = Matrix.adjugate (resM M (rho r)) from
      (RingHom.map_adjugate _ _), hρr, Matrix.adjugate_mul]
    simp only [r, resM, ← RingHom.map_det, hε'd, map_one, one_smul]
  have hηk : ∀ i j, (Mk k : ℤ) ∣ (η - 1) i j := fun i j =>
    (Int.natCast_dvd_natCast.mpr (Finset.dvd_prod_of_mem Mk (Finset.mem_univ k))).trans (hηM i j)
  have hconj := hMk k η hηd hηk
  have hε'ρ : ε' = rho r * η := by
    simp only [η, ← Matrix.mul_assoc, Matrix.mul_adjugate, hρd, one_smul, Matrix.one_mul]
  refine ⟨zq (rho r) * g2, ?_, g2⁻¹ * zq η * g2 * β, G0nh_mul I.h_pos I.h_dvd hconj hβ0, ?_⟩
  · rw [Finset.mem_toList, Finset.mem_image]
    exact ⟨(k, r), Finset.mem_univ _, rfl⟩
  · rw [hg_eq, hε'ρ, zq_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc g2 g2⁻¹, Matrix.mul_nonsing_inv _ hu2, Matrix.one_mul]

/-- **`MHyp` from the cited moonshine-module inputs.** -/
theorem mhyp_of_inputs (I : Inputs n h t f Ztw) : MHyp n h (Gg f h) where
  det_pos := fun _ hg => hg.1
  mul := fun _ ha _ hb => Gg_mul I.h_pos ha hb
  inv := fun _ ha => Gg_inv I.h_pos ha
  gamma0 := G0nh_sub I
  fin := fin_of I
  trans := trans_of I
  sl2 := fun g hg c hc U hU hUd he => sl2_of I g hg c hc U hU hUd he

end MonsterCN.Moon
