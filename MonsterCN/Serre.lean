import MonsterCN.LocalGen

/-!
# Serre's fixed-point theorem for finite orbits, via sums of lattices

A group of matrices with a finite orbit of lattice classes in `ℚ²` (over `ℤ_(p)`) fixes a vertex or
an edge of the Bruhat–Tits tree. Proof without trees: normalise the orbit representatives so that
`v_p(det) ∈ {0, 1}`; the sum `Z` of all of them is fixed by the elements of even determinant
valuation, and the elements of odd valuation exchange `Z` with
`W = Σ_{odd} L + p Σ_{even} L`, where `p Z ⊆ W ⊆ Z`.
-/

set_option linter.unusedSectionVars false

namespace MonsterCN.Serre

open MonsterCN.Tree MonsterCN.TreeSpec

variable {p : ℕ} [hp : Fact p.Prime]

/-! ## `p`-adic valuation of a nonzero rational (via `PUnit`) -/

theorem exists_val {q : ℚ} (hq : q ≠ 0) : ∃ t : ℤ, PUnit p (q / (p : ℚ) ^ t) := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hnum : q.num ≠ 0 := Rat.num_ne_zero.mpr hq
  obtain ⟨s, u, hs, hu0, hpu, hn, -⟩ := int_form (p := p) q.num hnum
  have hden : (q.den : ℤ) ≠ 0 := by exact_mod_cast q.den_nz
  obtain ⟨s', u', hs', hu0', hpu', hd, -⟩ := int_form (p := p) (q.den : ℤ) hden
  refine ⟨(vpI p q.num : ℤ) - vpI p (q.den : ℤ), ?_⟩
  have hu' : (u' : ℚ) ≠ 0 := by exact_mod_cast hu0'.ne'
  have : q / (p : ℚ) ^ ((vpI p q.num : ℤ) - vpI p (q.den : ℤ)) =
      ((s * u : ℤ) : ℚ) * ((s' * u' : ℤ) : ℚ)⁻¹ := by
    nth_rewrite 1 [← Rat.num_div_den q]
    rw [zpow_sub₀ hp0, zpow_natCast, zpow_natCast]
    have e1 : (q.num : ℚ) = s * ((p : ℚ) ^ vpI p q.num * u) := by exact_mod_cast hn
    have e2 : ((q.den : ℤ) : ℚ) = s' * ((p : ℚ) ^ vpI p (q.den : ℤ) * u') := by exact_mod_cast hd
    have e2' : (q.den : ℚ) = s' * ((p : ℚ) ^ vpI p (q.den : ℤ) * u') := by
      rw [← e2]; push_cast; ring
    rw [e1, e2']
    rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl <;> push_cast <;> field_simp <;> ring
  rw [this]
  have hsu : ¬ (p : ℤ) ∣ s * u := by
    rcases hs with rfl | rfl
    · simpa using hpu
    · intro h; apply hpu; simpa using h.neg_right
  have hsu' : ¬ (p : ℤ) ∣ s' * u' := by
    rcases hs' with rfl | rfl
    · simpa using hpu'
    · intro h; apply hpu'; simpa using h.neg_right
  exact (RaySpec.punit_int hsu).mul (RaySpec.punit_int hsu').inv

theorem val_unique {q : ℚ} {s t : ℤ} (hs : PUnit p (q / (p : ℚ) ^ s))
    (ht : PUnit p (q / (p : ℚ) ^ t)) : s = t := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hq : q ≠ 0 := by intro h; apply hs.1; rw [h, zero_div]
  have : (p : ℚ) ^ (t - s) = (q / (p : ℚ) ^ s) * (q / (p : ℚ) ^ t)⁻¹ := by
    rw [zpow_sub₀ hp0]; field_simp
  have h := zpow_punit (p := p) (n := t - s) (by rw [this]; exact hs.mul ht.inv)
  omega

/-- The `p`-adic valuation of a rational (`0 ↦ 0`). -/
noncomputable def val (p : ℕ) [Fact p.Prime] (q : ℚ) : ℤ :=
  if h : q = 0 then 0 else Classical.choose (exists_val (p := p) h)

theorem val_spec {q : ℚ} (hq : q ≠ 0) : PUnit p (q / (p : ℚ) ^ val p q) := by
  unfold val; rw [dif_neg hq]; exact Classical.choose_spec (exists_val hq)

theorem val_eq {q : ℚ} {t : ℤ} (ht : PUnit p (q / (p : ℚ) ^ t)) : val p q = t := by
  have hq : q ≠ 0 := by intro h; apply ht.1; rw [h, zero_div]
  exact val_unique (val_spec hq) ht

theorem val_mul {q r : ℚ} (hq : q ≠ 0) (hr : r ≠ 0) : val p (q * r) = val p q + val p r := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  apply val_eq
  have : q * r / (p : ℚ) ^ (val p q + val p r) =
      (q / (p : ℚ) ^ val p q) * (r / (p : ℚ) ^ val p r) := by
    rw [zpow_add₀ hp0]; field_simp
  rw [this]; exact (val_spec hq).mul (val_spec hr)

theorem val_unit {q : ℚ} (h : PUnit p q) : val p q = 0 := val_eq (by simpa using h)

theorem val_zpow (t : ℤ) : val p ((p : ℚ) ^ t) = t := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  apply val_eq; rw [div_self (zpow_ne_zero _ hp0)]; exact PUnit.one

/-! ## Lattices as `ℤ_(p)`-spans -/

/-- `p`-integral vectors. -/
def PV (p : ℕ) : Set (Fin 2 → ℚ) := {u | ∀ i, PInt p (u i)}

theorem PV.add {u v : Fin 2 → ℚ} (hu : u ∈ PV p) (hv : v ∈ PV p) : u + v ∈ PV p :=
  fun i => (hu i).add (hv i)

theorem PV.zero : (0 : Fin 2 → ℚ) ∈ PV p := fun _ => PInt.zero

theorem PV.smul {u : Fin 2 → ℚ} {c : ℚ} (hc : PInt p c) (hu : u ∈ PV p) : c • u ∈ PV p :=
  fun i => hc.mul (hu i)

theorem PV.mulVec {M : M2} (hM : ∀ i j, PInt p (M i j)) {u : Fin 2 → ℚ} (hu : u ∈ PV p) :
    M.mulVec u ∈ PV p := by
  intro i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  exact ((hM i 0).mul (hu 0)).add ((hM i 1).mul (hu 1))

/-- The `ℤ_(p)`-lattice spanned by the columns of `X`. -/
def Lat (p : ℕ) [Fact p.Prime] (X : M2) : AddSubmonoid (Fin 2 → ℚ) where
  carrier := X.mulVec '' PV p
  add_mem' := by
    rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
    exact ⟨u + v, PV.add hu hv, Matrix.mulVec_add _ _ _⟩
  zero_mem' := ⟨0, PV.zero, Matrix.mulVec_zero _⟩

theorem mem_Lat {X : M2} {v : Fin 2 → ℚ} : v ∈ Lat p X ↔ ∃ u ∈ PV p, X.mulVec u = v :=
  Iff.rfl

/-- The `ℤ_(p)`-multiples of a vector. -/
def Line (p : ℕ) [Fact p.Prime] (v : Fin 2 → ℚ) : AddSubmonoid (Fin 2 → ℚ) where
  carrier := {w | ∃ c : ℚ, PInt p c ∧ w = c • v}
  add_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, ha.add hb, (add_smul _ _ _).symm⟩
  zero_mem' := ⟨0, PInt.zero, (zero_smul _ _).symm⟩

theorem inv_entries {M : M2} (hM : ∀ i j, PInt p (M i j)) (hd : PUnit p M.det) :
    ∀ i j, PInt p (M⁻¹ i j) := by
  intro i j
  rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, Matrix.adjugate_fin_two]
  fin_cases i <;> fin_cases j <;> simp only [smul_eq_mul] <;>
    first | exact hd.2.2.mul (hM _ _) | exact hd.2.2.mul (hM _ _).neg |
      (simp; first | exact hd.2.2.mul (hM _ _) | exact hd.2.2.mul (hM _ _).neg)

theorem Lat_mul_le {X M : M2} (hM : ∀ i j, PInt p (M i j)) : Lat p (X * M) ≤ Lat p X := by
  rintro _ ⟨u, hu, rfl⟩
  exact ⟨M.mulVec u, PV.mulVec hM hu, by rw [Matrix.mulVec_mulVec]⟩

theorem Lat_mul_eq {X M : M2} (hM : ∀ i j, PInt p (M i j)) (hd : PUnit p M.det) :
    Lat p (X * M) = Lat p X := by
  apply le_antisymm (Lat_mul_le hM)
  have h1 : X * M * M⁻¹ = X := by
    rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hd.1), Matrix.mul_one]
  calc Lat p X = Lat p (X * M * M⁻¹) := by rw [h1]
    _ ≤ Lat p (X * M) := Lat_mul_le (inv_entries hM hd)

theorem Lat_smul_unit {X : M2} {c : ℚ} (hc : PUnit p c) : Lat p (c • X) = Lat p X := by
  have : c • X = X * (c • (1 : M2)) := by rw [Matrix.mul_smul, Matrix.mul_one]
  rw [this]
  apply Lat_mul_eq
  · intro i j
    rw [Matrix.smul_apply, smul_eq_mul]; exact hc.2.1.mul (one_entries i j)
  · rw [Matrix.det_smul, Matrix.det_one, mul_one]
    simp only [Fintype.card_fin]
    rw [sq]; exact hc.mul hc

theorem Lat_mul_left (g X : M2) (v : Fin 2 → ℚ) :
    v ∈ Lat p (g * X) ↔ ∃ w ∈ Lat p X, g.mulVec w = v := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨X.mulVec u, ⟨u, hu, rfl⟩, by rw [Matrix.mulVec_mulVec]⟩
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨u, hu, by rw [Matrix.mulVec_mulVec]⟩

/-- Equal spans give homothetic lattices. -/
theorem LEq_of_Lat_eq {X Y : M2} (hX : X.det ≠ 0) (hY : Y.det ≠ 0) (h : Lat p X = Lat p Y) :
    LEq p X Y := by
  -- columns of `X` lie in `Lat Y`, so `X = Y M` with `M` integral, and conversely
  have col : ∀ (A B : M2), B.det ≠ 0 → Lat p A ≤ Lat p B → ∀ i j, PInt p ((B⁻¹ * A) i j) := by
    intro A B hB hle i j
    have hmem : A.mulVec (Pi.single j 1) ∈ Lat p B := hle ⟨Pi.single j 1, by
      intro k; by_cases hk : k = j
      · subst hk; simpa using PInt.one
      · simp [hk, PInt.zero], rfl⟩
    obtain ⟨u, hu, hBu⟩ := hmem
    have : (B⁻¹ * A) i j = u i := by
      have h1 : B⁻¹.mulVec (A.mulVec (Pi.single j 1)) = u := by
        rw [← hBu, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hB),
          Matrix.one_mulVec]
      rw [← h1, Matrix.mulVec_mulVec]
      fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [this]; exact hu i
  set M := Y⁻¹ * X with hMdef
  set M' := X⁻¹ * Y with hM'def
  have hM := col X Y hY (le_of_eq h)
  have hM' := col Y X hX (le_of_eq h.symm)
  have hMM : M * M' = 1 := by
    rw [hMdef, hM'def, Matrix.mul_assoc, ← Matrix.mul_assoc X,
      Matrix.mul_nonsing_inv X (isUnit_iff_ne_zero.mpr hX), Matrix.one_mul,
      Matrix.nonsing_inv_mul Y (isUnit_iff_ne_zero.mpr hY)]
  have hdet : M.det * M'.det = 1 := by rw [← Matrix.det_mul, hMM, Matrix.det_one]
  have hdM : PUnit p M.det := by
    refine ⟨left_ne_zero_of_mul_eq_one hdet, ?_, ?_⟩
    · rw [Matrix.det_fin_two]
      exact ((hM 0 0).mul (hM 1 1)).sub ((hM 0 1).mul (hM 1 0))
    · rw [(eq_inv_of_mul_eq_one_right hdet).symm, Matrix.det_fin_two]
      exact ((hM' 0 0).mul (hM' 1 1)).sub ((hM' 0 1).mul (hM' 1 0))
  refine ⟨1, one_ne_zero, M, hM, hdM, ?_⟩
  rw [one_smul, hMdef, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv Y (isUnit_iff_ne_zero.mpr hY),
    Matrix.one_mul]

/-- Homothetic lattices with unit determinant ratio have equal spans. -/
theorem Lat_eq_of_LEq {X Y : M2} (h : LEq p X Y) (hu : PUnit p (X.det / Y.det)) :
    Lat p X = Lat p Y := by
  obtain ⟨c, hc, M, hM, hdM, rfl⟩ := h
  have hY : Y.det ≠ 0 := by
    intro h0; apply hu.1; rw [h0, div_zero]
  have hc2 : PUnit p (c ^ 2) := by
    have : c ^ 2 = ((c • (Y * M)).det / Y.det) * M.det⁻¹ := by
      rw [Matrix.det_smul, Matrix.det_mul]; simp only [Fintype.card_fin]
      field_simp [hdM.1]
    rw [this]; exact hu.mul hdM.inv
  rw [Lat_smul_unit (PUnit.of_sq hc2), Lat_mul_eq hM hdM]

/-! ## Sums of lattices (Hermite reduction) -/

theorem pint_of_val {q : ℚ} (hq : q ≠ 0) (h : 0 ≤ val p q) : PInt p q := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  obtain ⟨n, hn⟩ : ∃ n : ℕ, val p q = n := ⟨(val p q).toNat, by omega⟩
  have : q = (q / (p : ℚ) ^ val p q) * (p : ℚ) ^ n := by
    rw [hn, zpow_natCast]; field_simp
  rw [this]; exact (val_spec hq).2.1.mul ((PInt.natCast p).pow n)

theorem pint_inv_of_val {q : ℚ} (hq : q ≠ 0) (h : val p q < 0) : PInt p q⁻¹ := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  obtain ⟨n, hn⟩ : ∃ n : ℕ, val p q = -(n : ℤ) := ⟨(-val p q).toNat, by omega⟩
  have : q⁻¹ = (q / (p : ℚ) ^ val p q)⁻¹ * (p : ℚ) ^ n := by
    rw [hn, zpow_neg, zpow_natCast]; field_simp
  rw [this]; exact (val_spec hq).2.2.mul ((PInt.natCast p).pow n)

theorem val_inv {q : ℚ} (hq : q ≠ 0) : val p q⁻¹ = -val p q := by
  have h := val_mul (p := p) hq (inv_ne_zero hq)
  rw [mul_inv_cancel₀ hq, val_unit PUnit.one] at h
  omega

theorem pint_div_of_val {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (h : val p b ≤ val p a) :
    PInt p (a / b) := by
  apply pint_of_val (div_ne_zero ha hb)
  rw [div_eq_mul_inv, val_mul ha (inv_ne_zero hb), val_inv hb]; omega

/-- The basis vectors `e₀ = (1,0)`, `e₁ = (0,1)` lie in `Lat B` iff `B⁻¹` is integral; here we
only need the explicit two cases. -/
theorem core_vec (u : Fin 2 → ℚ) :
    ∃ B : M2, B.det ≠ 0 ∧ Lat p B = Lat p 1 ⊔ Line p u := by
  have hlat1 : ∀ w, w ∈ Lat p 1 ↔ w ∈ PV p := by
    intro w; constructor
    · rintro ⟨x, hx, rfl⟩; simpa using hx
    · intro hw; exact ⟨w, hw, by simp⟩
  by_cases hu : u ∈ PV p
  · refine ⟨1, by simp, le_antisymm le_sup_left (sup_le le_rfl ?_)⟩
    rintro _ ⟨c, hc, rfl⟩
    exact (hlat1 _).mpr (PV.smul hc hu)
  -- not integral: pick the coordinate of smallest valuation
  have hcase : (u 0 ≠ 0 ∧ (u 1 = 0 ∨ val p (u 0) ≤ val p (u 1))) ∨
      (u 1 ≠ 0 ∧ (u 0 = 0 ∨ val p (u 1) < val p (u 0))) := by
    by_cases h0 : u 0 = 0
    · right; refine ⟨fun h1 => hu ?_, Or.inl h0⟩
      intro i; fin_cases i
      · simp [h0, PInt.zero]
      · simp [h1, PInt.zero]
    · by_cases h1 : u 1 = 0
      · left; exact ⟨h0, Or.inl h1⟩
      · rcases le_or_gt (val p (u 0)) (val p (u 1)) with h | h
        · left; exact ⟨h0, Or.inr h⟩
        · right; exact ⟨h1, Or.inr h⟩
  rcases hcase with ⟨h0, h01⟩ | ⟨h1, h10⟩
  · -- `B = (u | e₁)`
    have hv0 : val p (u 0) < 0 := by
      by_contra hge; push Not at hge
      apply hu; intro i; fin_cases i
      · exact pint_of_val h0 hge
      · rcases h01 with h | h
        · simp [h, PInt.zero]
        · by_cases h1 : u 1 = 0
          · simp [h1, PInt.zero]
          · exact pint_of_val h1 (le_trans hge h)
    have hi0 : PInt p (u 0)⁻¹ := pint_inv_of_val h0 hv0
    have hr : PInt p (u 1 / u 0) := by
      rcases h01 with h | h
      · rw [h, zero_div]; exact PInt.zero
      · by_cases h1 : u 1 = 0
        · rw [h1, zero_div]; exact PInt.zero
        · exact pint_div_of_val h1 h0 h
    refine ⟨!![u 0, 0; u 1, 1], by simp [Matrix.det_fin_two_of, h0], le_antisymm ?_ ?_⟩
    · rintro _ ⟨w, hw, rfl⟩
      refine AddSubmonoid.mem_sup.mpr ⟨![0, w 1], (hlat1 _).mpr ?_, w 0 • u, ⟨w 0, hw 0, rfl⟩, ?_⟩
      · intro i; fin_cases i
        · simp [PInt.zero]
        · simpa using hw 1
      · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
    · refine sup_le ?_ ?_
      · rintro w hw
        rw [hlat1] at hw
        refine ⟨![w 0 / u 0, w 1 - u 1 * (w 0 / u 0)], ?_, ?_⟩
        · intro i; fin_cases i
          · simpa [div_eq_mul_inv] using (hw 0).mul hi0
          · simp
            have : w 1 - u 1 * (w 0 / u 0) = w 1 - (u 1 / u 0) * w 0 := by ring
            rw [this]; exact (hw 1).sub (hr.mul (hw 0))
        · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
            field_simp <;> ring
      · rintro _ ⟨c, hc, rfl⟩
        refine ⟨![c, 0], ?_, ?_⟩
        · intro i; fin_cases i
          · simpa using hc
          · simp [PInt.zero]
        · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  · -- `B = (e₀ | u)`
    have hv1 : val p (u 1) < 0 := by
      by_contra hge; push Not at hge
      apply hu; intro i; fin_cases i
      · rcases h10 with h | h
        · simp [h, PInt.zero]
        · by_cases h0 : u 0 = 0
          · simp [h0, PInt.zero]
          · exact pint_of_val h0 (le_trans hge h.le)
      · exact pint_of_val h1 hge
    have hi1 : PInt p (u 1)⁻¹ := pint_inv_of_val h1 hv1
    have hr : PInt p (u 0 / u 1) := by
      rcases h10 with h | h
      · rw [h, zero_div]; exact PInt.zero
      · by_cases h0 : u 0 = 0
        · rw [h0, zero_div]; exact PInt.zero
        · exact pint_div_of_val h0 h1 h.le
    refine ⟨!![1, u 0; 0, u 1], by simp [Matrix.det_fin_two_of, h1], le_antisymm ?_ ?_⟩
    · rintro _ ⟨w, hw, rfl⟩
      refine AddSubmonoid.mem_sup.mpr ⟨![w 0, 0], (hlat1 _).mpr ?_, w 1 • u, ⟨w 1, hw 1, rfl⟩, ?_⟩
      · intro i; fin_cases i
        · simpa using hw 0
        · simp [PInt.zero]
      · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
    · refine sup_le ?_ ?_
      · rintro w hw
        rw [hlat1] at hw
        refine ⟨![w 0 - u 0 * (w 1 / u 1), w 1 / u 1], ?_, ?_⟩
        · intro i; fin_cases i
          · simp
            have : w 0 - u 0 * (w 1 / u 1) = w 0 - (u 0 / u 1) * w 1 := by ring
            rw [this]; exact (hw 0).sub (hr.mul (hw 1))
          · simpa [div_eq_mul_inv] using (hw 1).mul hi1
        · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
            field_simp <;> ring
      · rintro _ ⟨c, hc, rfl⟩
        refine ⟨![0, c], ?_, ?_⟩
        · intro i; fin_cases i
          · simp [PInt.zero]
          · simpa using hc
        · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- Adding a vector to a lattice gives a lattice. -/
theorem add_vec (Z : M2) (hZ : Z.det ≠ 0) (v : Fin 2 → ℚ) :
    ∃ Z' : M2, Z'.det ≠ 0 ∧ Lat p Z' = Lat p Z ⊔ Line p v := by
  have hZi : Z * Z⁻¹ = 1 := Matrix.mul_nonsing_inv Z (isUnit_iff_ne_zero.mpr hZ)
  obtain ⟨B, hB, hLB⟩ := core_vec (p := p) (Z⁻¹.mulVec v)
  refine ⟨Z * B, by rw [Matrix.det_mul]; exact mul_ne_zero hZ hB, ?_⟩
  ext x
  rw [Lat_mul_left, AddSubmonoid.mem_sup]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [hLB, AddSubmonoid.mem_sup] at hw
    obtain ⟨a, ⟨a', ha', rfl⟩, b, ⟨c, hc, rfl⟩, rfl⟩ := hw
    refine ⟨Z.mulVec ((1 : M2).mulVec a'), ⟨a', ha', by rw [Matrix.mulVec_mulVec, Matrix.mul_one]⟩,
      c • v, ⟨c, hc, rfl⟩, ?_⟩
    rw [Matrix.mulVec_add, Matrix.mulVec_smul]
    congr 2
    rw [Matrix.mulVec_mulVec, hZi, Matrix.one_mulVec]
  · rintro ⟨a, ⟨a', ha', rfl⟩, b, ⟨c, hc, rfl⟩, rfl⟩
    refine ⟨a' + c • Z⁻¹.mulVec v, ?_, ?_⟩
    · rw [hLB, AddSubmonoid.mem_sup]
      exact ⟨a', ⟨a', ha', by simp⟩, c • Z⁻¹.mulVec v, ⟨c, hc, rfl⟩, rfl⟩
    · rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hZi, Matrix.one_mulVec]

theorem Lat_eq_lines (Y : M2) :
    Lat p Y = Line p (fun i => Y i 0) ⊔ Line p (fun i => Y i 1) := by
  ext x
  rw [AddSubmonoid.mem_sup]
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨u 0 • (fun i => Y i 0), ⟨u 0, hu 0, rfl⟩, u 1 • (fun i => Y i 1), ⟨u 1, hu 1, rfl⟩, ?_⟩
    ext i; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    refine ⟨![a, b], ?_, ?_⟩
    · intro i; fin_cases i <;> simpa
    · ext i; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring

/-- **The sum of two lattices is a lattice.** -/
theorem add_lat (X Y : M2) (hX : X.det ≠ 0) :
    ∃ Z : M2, Z.det ≠ 0 ∧ Lat p Z = Lat p X ⊔ Lat p Y := by
  obtain ⟨Z1, h1, e1⟩ := add_vec (p := p) X hX (fun i => Y i 0)
  obtain ⟨Z2, h2, e2⟩ := add_vec (p := p) Z1 h1 (fun i => Y i 1)
  refine ⟨Z2, h2, ?_⟩
  rw [e2, e1, Lat_eq_lines Y, sup_assoc]

/-! ## Finite sums and images -/

/-- The sum of the lattices in a list. -/
def sumLat (p : ℕ) [Fact p.Prime] : List M2 → AddSubmonoid (Fin 2 → ℚ)
  | [] => ⊥
  | X :: Ls => Lat p X ⊔ sumLat p Ls

theorem exists_sumLat : ∀ Ls : List M2, Ls ≠ [] → (∀ X ∈ Ls, X.det ≠ 0) →
    ∃ Z : M2, Z.det ≠ 0 ∧ Lat p Z = sumLat p Ls
  | [], h, _ => absurd rfl h
  | [X], _, hd => ⟨X, hd X (by simp), by simp [sumLat]⟩
  | X :: Y :: Ls, _, hd => by
    obtain ⟨Z, hZ, e⟩ := exists_sumLat (Y :: Ls) (by simp) (fun A hA => hd A (by simp [hA]))
    obtain ⟨Z', hZ', e'⟩ := add_lat (p := p) X Z (hd X (by simp))
    exact ⟨Z', hZ', by rw [e', e]; rfl⟩

theorem le_sumLat {Ls : List M2} {X : M2} (h : X ∈ Ls) : Lat p X ≤ sumLat p Ls := by
  induction Ls with
  | nil => simp at h
  | cons Y Ls ih =>
    simp only [List.mem_cons] at h
    rcases h with rfl | h
    · exact le_sup_left
    · exact le_trans (ih h) le_sup_right

theorem sumLat_le {Ls : List M2} {T : AddSubmonoid (Fin 2 → ℚ)} (h : ∀ X ∈ Ls, Lat p X ≤ T) :
    sumLat p Ls ≤ T := by
  induction Ls with
  | nil => exact bot_le
  | cons Y Ls ih =>
    exact sup_le (h Y (by simp)) (ih fun X hX => h X (by simp [hX]))

/-- Images: if `Lat Z` is the sum of the `Lat X`, then `Lat (g Z) ≤ T` as soon as every
`Lat (g X) ≤ T`. -/
theorem map_sumLat_le (g Z : M2) {Ls : List M2} (hZ : Lat p Z = sumLat p Ls)
    {T : AddSubmonoid (Fin 2 → ℚ)} (h : ∀ X ∈ Ls, Lat p (g * X) ≤ T) : Lat p (g * Z) ≤ T := by
  -- the set `{w | g w ∈ T}` is an additive submonoid containing every `Lat X`
  let P : AddSubmonoid (Fin 2 → ℚ) :=
    { carrier := {w | g.mulVec w ∈ T}
      add_mem' := by
        intro a b ha hb; show g.mulVec (a + b) ∈ T; rw [Matrix.mulVec_add]; exact T.add_mem ha hb
      zero_mem' := by show g.mulVec 0 ∈ T; rw [Matrix.mulVec_zero]; exact T.zero_mem }
  have hP : sumLat p Ls ≤ P := sumLat_le fun X hX w hw =>
    h X hX ((Lat_mul_left g X _).mpr ⟨w, hw, rfl⟩)
  intro v hv
  obtain ⟨w, hw, rfl⟩ := (Lat_mul_left g Z v).mp hv
  rw [hZ] at hw
  exact hP hw

theorem Lat_mono_left (g : M2) {X Y : M2} (h : Lat p X ≤ Lat p Y) : Lat p (g * X) ≤ Lat p (g * Y) := by
  intro v hv
  obtain ⟨w, hw, rfl⟩ := (Lat_mul_left g X v).mp hv
  exact (Lat_mul_left g Y _).mpr ⟨w, h hw, rfl⟩

theorem Lat_smul_le {X : M2} {c : ℚ} (hc : PInt p c) : Lat p (c • X) ≤ Lat p X := by
  rintro _ ⟨u, hu, rfl⟩
  exact ⟨c • u, PV.smul hc hu, by ext i; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring⟩

/-! ## Normalised representatives -/

/-- `v_p(det X)`. -/
noncomputable def vd (p : ℕ) [Fact p.Prime] (X : M2) : ℤ := val p X.det

theorem vd_smul {X : M2} (hX : X.det ≠ 0) {c : ℚ} (hc : c ≠ 0) :
    vd p (c • X) = 2 * val p c + vd p X := by
  unfold vd
  rw [Matrix.det_smul]; simp only [Fintype.card_fin]
  rw [val_mul (pow_ne_zero _ hc) hX, sq, val_mul hc hc]; ring

theorem vd_mul {g X : M2} (hg : g.det ≠ 0) (hX : X.det ≠ 0) : vd p (g * X) = vd p g + vd p X := by
  unfold vd; rw [Matrix.det_mul, val_mul hg hX]

/-- Normalisation: `v_p(det) ∈ {0, 1}`. -/
noncomputable def nrm (p : ℕ) [Fact p.Prime] (X : M2) : M2 := ((p : ℚ) ^ (vd p X / 2))⁻¹ • X

theorem nrm_det {X : M2} (hX : X.det ≠ 0) : (nrm p X).det ≠ 0 := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  unfold nrm; rw [Matrix.det_smul]
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero (zpow_ne_zero _ hp0))) hX

theorem vd_nrm {X : M2} (hX : X.det ≠ 0) : vd p (nrm p X) = vd p X % 2 := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  unfold nrm
  rw [vd_smul hX (inv_ne_zero (zpow_ne_zero _ hp0)), ← zpow_neg, val_zpow]
  omega

theorem nrm_LEq {X : M2} (hX : X.det ≠ 0) : LEq p (nrm p X) X := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  exact LEq.smul (inv_ne_zero (zpow_ne_zero _ hp0))

/-- Two normalised lattices in the same class with the same parity have equal spans; the
scalar between homothetic lattices has `2 v(c) = v_p(det X) − v_p(det Y)`. -/
theorem Lat_eq_scaled {X Y : M2} (hX : X.det ≠ 0) (hY : Y.det ≠ 0) (h : LEq p X Y) :
    ∃ s : ℤ, vd p X = 2 * s + vd p Y ∧ Lat p X = Lat p ((p : ℚ) ^ s • Y) := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  obtain ⟨c, hc, M, hM, hdM, he⟩ := h
  refine ⟨val p c, ?_, ?_⟩
  · rw [he, vd_smul (by rw [Matrix.det_mul]; exact mul_ne_zero hY hdM.1) hc, vd_mul hY hdM.1]
    unfold vd; rw [val_unit hdM]; ring
  · have hcs : PUnit p (c / (p : ℚ) ^ val p c) := val_spec hc
    have : X = (c / (p : ℚ) ^ val p c) • (((p : ℚ) ^ val p c • Y) * M) := by
      rw [he, Matrix.smul_mul, smul_smul]; congr 1; field_simp
    rw [this, Lat_smul_unit hcs, Lat_mul_eq hM hdM]

/-! ## The fixed point -/

theorem Lat_le_of_LEq_parity {X Y : M2} (hX : X.det ≠ 0) (hY : Y.det ≠ 0) (h : LEq p X Y)
    (hpar : vd p X = vd p Y) : Lat p X = Lat p Y := by
  obtain ⟨s, hs, e⟩ := Lat_eq_scaled hX hY h
  have : s = 0 := by omega
  rw [e, this]; simp

theorem scal_mono {X Y : M2} (c : ℚ) (h : Lat p X ≤ Lat p Y) : Lat p (c • X) ≤ Lat p (c • Y) := by
  have := Lat_mono_left (p := p) (c • (1 : M2)) h
  simpa [Matrix.smul_mul, Matrix.one_mul] using this

theorem scal_cancel {X Y : M2} {c : ℚ} (hc : c ≠ 0) (h : Lat p (c • X) ≤ Lat p (c • Y)) :
    Lat p X ≤ Lat p Y := by
  have := scal_mono (p := p) c⁻¹ h
  simpa [smul_smul, inv_mul_cancel₀ hc] using this

theorem LEq_of_Lat_eq_smul {X Y : M2} {c : ℚ} (hc : c ≠ 0) (hX : X.det ≠ 0) (hY : Y.det ≠ 0)
    (h : Lat p (c • X) = Lat p Y) : LEq p X Y := by
  have hcX : (c • X).det ≠ 0 := by
    rw [Matrix.det_smul]; exact mul_ne_zero (pow_ne_zero _ hc) hX
  exact (LEq.smul (p := p) hc).symm.trans (LEq_of_Lat_eq hcX hY h)

/-- **Serre's fixed-point theorem for finite orbits (lattice form).** A group `H` of invertible
rational matrices permuting a nonempty finite set of lattice classes fixes a vertex `Z` or
exchanges the two ends of an edge `{Z, W}` (`p Z ⊆ W ⊆ Z`). -/
theorem serre (H : Set M2) (hHd : ∀ h ∈ H, h.det ≠ 0) (hinv : ∀ h ∈ H, h⁻¹ ∈ H)
    (Xs : List M2) (hne : Xs ≠ []) (hXd : ∀ X ∈ Xs, X.det ≠ 0)
    (hcl : ∀ h ∈ H, ∀ X ∈ Xs, ∃ Y ∈ Xs, LEq p (h * X) Y) :
    ∃ Z W : M2, Z.det ≠ 0 ∧ W.det ≠ 0 ∧ Lat p W ≤ Lat p Z ∧ Lat p ((p : ℚ) • Z) ≤ Lat p W ∧
      ∀ h ∈ H, (vd p h % 2 = 0 → LEq p (h * Z) Z ∧ LEq p (h * W) W) ∧
        (vd p h % 2 = 1 → LEq p (h * Z) W ∧ LEq p (h * W) Z) := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hpI : PInt p (p : ℚ) := PInt.natCast p
  set Ns := Xs.map (nrm p) with hNs
  have hNd : ∀ N ∈ Ns, N.det ≠ 0 := by
    intro N hN; obtain ⟨X, hX, rfl⟩ := List.mem_map.mp hN; exact nrm_det (hXd X hX)
  have hNv : ∀ N ∈ Ns, vd p N = 0 ∨ vd p N = 1 := by
    intro N hN; obtain ⟨X, hX, rfl⟩ := List.mem_map.mp hN; rw [vd_nrm (hXd X hX)]; omega
  have hNcl : ∀ h ∈ H, ∀ N ∈ Ns, ∃ M ∈ Ns, LEq p (h * N) M := by
    intro h hh N hN
    obtain ⟨X, hX, rfl⟩ := List.mem_map.mp hN
    obtain ⟨Y, hY, hXY⟩ := hcl h hh X hX
    exact ⟨nrm p Y, List.mem_map.mpr ⟨Y, hY, rfl⟩,
      ((nrm_LEq (hXd X hX)).mul_left h).trans (hXY.trans (nrm_LEq (hXd Y hY)).symm)⟩
  set Ev := Ns.filter (fun N => decide (vd p N = 0)) with hEv
  set Od := Ns.filter (fun N => decide (vd p N = 1)) with hOd
  have mEv : ∀ {N}, N ∈ Ev ↔ N ∈ Ns ∧ vd p N = 0 := by intro N; simp [hEv]
  have mOd : ∀ {N}, N ∈ Od ↔ N ∈ Ns ∧ vd p N = 1 := by intro N; simp [hOd]
  set LW := Od ++ Ev.map (fun N => (p : ℚ) • N) with hLW
  have hNsne : Ns ≠ [] := by simpa [hNs] using hne
  have hLWne : LW ≠ [] := by
    obtain ⟨N, hN⟩ := List.exists_mem_of_ne_nil Ns hNsne
    rcases hNv N hN with h | h
    · intro hl; have : (p : ℚ) • N ∈ LW := by
        rw [hLW]; exact List.mem_append_right _ (List.mem_map.mpr ⟨N, mEv.mpr ⟨hN, h⟩, rfl⟩)
      rw [hl] at this; simp at this
    · intro hl; have : N ∈ LW := by rw [hLW]; exact List.mem_append_left _ (mOd.mpr ⟨hN, h⟩)
      rw [hl] at this; simp at this
  have hLWd : ∀ N ∈ LW, N.det ≠ 0 := by
    intro N hN
    rcases List.mem_append.mp hN with h | h
    · exact hNd N (mOd.mp h).1
    · obtain ⟨M, hM, rfl⟩ := List.mem_map.mp h
      rw [Matrix.det_smul]; exact mul_ne_zero (pow_ne_zero _ hp0) (hNd M (mEv.mp hM).1)
  obtain ⟨Z, hZd, hZ⟩ := exists_sumLat (p := p) Ns hNsne hNd
  obtain ⟨W, hWd, hW⟩ := exists_sumLat (p := p) LW hLWne hLWd
  have leZ : ∀ N ∈ Ns, Lat p N ≤ Lat p Z := fun N hN => hZ ▸ le_sumLat hN
  have leW : ∀ N ∈ LW, Lat p N ≤ Lat p W := fun N hN => hW ▸ le_sumLat hN
  have hpZd : ((p : ℚ) • Z).det ≠ 0 := by
    rw [Matrix.det_smul]; exact mul_ne_zero (pow_ne_zero _ hp0) hZd
  -- the image of one normalised lattice under `A = p^{-t} h`
  have img : ∀ h ∈ H, ∀ N ∈ Ns, ∃ M ∈ Ns, ∃ s : ℤ,
      vd p h + vd p N = 2 * s + vd p M ∧ Lat p (h * N) = Lat p ((p : ℚ) ^ s • M) := by
    intro h hh N hN
    obtain ⟨M, hM, hNM⟩ := hNcl h hh N hN
    have hhN : (h * N).det ≠ 0 := by rw [Matrix.det_mul]; exact mul_ne_zero (hHd h hh) (hNd N hN)
    obtain ⟨s, hs, e⟩ := Lat_eq_scaled hhN (hNd M hM) hNM
    exact ⟨M, hM, s, by rw [← vd_mul (hHd h hh) (hNd N hN)]; exact hs, e⟩
  have scal_eq : ∀ (a b : ℤ) (M : M2), ((p : ℚ) ^ a)⁻¹ • ((p : ℚ) ^ b • M) =
      (p : ℚ) ^ (b - a) • M := by
    intro a b M; rw [smul_smul, zpow_sub₀ hp0]; congr 1; field_simp
  -- the step
  have step : ∀ h ∈ H, let A := ((p : ℚ) ^ (vd p h / 2))⁻¹ • h;
      (vd p h % 2 = 0 → Lat p (A * Z) ≤ Lat p Z ∧ Lat p (A * W) ≤ Lat p W) ∧
      (vd p h % 2 = 1 → Lat p (A * Z) ≤ Lat p W ∧ Lat p (A * W) ≤ Lat p ((p : ℚ) • Z)) := by
    intro h hh A
    set t := vd p h / 2 with ht
    -- `Lat (A N)` for `N ∈ Ns`
    have imgA : ∀ N ∈ Ns, ∃ M ∈ Ns, ∃ s : ℤ, vd p h + vd p N = 2 * s + vd p M ∧
        Lat p (A * N) = Lat p ((p : ℚ) ^ (s - t) • M) := by
      intro N hN
      obtain ⟨M, hM, s, hs, e⟩ := img h hh N hN
      refine ⟨M, hM, s, hs, ?_⟩
      have : A * N = ((p : ℚ) ^ t)⁻¹ • (h * N) := by simp only [A, Matrix.smul_mul]; rfl
      rw [this, ← scal_eq t s M]
      exact le_antisymm (scal_mono _ (le_of_eq e)) (scal_mono _ (le_of_eq e.symm))
    have hApN : ∀ N : M2, A * ((p : ℚ) • N) = (p : ℚ) • (A * N) := by
      intro N; rw [Matrix.mul_smul]
    constructor
    · intro hev
      constructor
      · refine map_sumLat_le A Z hZ fun N hN => ?_
        obtain ⟨M, hM, s, hs, e⟩ := imgA N hN
        have hv := hNv N hN; have hvM := hNv M hM
        have : s - t = 0 := by omega
        rw [e, this, zpow_zero, one_smul]; exact leZ M hM
      · refine map_sumLat_le A W hW fun N hN => ?_
        rcases List.mem_append.mp hN with hN | hN
        · obtain ⟨hN', hv⟩ := mOd.mp hN
          obtain ⟨M, hM, s, hs, e⟩ := imgA N hN'
          have hvM := hNv M hM
          have h1 : s - t = 0 := by omega
          have h2 : vd p M = 1 := by omega
          rw [e, h1, zpow_zero, one_smul]
          exact leW M (List.mem_append_left _ (mOd.mpr ⟨hM, h2⟩))
        · obtain ⟨N0, hN0, rfl⟩ := List.mem_map.mp hN
          obtain ⟨hN0', hv⟩ := mEv.mp hN0
          obtain ⟨M, hM, s, hs, e⟩ := imgA N0 hN0'
          have hvM := hNv M hM
          have h1 : s - t = 0 := by omega
          have h2 : vd p M = 0 := by omega
          rw [hApN]
          refine le_trans (scal_mono _ (le_of_eq e)) ?_
          rw [h1, zpow_zero, one_smul]
          exact leW _ (List.mem_append_right _ (List.mem_map.mpr ⟨M, mEv.mpr ⟨hM, h2⟩, rfl⟩))
    · intro hod
      constructor
      · refine map_sumLat_le A Z hZ fun N hN => ?_
        obtain ⟨M, hM, s, hs, e⟩ := imgA N hN
        have hv := hNv N hN; have hvM := hNv M hM
        rw [e]
        rcases hv with hv | hv
        · have h1 : s - t = 0 := by omega
          have h2 : vd p M = 1 := by omega
          rw [h1, zpow_zero, one_smul]
          exact leW M (List.mem_append_left _ (mOd.mpr ⟨hM, h2⟩))
        · have h1 : s - t = 1 := by omega
          have h2 : vd p M = 0 := by omega
          rw [h1, zpow_one]
          exact leW _ (List.mem_append_right _ (List.mem_map.mpr ⟨M, mEv.mpr ⟨hM, h2⟩, rfl⟩))
      · refine map_sumLat_le A W hW fun N hN => ?_
        rcases List.mem_append.mp hN with hN | hN
        · obtain ⟨hN', hv⟩ := mOd.mp hN
          obtain ⟨M, hM, s, hs, e⟩ := imgA N hN'
          have hvM := hNv M hM
          have h1 : s - t = 1 := by omega
          rw [e, h1, zpow_one]
          exact scal_mono _ (leZ M hM)
        · obtain ⟨N0, hN0, rfl⟩ := List.mem_map.mp hN
          obtain ⟨hN0', hv⟩ := mEv.mp hN0
          obtain ⟨M, hM, s, hs, e⟩ := imgA N0 hN0'
          have hvM := hNv M hM
          have h1 : s - t = 0 := by omega
          rw [hApN]
          refine le_trans (scal_mono _ (le_of_eq e)) ?_
          rw [h1, zpow_zero, one_smul]
          exact scal_mono _ (leZ M hM)
  refine ⟨Z, W, hZd, hWd, ?_, ?_, ?_⟩
  · -- `W ⊆ Z`
    rw [hW]; refine sumLat_le fun N hN => ?_
    rcases List.mem_append.mp hN with hN | hN
    · exact leZ N (mOd.mp hN).1
    · obtain ⟨N0, hN0, rfl⟩ := List.mem_map.mp hN
      exact le_trans (Lat_smul_le hpI) (leZ N0 (mEv.mp hN0).1)
  · -- `p Z ⊆ W`
    have : (p : ℚ) • Z = ((p : ℚ) • (1 : M2)) * Z := by rw [Matrix.smul_mul, Matrix.one_mul]
    rw [this]
    refine map_sumLat_le _ Z hZ fun N hN => ?_
    rw [Matrix.smul_mul, Matrix.one_mul]
    rcases hNv N hN with hv | hv
    · exact leW _ (List.mem_append_right _ (List.mem_map.mpr ⟨N, mEv.mpr ⟨hN, hv⟩, rfl⟩))
    · exact le_trans (Lat_smul_le hpI) (leW N (List.mem_append_left _ (mOd.mpr ⟨hN, hv⟩)))
  · intro h hh
    have hhd := hHd h hh
    have hid := hHd h⁻¹ (hinv h hh)
    have hvinv : vd p h⁻¹ = -vd p h := by
      unfold vd; rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv', val_inv hhd]
    set A := ((p : ℚ) ^ (vd p h / 2))⁻¹ • h with hA
    have hAd : A.det ≠ 0 := by
      rw [hA, Matrix.det_smul]; exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero (zpow_ne_zero _ hp0))) hhd
    have hhinv : h * h⁻¹ = 1 := Matrix.mul_nonsing_inv h (isUnit_iff_ne_zero.mpr hhd)
    obtain ⟨s1, s2⟩ := step h hh
    obtain ⟨i1, i2⟩ := step h⁻¹ (hinv h hh)
    have hdZ : ∀ X : M2, X.det ≠ 0 → (A * X).det ≠ 0 := fun X hX => by
      rw [Matrix.det_mul]; exact mul_ne_zero hAd hX
    have hhA : ∀ X : M2, h * X = ((p : ℚ) ^ (vd p h / 2)) • (A * X) := by
      intro X; rw [hA, Matrix.smul_mul, smul_smul, mul_inv_cancel₀ (zpow_ne_zero _ hp0), one_smul]
    rcases Int.emod_two_eq_zero_or_one (vd p h) with hev | hod
    · -- even: `A⁻¹`-version gives the reverse inclusions
      have hev' : vd p h⁻¹ % 2 = 0 := by omega
      obtain ⟨a1, a2⟩ := s1 hev
      obtain ⟨b1, b2⟩ := i1 hev'
      set A' := ((p : ℚ) ^ (vd p h⁻¹ / 2))⁻¹ • h⁻¹ with hA'
      have hAA : ∀ X : M2, A * (A' * X) = X := by
        intro X
        rw [hA, hA']
        simp only [Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc, hhinv, Matrix.one_mul,
          smul_smul]
        rw [hvinv, ← mul_inv, ← zpow_add₀ hp0]
        have : -vd p h / 2 + vd p h / 2 = 0 := by omega
        rw [this, zpow_zero, inv_one, one_smul]
      have eZ : Lat p (A * Z) = Lat p Z := le_antisymm a1 (by
        have := Lat_mono_left (p := p) A b1; rwa [hAA] at this)
      have eW : Lat p (A * W) = Lat p W := le_antisymm a2 (by
        have := Lat_mono_left (p := p) A b2; rwa [hAA] at this)
      refine ⟨fun _ => ⟨?_, ?_⟩, fun h1 => absurd h1 (by omega)⟩
      · rw [hhA]; exact (LEq.smul (zpow_ne_zero _ hp0)).trans (LEq_of_Lat_eq (hdZ Z hZd) hZd eZ)
      · rw [hhA]; exact (LEq.smul (zpow_ne_zero _ hp0)).trans (LEq_of_Lat_eq (hdZ W hWd) hWd eW)
    · have hod' : vd p h⁻¹ % 2 = 1 := by omega
      obtain ⟨a1, a2⟩ := s2 hod
      obtain ⟨b1, b2⟩ := i2 hod'
      set A' := ((p : ℚ) ^ (vd p h⁻¹ / 2))⁻¹ • h⁻¹ with hA'
      have hAA : ∀ X : M2, A * (A' * X) = (p : ℚ) • X := by
        intro X
        rw [hA, hA']
        simp only [Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc, hhinv, Matrix.one_mul,
          smul_smul]
        rw [hvinv, ← mul_inv, ← zpow_add₀ hp0]
        have : -vd p h / 2 + vd p h / 2 = -1 := by omega
        rw [this, zpow_neg, zpow_one, inv_inv]
      have hApZ : A * ((p : ℚ) • Z) = (p : ℚ) • (A * Z) := by rw [Matrix.mul_smul]
      -- `Lat (A Z) = Lat W`
      have eZ : Lat p (A * Z) = Lat p W := le_antisymm a1 (by
        have h1 := Lat_mono_left (p := p) A b2
        rw [hAA, hApZ] at h1
        exact scal_cancel hp0 h1)
      -- `Lat (A W) = Lat (p Z)`
      have eW : Lat p (A * W) = Lat p ((p : ℚ) • Z) := le_antisymm a2 (by
        have h1 := Lat_mono_left (p := p) A b1
        rwa [hAA] at h1)
      refine ⟨fun h0 => absurd h0 (by omega), fun _ => ⟨?_, ?_⟩⟩
      · rw [hhA]; exact (LEq.smul (zpow_ne_zero _ hp0)).trans (LEq_of_Lat_eq (hdZ Z hZd) hWd eZ)
      · rw [hhA]
        exact (LEq.smul (zpow_ne_zero _ hp0)).trans
          ((LEq_of_Lat_eq (hdZ W hWd) hpZd eW).trans (LEq.smul hp0))

end MonsterCN.Serre
