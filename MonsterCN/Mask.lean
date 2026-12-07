import MonsterCN.Moon6
import MonsterCN.Link

/-!
# The pole mask of a link certificate is the set of cusps in `G'·∞` (paper steps 8–9)

`Link.linkJ` computes, for the block `J` of a classified centre, a bit mask over `cuspList n`:
the cusp `a/k` is marked iff some point of `J` *points to* `(h a : k)` at every prime of `n/h`
(`Link.onRay`). Here we prove what this computes.

* `onRay_iff` — `onRay` decides the ray relation `TreeSpec.PointsTo` (normal forms, `canon_sound`).
* `pointsTo_congr`, `ray_unique` — the ray relation is a relation on lattice classes.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace MonsterCN.Mask

open MonsterCN.Tree MonsterCN.TreeSpec MonsterCN.Link MonsterCN.Classify MonsterCN.Assembly MonsterCN.GZ

/-! ## The ray relation on lattice classes -/

section Ray

variable {p : ℕ} [hp : Fact p.Prime]

/-- `D_k = diag(1, p^k)` -/
abbrev Dk (p k : ℕ) : M2 := !![1, 0; 0, (p : ℚ) ^ k]

/-- The ray relation only depends on the lattice classes. -/
theorem pointsTo_congr {k : ℕ} {X Y X' Y' : M2} {ξ : Fin 2 → ℚ} (hX : LEq p X Y)
    (hX' : LEq p Y' X') (h : PointsTo p k X X' ξ) : PointsTo p k Y Y' ξ := by
  obtain ⟨N, hN, hdN, ⟨t, h0, h1⟩, hL⟩ := h
  obtain ⟨c, hc, M, hM, hdM, rfl⟩ := hX
  have e : ∀ i j, (c • (Y * M) * N) i j = c * (Y * (M * N)) i j := fun i j => by
    rw [Matrix.smul_mul, Matrix.smul_apply, Matrix.mul_assoc, smul_eq_mul]
  refine ⟨M * N, mat_entries_mul hM hN, by rw [Matrix.det_mul]; exact hdM.mul hdN,
    ⟨c⁻¹ * t, ?_, ?_⟩, ?_⟩
  · rw [show c⁻¹ * t * ξ 0 = c⁻¹ * (t * ξ 0) by ring, ← h0, e, inv_mul_cancel_left₀ hc]
  · rw [show c⁻¹ * t * ξ 1 = c⁻¹ * (t * ξ 1) by ring, ← h1, e, inv_mul_cancel_left₀ hc]
  · have e2 : c • (Y * M) * N * !![1, 0; 0, (p : ℚ) ^ k] =
        c • (Y * (M * N) * !![1, 0; 0, (p : ℚ) ^ k]) := by
      simp only [Matrix.smul_mul, Matrix.mul_assoc]
    exact hX'.trans (hL.trans (by rw [e2]; exact LEq.smul hc))

/-- The ray relation only depends on the end `ℚ ξ`. -/
theorem pointsTo_scale {k : ℕ} {X X' : M2} {ξ : Fin 2 → ℚ} {s : ℚ} (hs : s ≠ 0)
    (h : PointsTo p k X X' ξ) : PointsTo p k X X' (s • ξ) := by
  obtain ⟨N, hN, hdN, ⟨t, h0, h1⟩, hL⟩ := h
  refine ⟨N, hN, hdN, ⟨t / s, ?_, ?_⟩, hL⟩
  · rw [h0, Pi.smul_apply, smul_eq_mul]; field_simp
  · rw [h1, Pi.smul_apply, smul_eq_mul]; field_simp

/-- **The vertex at distance `k` toward an end is unique**: two bases of `X` whose first vectors
lie on the same line give the same vertex. -/
theorem ray_unique {k : ℕ} {X N K : M2} (hX : X.det ≠ 0)
    (hN : ∀ i j, PInt p (N i j)) (hdN : PUnit p N.det)
    (hK : ∀ i j, PInt p (K i j)) (hdK : PUnit p K.det) {ξ : Fin 2 → ℚ} {t t' : ℚ} (ht' : t' ≠ 0)
    (hN0 : (X * N) 0 0 = t * ξ 0) (hN1 : (X * N) 1 0 = t * ξ 1)
    (hK0 : (X * K) 0 0 = t' * ξ 0) (hK1 : (X * K) 1 0 = t' * ξ 1) :
    LEq p (X * N * Dk p k) (X * K * Dk p k) := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hpk : (p : ℚ) ^ k ≠ 0 := pow_ne_zero _ hp0
  set r := t / t' with hr
  -- `N e₁ = r K e₁`
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at hN0 hN1 hK0 hK1
  have hdX : X.det = X 0 0 * X 1 1 - X 0 1 * X 1 0 := Matrix.det_fin_two X
  have ea : N 0 0 = r * K 0 0 := by
    have : X.det * (N 0 0 - r * K 0 0) = 0 := by
      rw [hdX, hr]; field_simp
      linear_combination t' * X 1 1 * hN0 - t' * X 0 1 * hN1 - t * X 1 1 * hK0 + t * X 0 1 * hK1
    have := (mul_eq_zero.mp this).resolve_left hX
    linarith
  have eb : N 1 0 = r * K 1 0 := by
    have : X.det * (N 1 0 - r * K 1 0) = 0 := by
      rw [hdX, hr]; field_simp
      linear_combination -(t' * X 1 0 * hN0) + t' * X 0 0 * hN1 + t * X 1 0 * hK0 - t * X 0 0 * hK1
    have := (mul_eq_zero.mp this).resolve_left hX
    linarith
  -- `U = K⁻¹ N`
  have hKd : K.det = K 0 0 * K 1 1 - K 0 1 * K 1 0 := Matrix.det_fin_two K
  have hK0' : K.det ≠ 0 := hdK.1
  set U : M2 := !![(K 1 1 * N 0 0 - K 0 1 * N 1 0) / K.det, (K 1 1 * N 0 1 - K 0 1 * N 1 1) / K.det;
    0, (K 0 0 * N 1 1 - K 1 0 * N 0 1) / K.det] with hU
  have hKU : K * U = N := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [hU, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;>
      first
      | (rw [hKd, ea, eb]; ring)
      | (rw [hKd]; ring)
  have hUi : ∀ i j, PInt p (U i j) := by
    have hi := hdK.2.2
    intro i j; fin_cases i <;> fin_cases j <;> simp [hU, div_eq_mul_inv]
    · exact (((hK 1 1).mul (hN 0 0)).sub ((hK 0 1).mul (hN 1 0))).mul hi
    · exact (((hK 1 1).mul (hN 0 1)).sub ((hK 0 1).mul (hN 1 1))).mul hi
    · exact PInt.zero
    · exact (((hK 0 0).mul (hN 1 1)).sub ((hK 1 0).mul (hN 0 1))).mul hi
  have hUd : PUnit p U.det := by
    have : U.det = N.det * K.det⁻¹ := by
      rw [← hKU, Matrix.det_mul]; field_simp
    rw [this]; exact hdN.mul hdK.inv
  -- `M' = D⁻¹ U D`
  refine ⟨1, one_ne_zero, !![U 0 0, U 0 1 * (p : ℚ) ^ k; 0, U 1 1], ?_, ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> simp
    · exact hUi 0 0
    · exact (hUi 0 1).mul ((PInt.natCast p).pow k)
    · exact PInt.zero
    · exact hUi 1 1
  · have : (!![U 0 0, U 0 1 * (p : ℚ) ^ k; 0, U 1 1] : M2).det = U.det := by
      rw [Matrix.det_fin_two_of, Matrix.det_fin_two]; simp [hU]
    rw [this]; exact hUd
  · rw [one_smul, ← hKU]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [hU, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

end Ray

/-! ## `onRay` computes the ray relation -/

/-- the vertex computed by `onRay` -/
def rayV (p kp : Nat) (A : V) (x y : Int) : V :=
  let c := cols p A
  let al := c.2.2 * x - c.2.1 * y
  let be := c.1.1 * y - c.1.2 * x
  let v := if al == 0 then vpI p be else if be == 0 then vpI p al else min (vpI p al) (vpI p be)
  let q : Int := ((p ^ v : Nat) : Int)
  let al2 := al / q
  let be2 := be / q
  let P : Int := ((p ^ kp : Nat) : Int)
  let sw := al2 % (p : Int) != 0
  canon p (c.1.1 * al2 + c.2.1 * be2) (c.1.2 * al2 + c.2.2 * be2)
    (P * (if sw then c.2.1 else c.1.1)) (P * (if sw then c.2.2 else c.1.2))

theorem onRay_eq (p kp : Nat) (A A' : V) (x y : Int) (hk : kp ≠ 0) :
    onRay p kp A A' x y =
      (if ((cols p A).2.2 * x - (cols p A).2.1 * y == 0 &&
          (cols p A).1.1 * y - (cols p A).1.2 * x == 0) then false
        else rayV p kp A x y == A') := by
  have : (kp == 0) = false := by simpa using hk
  unfold onRay rayV; rw [this]; rfl

section Val

variable {p : ℕ} [hp : Fact p.Prime]

theorem pow_vpI_dvd (x : ℤ) (hx : x ≠ 0) {v : ℕ} (hv : v ≤ vpI p x) : ((p ^ v : ℕ) : ℤ) ∣ x := by
  obtain ⟨u, hu, -⟩ := vpI_spec p x hx
  apply Int.natCast_dvd.mpr
  rw [hu]; exact Dvd.dvd.mul_right (Nat.pow_dvd_pow p hv) u

theorem not_dvd_div_vpI (x : ℤ) (hx : x ≠ 0) : ¬ (p : ℤ) ∣ x / ((p ^ vpI p x : ℕ) : ℤ) := by
  obtain ⟨u, hu, hpu⟩ := vpI_spec p x hx
  intro hd
  have h1 := pow_vpI_dvd (p := p) x hx le_rfl
  have h2 : ((p ^ (vpI p x + 1) : ℕ) : ℤ) ∣ x := by
    obtain ⟨z, hz⟩ := hd
    refine ⟨z, ?_⟩
    have := Int.mul_ediv_cancel' h1
    rw [hz] at this
    rw [pow_succ, Nat.cast_mul]
    linear_combination -this
  have h3 := Int.natCast_dvd.mp h2
  rw [hu, pow_succ] at h3
  exact hpu (Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.out.pos _) h3)

theorem v_spec (al be : ℤ) (hne : ¬ (al = 0 ∧ be = 0)) :
    let v := if al == 0 then vpI p be else if be == 0 then vpI p al else min (vpI p al) (vpI p be)
    ((p ^ v : ℕ) : ℤ) ∣ al ∧ ((p ^ v : ℕ) : ℤ) ∣ be ∧
      (¬ (p : ℤ) ∣ al / ((p ^ v : ℕ) : ℤ) ∨ ¬ (p : ℤ) ∣ be / ((p ^ v : ℕ) : ℤ)) := by
  intro v
  by_cases ha : al = 0
  · have hb : be ≠ 0 := fun hb => hne ⟨ha, hb⟩
    have hv : v = vpI p be := by simp [v, ha]
    rw [hv]
    exact ⟨by rw [ha]; exact dvd_zero _, pow_vpI_dvd be hb le_rfl, Or.inr (not_dvd_div_vpI be hb)⟩
  · by_cases hb : be = 0
    · have hv : v = vpI p al := by simp [v, ha, hb]
      rw [hv]
      exact ⟨pow_vpI_dvd al ha le_rfl, by rw [hb]; exact dvd_zero _, Or.inl (not_dvd_div_vpI al ha)⟩
    · have hv : v = min (vpI p al) (vpI p be) := by simp [v, ha, hb]
      rw [hv]
      rcases le_total (vpI p al) (vpI p be) with hle | hle
      · rw [min_eq_left hle]
        exact ⟨pow_vpI_dvd al ha le_rfl, pow_vpI_dvd be hb hle, Or.inl (not_dvd_div_vpI al ha)⟩
      · rw [min_eq_right hle]
        exact ⟨pow_vpI_dvd al ha hle, pow_vpI_dvd be hb le_rfl, Or.inr (not_dvd_div_vpI be hb)⟩

end Val

/-! ## What `onRay` computes -/

section RaySpec

variable {p : ℕ} [hp : Fact p.Prime]

theorem colsDet (A : V) :
    (((cols p A).1.1 * (cols p A).2.2 - (cols p A).2.1 * (cols p A).1.2 : ℤ) : ℚ) ≠ 0 := by
  obtain ⟨c0, hc0, hC⟩ := cols_eq (p := p) A
  have e : (((cols p A).1.1 * (cols p A).2.2 - (cols p A).2.1 * (cols p A).1.2 : ℤ) : ℚ) =
      (colsM (cols p A).1.1 (cols p A).1.2 (cols p A).2.1 (cols p A).2.2).det := by
    simp [colsM, Matrix.det_fin_two_of]
  rw [e, hC, Matrix.det_smul]
  simp only [Fintype.card_fin]
  exact mul_ne_zero (pow_ne_zero _ hc0) (latt_det_ne A)

theorem ab_ne (A : V) (x y : ℤ) (hxy : ¬ (x = 0 ∧ y = 0)) :
    ¬ ((cols p A).2.2 * x - (cols p A).2.1 * y = 0 ∧ (cols p A).1.1 * y - (cols p A).1.2 * x = 0) := by
  have hd := colsDet (p := p) A
  generalize cols p A = C at hd ⊢
  obtain ⟨⟨c11, c12⟩, ⟨c21, c22⟩⟩ := C
  simp only at hd ⊢
  have hd' : c11 * c22 - c21 * c12 ≠ 0 := by exact_mod_cast hd
  rintro ⟨h1, h2⟩
  apply hxy
  have ex : (c11 * c22 - c21 * c12) * x = 0 := by linear_combination c11 * h1 + c21 * h2
  have ey : (c11 * c22 - c21 * c12) * y = 0 := by linear_combination c12 * h1 + c22 * h2
  exact ⟨(mul_eq_zero.mp ex).resolve_left hd', (mul_eq_zero.mp ey).resolve_left hd'⟩

theorem rayV_NF (kp : ℕ) (A : V) (x y : ℤ) : NF p (rayV p kp A x y) := by
  unfold rayV; exact canon_NF _ _ _ _

/-- **`rayV` is the vertex at distance `kp` toward `(x : y)`**, with an explicit basis. -/
theorem rayV_spec (kp : ℕ) (A : V) (x y : ℤ) (hxy : ¬ (x = 0 ∧ y = 0)) :
    ∃ K : M2, (∀ i j, PInt p (K i j)) ∧ PUnit p K.det ∧ ∃ t' : ℚ, t' ≠ 0 ∧
      (latt p A * K) 0 0 = t' * ![(x : ℚ), y] 0 ∧ (latt p A * K) 1 0 = t' * ![(x : ℚ), y] 1 ∧
      LEq p (latt p (rayV p kp A x y)) (latt p A * K * Dk p kp) := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  obtain ⟨c0, hc0, hC⟩ := cols_eq (p := p) A
  have hd := colsDet (p := p) A
  have hab := ab_ne (p := p) A x y hxy
  have hlatt : latt p A = c0⁻¹ • colsM (cols p A).1.1 (cols p A).1.2 (cols p A).2.1 (cols p A).2.2 := by
    rw [hC, smul_smul, inv_mul_cancel₀ hc0, one_smul]
  unfold rayV
  simp only []
  rw [hlatt]
  generalize cols p A = C at hd hab ⊢
  obtain ⟨⟨c11, c12⟩, ⟨c21, c22⟩⟩ := C
  simp only at hd hab ⊢
  have hd' : c11 * c22 - c21 * c12 ≠ 0 := by exact_mod_cast hd
  obtain ⟨al, hal⟩ : ∃ al, al = c22 * x - c21 * y := ⟨_, rfl⟩
  obtain ⟨be, hbe⟩ : ∃ be, be = c11 * y - c12 * x := ⟨_, rfl⟩
  rw [← hal, ← hbe]
  rw [← hal, ← hbe] at hab
  obtain ⟨hqa, hqb, hunit⟩ := v_spec (p := p) al be hab
  generalize (if al == 0 then vpI p be else if be == 0 then vpI p al else min (vpI p al) (vpI p be)) = v
    at hqa hqb hunit ⊢
  obtain ⟨al2, hal2⟩ : ∃ a, a = al / ((p ^ v : ℕ) : ℤ) := ⟨_, rfl⟩
  obtain ⟨be2, hbe2⟩ : ∃ b, b = be / ((p ^ v : ℕ) : ℤ) := ⟨_, rfl⟩
  rw [← hal2, ← hbe2]
  rw [← hal2, ← hbe2] at hunit
  have eal : al = ((p ^ v : ℕ) : ℤ) * al2 := by rw [hal2, Int.mul_ediv_cancel' hqa]
  have ebe : be = ((p ^ v : ℕ) : ℤ) * be2 := by rw [hbe2, Int.mul_ediv_cancel' hqb]
  obtain ⟨q, hq⟩ : ∃ q : ℤ, q = ((p ^ v : ℕ) : ℤ) := ⟨_, rfl⟩
  rw [← hq] at eal ebe
  have hq0 : (q : ℚ) ≠ 0 := by rw [hq]; exact_mod_cast (pow_pos hp.out.pos v).ne'
  obtain ⟨P, hP⟩ : ∃ P : ℤ, P = ((p ^ kp : ℕ) : ℤ) := ⟨_, rfl⟩
  rw [← hP]
  have hP0 : P ≠ 0 := by rw [hP]; exact_mod_cast (pow_pos hp.out.pos kp).ne'
  have hPq : (P : ℚ) = (p : ℚ) ^ kp := by rw [hP]; push_cast; ring
  -- `q w = dC (x, y)`
  have ix : (c11 * al2 + c21 * be2) * q = (c11 * c22 - c21 * c12) * x := by
    linear_combination (-c11) * eal - c21 * ebe + c11 * hal + c21 * hbe
  have iy : (c12 * al2 + c22 * be2) * q = (c11 * c22 - c21 * c12) * y := by
    linear_combination (-c12) * eal - c22 * ebe + c12 * hal + c22 * hbe
  have ixq : ((c11 * al2 + c21 * be2 : ℤ) : ℚ) = ((c11 * c22 - c21 * c12 : ℤ) : ℚ) / q * x := by
    rw [div_mul_eq_mul_div, eq_div_iff hq0]; exact_mod_cast ix
  have iyq : ((c12 * al2 + c22 * be2 : ℤ) : ℚ) = ((c11 * c22 - c21 * c12 : ℤ) : ℚ) / q * y := by
    rw [div_mul_eq_mul_div, eq_div_iff hq0]; exact_mod_cast iy
  set t' : ℚ := c0⁻¹ * (((c11 * c22 - c21 * c12 : ℤ) : ℚ) / q) with ht'def
  have ht' : t' ≠ 0 := mul_ne_zero (inv_ne_zero hc0) (div_ne_zero hd hq0)
  have col : ∀ K : M2, K 0 0 = al2 → K 1 0 = be2 →
      (c0⁻¹ • colsM c11 c12 c21 c22 * K) 0 0 = t' * ![(x : ℚ), y] 0 ∧
      (c0⁻¹ • colsM c11 c12 c21 c22 * K) 1 0 = t' * ![(x : ℚ), y] 1 := by
    intro K hK0 hK1
    have m0 : (c0⁻¹ • colsM c11 c12 c21 c22 * K) 0 0 = c0⁻¹ * ((c11 * al2 + c21 * be2 : ℤ) : ℚ) := by
      simp [colsM, Matrix.mul_apply, Fin.sum_univ_two, hK0, hK1]; ring
    have m1 : (c0⁻¹ • colsM c11 c12 c21 c22 * K) 1 0 = c0⁻¹ * ((c12 * al2 + c22 * be2 : ℤ) : ℚ) := by
      simp [colsM, Matrix.mul_apply, Fin.sum_univ_two, hK0, hK1]; ring
    rw [m0, m1, ixq, iyq, ht'def]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor <;> ring
  by_cases hsw : (al2 % (p : ℤ) != 0) = true
  · have hnd : ¬ (p : ℤ) ∣ al2 := by
      rw [Int.dvd_iff_emod_eq_zero]; simpa using hsw
    have hal20 : al2 ≠ 0 := by rintro rfl; exact hnd (dvd_zero _)
    simp only [hsw, ↓reduceIte]
    have cK := col !![(al2 : ℚ), 0; (be2 : ℚ), 1] (by simp) (by simp)
    refine ⟨!![(al2 : ℚ), 0; (be2 : ℚ), 1], ?_, ?_, t', ht', cK.1, cK.2, ?_⟩
    · intro i j; fin_cases i <;> fin_cases j <;> simp <;>
        first | exact PInt.intCast _ | exact PInt.zero | exact PInt.one
    · rw [Matrix.det_fin_two_of]; simp
      exact punit_int al2 (fun h => hnd (Int.natCast_dvd.mpr h))
    · have hdn : (c11 * al2 + c21 * be2) * (P * c22) - (P * c21) * (c12 * al2 + c22 * be2) ≠ 0 := by
        have : (c11 * al2 + c21 * be2) * (P * c22) - (P * c21) * (c12 * al2 + c22 * be2) =
            P * al2 * (c11 * c22 - c21 * c12) := by ring
        rw [this]; exact mul_ne_zero (mul_ne_zero hP0 hal20) hd'
      refine (canon_sound _ _ _ _ hdn).trans ?_
      have e : colsM (c11 * al2 + c21 * be2) (c12 * al2 + c22 * be2) (P * c21) (P * c22) =
          c0 • (c0⁻¹ • colsM c11 c12 c21 c22 * !![(al2 : ℚ), 0; (be2 : ℚ), 1] * Dk p kp) := by
        rw [Matrix.smul_mul, Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hc0, one_smul]
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [colsM, Matrix.mul_apply, Fin.sum_univ_two, hPq] <;> ring
      rw [e]; exact LEq.smul hc0
  · have hd2 : (p : ℤ) ∣ al2 := by
      rw [Int.dvd_iff_emod_eq_zero]; simpa using hsw
    have hnd : ¬ (p : ℤ) ∣ be2 := hunit.resolve_left (not_not.mpr hd2)
    have hbe20 : be2 ≠ 0 := by rintro rfl; exact hnd (dvd_zero _)
    simp only [hsw, ↓reduceIte, Bool.false_eq_true]
    have cK := col !![(al2 : ℚ), 1; (be2 : ℚ), 0] (by simp) (by simp)
    refine ⟨!![(al2 : ℚ), 1; (be2 : ℚ), 0], ?_, ?_, t', ht', cK.1, cK.2, ?_⟩
    · intro i j; fin_cases i <;> fin_cases j <;> simp <;>
        first | exact PInt.intCast _ | exact PInt.zero | exact PInt.one
    · rw [Matrix.det_fin_two_of]; simp
      exact (punit_int be2 (fun h => hnd (Int.natCast_dvd.mpr h))).neg
    · have hdn : (c11 * al2 + c21 * be2) * (P * c12) - (P * c11) * (c12 * al2 + c22 * be2) ≠ 0 := by
        have : (c11 * al2 + c21 * be2) * (P * c12) - (P * c11) * (c12 * al2 + c22 * be2) =
            -(P * be2 * (c11 * c22 - c21 * c12)) := by ring
        rw [this]; exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hP0 hbe20) hd')
      refine (canon_sound _ _ _ _ hdn).trans ?_
      have e : colsM (c11 * al2 + c21 * be2) (c12 * al2 + c22 * be2) (P * c11) (P * c12) =
          c0 • (c0⁻¹ • colsM c11 c12 c21 c22 * !![(al2 : ℚ), 1; (be2 : ℚ), 0] * Dk p kp) := by
        rw [Matrix.smul_mul, Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hc0, one_smul]
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [colsM, Matrix.mul_apply, Fin.sum_univ_two, hPq] <;> ring
      rw [e]; exact LEq.smul hc0

/-- **`onRay` decides the ray relation** (for `kp ≠ 0`, a normal-form target, and `(x, y) ≠ 0`). -/
theorem onRay_iff {kp : ℕ} (hk : kp ≠ 0) {A A' : V} (hA' : NF p A') {x y : ℤ}
    (hxy : ¬ (x = 0 ∧ y = 0)) :
    onRay p kp A A' x y = true ↔ PointsTo p kp (latt p A) (latt p A') ![(x : ℚ), y] := by
  rw [onRay_eq p kp A A' x y hk]
  have hab := ab_ne (p := p) A x y hxy
  have hc : ((cols p A).2.2 * x - (cols p A).2.1 * y == 0 &&
      (cols p A).1.1 * y - (cols p A).1.2 * x == 0) = false := by
    cases hb : ((cols p A).2.2 * x - (cols p A).2.1 * y == 0 &&
      (cols p A).1.1 * y - (cols p A).1.2 * x == 0)
    · rfl
    · simp only [Bool.and_eq_true, beq_iff_eq] at hb; exact absurd hb hab
  simp only [hc, Bool.false_eq_true, ↓reduceIte, beq_iff_eq]
  obtain ⟨K, hK, hdK, t', ht', hK0, hK1, hKL⟩ := rayV_spec (p := p) kp A x y hxy
  constructor
  · intro he; rw [← he]
    exact ⟨K, hK, hdK, ⟨t', hK0, hK1⟩, hKL⟩
  · rintro ⟨N, hN, hdN, ⟨t, h0, h1⟩, hL⟩
    have hu := ray_unique (k := kp) (latt_det_ne A) hN hdN hK hdK ht' h0 h1 hK0 hK1
    exact latt_inj (rayV_NF kp A x y) hA' (hKL.trans (hu.symm.trans hL.symm))

end RaySpec

/-! ## Bit masks -/

section Bits

theorem bitAt_eq : ∀ (i M : ℕ), bitAt M i = M.testBit i
  | 0, M => by
    simp only [bitAt, Nat.testBit_zero, Nat.shiftRight_zero]
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
  | i + 1, M => by
    rw [Nat.testBit_succ, ← bitAt_eq i (M / 2)]
    simp only [bitAt, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, pow_succ']

theorem foldr_bits {α : Type*} (g : α → ℕ) (hg : ∀ c, g c ≤ 1) (d : α) :
    ∀ (cs : List α) (i : ℕ),
      (cs.foldr (fun c acc => 2 * acc + g c) 0).testBit i = true ↔
        i < cs.length ∧ g (cs.getD i d) = 1
  | [], i => by simp
  | c :: cs, i => by
    simp only [List.foldr_cons]
    set a := cs.foldr (fun c acc => 2 * acc + g c) 0 with ha
    have hc := hg c
    cases i with
    | zero =>
      rw [Nat.testBit_zero, decide_eq_true_eq]
      simp only [List.length_cons, List.getD_cons_zero]
      constructor
      · intro h; exact ⟨by omega, by omega⟩
      · rintro ⟨-, h⟩; omega
    | succ i =>
      rw [Nat.testBit_succ]
      have : (2 * a + g c) / 2 = a := by omega
      rw [this, ha, foldr_bits g hg d cs i]
      simp only [List.length_cons, List.getD_cons_succ]
      omega

theorem foldl_land (skip : ℕ → Bool) (F : ℕ → ℕ) (i : ℕ) :
    ∀ (L : List ℕ) (m0 : ℕ),
      (L.foldl (fun m j => if skip j then m else m &&& F j) m0).testBit i = true ↔
        m0.testBit i = true ∧ ∀ j ∈ L, skip j = false → (F j).testBit i = true
  | [], m0 => by simp
  | j :: L, m0 => by
    rw [List.foldl_cons, foldl_land skip F i L]
    cases hs : skip j
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.testBit_land, Bool.and_eq_true]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨h1, fun j' hj' hsk => ?_⟩
        rcases List.mem_cons.mp hj' with hj'' | hj''
        · rw [hj'']; exact h2
        · exact h3 j' hj'' hsk
      · rintro ⟨h1, h3⟩
        exact ⟨⟨h1, h3 j (List.mem_cons_self ..) hs⟩,
          fun j' hj' hsk => h3 j' (List.mem_cons_of_mem _ hj') hsk⟩
    · simp only [↓reduceIte]
      constructor
      · rintro ⟨h1, h3⟩
        refine ⟨h1, fun j' hj' hsk => ?_⟩
        rcases List.mem_cons.mp hj' with hj'' | hj''
        · rw [hj'', hs] at hsk; exact absurd hsk (by decide)
        · exact h3 j' hj'' hsk
      · rintro ⟨h1, h3⟩
        exact ⟨h1, fun j' hj' hsk => h3 j' (List.mem_cons_of_mem _ hj') hsk⟩

theorem foldl_lor {β : Type*} (G : β → ℕ) (i : ℕ) :
    ∀ (L : List β) (acc : ℕ), (L.foldl (fun acc pt => acc ||| G pt) acc).testBit i = true ↔
      acc.testBit i = true ∨ ∃ pt ∈ L, (G pt).testBit i = true
  | [], acc => by simp
  | x :: L, acc => by
    rw [List.foldl_cons, foldl_lor G i L, Nat.testBit_lor, Bool.or_eq_true]
    simp only [List.mem_cons, exists_eq_or_imp]
    tauto

theorem maskOf_bit (p kp h : ℕ) (cs : List (ℕ × ℕ)) (pr : V × V) (i : ℕ) :
    (maskOf p kp h cs pr).testBit i = true ↔
      i < cs.length ∧ onRay p kp pr.1 pr.2 ((h * (cs.getD i (0, 0)).2 : ℕ) : ℤ)
        ((cs.getD i (0, 0)).1 : ℤ) = true := by
  unfold maskOf
  rw [foldr_bits _ (fun c => by split_ifs <;> omega) (0, 0) cs i]
  constructor
  · rintro ⟨hi, h1⟩; refine ⟨hi, ?_⟩; by_contra hh; rw [if_neg hh] at h1; exact absurd h1 (by decide)
  · rintro ⟨hi, h1⟩; exact ⟨hi, by rw [if_pos h1]⟩

theorem ptMask_bit (S kps : List ℕ) (h : ℕ) (cs : List (ℕ × ℕ)) (pt : List (V × V)) (i : ℕ)
    (hi : i < cs.length) :
    (ptMask S kps h cs (2 ^ cs.length - 1) pt).testBit i = true ↔
      ∀ j < S.length, kps.getD j 0 ≠ 0 →
        onRay (S.getD j 0) (kps.getD j 0) (pt.getD j (dV, dV)).1 (pt.getD j (dV, dV)).2
          ((h * (cs.getD i (0, 0)).2 : ℕ) : ℤ) ((cs.getD i (0, 0)).1 : ℤ) = true := by
  unfold ptMask
  rw [foldl_land (fun j => kps.getD j 0 == 0)
    (fun j => maskOf (S.getD j 0) (kps.getD j 0) h cs (pt.getD j (dV, dV))) i]
  simp only [Nat.testBit_two_pow_sub_one, decide_eq_true_eq, List.mem_range,
    beq_eq_false_iff_ne, ne_eq, maskOf_bit]
  constructor
  · rintro ⟨-, H⟩ j hj hk; exact (H j hj hk).2
  · intro H; exact ⟨hi, fun j hj hk => ⟨hi, H j hj hk⟩⟩

end Bits

/-! ## `pick` -/

section Pick

theorem sortedLt_cons (j : ℕ) (js : List ℕ) (h : sortedLt (j :: js) = true) :
    sortedLt js = true ∧ ∀ o ∈ js, j < o := by
  induction js generalizing j with
  | nil => exact ⟨rfl, by simp⟩
  | cons b rest ih =>
    have h' : decide (j < b) = true ∧ sortedLt (b :: rest) = true := by
      simpa [sortedLt, List.zip, List.all_cons] using h
    obtain ⟨hjb, hrest⟩ := h'
    obtain ⟨-, hall⟩ := ih b hrest
    refine ⟨hrest, ?_⟩
    simp only [decide_eq_true_eq] at hjb
    intro o ho
    rcases List.mem_cons.mp ho with rfl | ho
    · exact hjb
    · exact hjb.trans (hall o ho)

theorem pick_spec : ∀ (O : List (List ℕ)) (i : ℕ) (J : List ℕ), (∀ o ∈ J, i ≤ o) →
    sortedLt J = true → (pick O i J).length = J.length →
    (∀ o ∈ J, o < i + O.length) ∧ pick O i J = J.map (fun o => O.getD (o - i) [])
  | [], i, J, _, _, hl => by
    cases J with
    | nil => simp [pick]
    | cons j js => simp [pick] at hl
  | t :: ts, i, [], _, _, _ => by simp [pick]
  | t :: ts, i, j :: js, hge, hs, hl => by
    obtain ⟨hs', hjs⟩ := sortedLt_cons j js hs
    by_cases hij : i = j
    · subst hij
      simp only [pick, beq_self_eq_true, ↓reduceIte, List.length_cons, add_left_inj] at hl ⊢
      obtain ⟨hb, hm⟩ := pick_spec ts (i + 1) js (fun o ho => hjs o ho) hs' hl
      refine ⟨?_, ?_⟩
      · intro o ho
        rcases List.mem_cons.mp ho with rfl | ho
        · omega
        · have := hb o ho; omega
      · rw [hm, List.map_cons, Nat.sub_self, List.getD_cons_zero]
        congr 1
        apply List.map_congr_left
        intro o ho
        have h1 := hjs o ho
        rw [show o - i = (o - (i + 1)) + 1 by omega, List.getD_cons_succ]
    · have hij' : (i == j) = false := by simpa using hij
      simp only [pick, hij', Bool.false_eq_true, ↓reduceIte] at hl ⊢
      have hge' : ∀ o ∈ j :: js, i + 1 ≤ o := by
        intro o ho
        have := hge o ho
        rcases List.mem_cons.mp ho with rfl | ho
        · omega
        · have := hjs o ho; have := hge j (List.mem_cons_self ..); omega
      obtain ⟨hb, hm⟩ := pick_spec ts (i + 1) (j :: js) hge' hs hl
      refine ⟨fun o ho => by have := hb o ho; simp only [List.length_cons]; omega, ?_⟩
      rw [hm]
      apply List.map_congr_left
      intro o ho
      have := hge' o ho
      rw [show o - i = (o - (i + 1)) + 1 by omega, List.getD_cons_succ]

end Pick

/-! ## `polesOf` -/

theorem polesOf_eq (n : ℕ) (cs : List (ℕ × ℕ)) (M : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (hbit : ∀ i < cs.length, bitAt M i = true ↔ P (cs.getD i (0, 0)).1)
    (hk : ∀ k ∈ divisorsN n, ∃ i < cs.length, (cs.getD i (0, 0)).1 = k) :
    polesOf n cs M = some ((divisorsN n).filter fun k => decide (P k)) := by
  have hA : ∀ k ∈ divisorsN n,
      ((((List.range cs.length).filter fun i => (cs.getD i (0, 0)).1 == k).map (bitAt M)).all id)
        = decide (P k) := by
    intro k hkd
    obtain ⟨i0, hi0, hik⟩ := hk k hkd
    rw [Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_eq]
    simp only [List.mem_map, List.mem_filter, List.mem_range, beq_iff_eq, id_eq,
      forall_exists_index, and_imp]
    constructor
    · intro H
      have := H _ i0 hi0 hik rfl
      rw [hbit i0 hi0, hik] at this; exact this
    · intro hP b i hi hik' hb
      rw [← hb, hbit i hi, hik']; exact hP
  have hB : ∀ k ∈ divisorsN n,
      ((((List.range cs.length).filter fun i => (cs.getD i (0, 0)).1 == k).map (bitAt M)).all
        fun b => !b) = !decide (P k) := by
    intro k hkd
    obtain ⟨i0, hi0, hik⟩ := hk k hkd
    rw [Bool.eq_iff_iff, List.all_eq_true]
    simp only [List.mem_map, List.mem_filter, List.mem_range, beq_iff_eq,
      forall_exists_index, and_imp, Bool.not_eq_true', decide_eq_false_iff_not]
    constructor
    · intro H hP
      have := H _ i0 hi0 hik rfl
      have h2 := (hbit i0 hi0).mpr (by rw [hik]; exact hP)
      rw [this] at h2; exact Bool.false_ne_true h2
    · intro hP b i hi hik' hb
      rw [← hb]
      cases hbi : bitAt M i
      · rfl
      · exact absurd (by rw [← hik']; exact (hbit i hi).mp hbi) hP
  unfold polesOf
  simp only []
  have hst : ((divisorsN n).map fun k =>
      (k, (((List.range cs.length).filter fun i => (cs.getD i (0, 0)).1 == k).map (bitAt M)).all id,
        (((List.range cs.length).filter fun i => (cs.getD i (0, 0)).1 == k).map (bitAt M)).all
          fun b => !b)) =
      (divisorsN n).map fun k => (k, decide (P k), !decide (P k)) := by
    apply List.map_congr_left
    intro k hkd
    rw [hA k hkd, hB k hkd]
  rw [hst]
  have hall : ((divisorsN n).map fun k => (k, decide (P k), !decide (P k))).all
      (fun x => x.2.1 || x.2.2) = true := by
    rw [List.all_eq_true]
    intro x hx
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp hx
    by_cases hP : P k <;> simp [hP]
  simp only [hall, ↓reduceIte]
  rw [List.filter_map, List.map_map]
  congr 1
  rw [← List.map_id ((divisorsN n).filter fun k => decide (P k))]
  rfl

/-! ## Arithmetic helpers -/

theorem prim_vec (v : Fin 2 → ℚ) (hv : v ≠ 0) :
    ∃ u w : ℤ, IsCoprime u w ∧ ∃ s : ℚ, s ≠ 0 ∧ v = s • ![(u : ℚ), w] := by
  have hd0 : ((v 0).den : ℚ) ≠ 0 := by exact_mod_cast (v 0).den_nz
  have hd1 : ((v 1).den : ℚ) ≠ 0 := by exact_mod_cast (v 1).den_nz
  set A : ℤ := (v 0).num * (v 1).den with hA
  set C : ℤ := (v 1).num * (v 0).den with hC
  have eA : (A : ℚ) = v 0 * ((v 0).den * (v 1).den) := by
    rw [hA]; push_cast; rw [← mul_assoc, Rat.mul_den_eq_num]
  have eC : (C : ℚ) = v 1 * ((v 0).den * (v 1).den) := by
    rw [hC]; push_cast; rw [mul_comm ((v 0).den : ℚ), ← mul_assoc, Rat.mul_den_eq_num]
  have hAC : ¬ (A = 0 ∧ C = 0) := by
    rintro ⟨h1, h2⟩
    apply hv
    ext i; fin_cases i
    · have : v 0 * ((v 0).den * (v 1).den) = 0 := by rw [← eA, h1]; simp
      simpa [hd0, hd1] using this
    · have : v 1 * ((v 0).den * (v 1).den) = 0 := by rw [← eC, h2]; simp
      simpa [hd0, hd1] using this
  have hg : 0 < Int.gcd A C := Int.gcd_pos_iff.mpr (by tauto)
  refine ⟨A / Int.gcd A C, C / Int.gcd A C, Int.isCoprime_iff_gcd_eq_one.mpr (Int.gcd_div_gcd_div_gcd hg),
    (Int.gcd A C : ℚ) / ((v 0).den * (v 1).den), ?_, ?_⟩
  · exact div_ne_zero (by exact_mod_cast hg.ne') (mul_ne_zero hd0 hd1)
  · have e1 : ((A / Int.gcd A C : ℤ) : ℚ) * (Int.gcd A C : ℚ) = A := by
      exact_mod_cast Int.ediv_mul_cancel (Int.gcd_dvd_left A C)
    have e2 : ((C / Int.gcd A C : ℤ) : ℚ) * (Int.gcd A C : ℚ) = C := by
      exact_mod_cast Int.ediv_mul_cancel (Int.gcd_dvd_right A C)
    ext i; fin_cases i
    · show v 0 = ((Int.gcd A C : ℚ) / (((v 0).den : ℚ) * (v 1).den)) * (((A / Int.gcd A C : ℤ)) : ℚ)
      rw [div_mul_eq_mul_div, mul_comm, e1, eA]; field_simp
    · show v 1 = ((Int.gcd A C : ℚ) / (((v 0).den : ℚ) * (v 1).den)) * (((C / Int.gcd A C : ℤ)) : ℚ)
      rw [div_mul_eq_mul_div, mul_comm, e2, eC]; field_simp

theorem dvd_of_local (m : ℕ) (hm : 0 < m) (S : List ℕ) (hSm : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ m → ℓ ∈ S)
    (w : ℤ) (H : ∀ ℓ ∈ S, ℓ.Prime → ((ℓ ^ m.factorization ℓ : ℕ) : ℤ) ∣ w) : (m : ℤ) ∣ w := by
  rcases eq_or_ne w 0 with hw | hw
  · rw [hw]; exact dvd_zero _
  have hza : w.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hw
  apply Int.natCast_dvd.mpr
  apply (Nat.factorization_prime_le_iff_dvd hm.ne' hza).mp
  intro ℓ hℓ
  by_cases hd : ℓ ∣ m
  · have := H ℓ (hSm ℓ hℓ hd) hℓ
    exact (hℓ.pow_dvd_iff_le_factorization hza).mp (Int.natCast_dvd.mp this)
  · rw [Nat.factorization_eq_zero_of_not_dvd hd]; exact Nat.zero_le _

/-! ## The base point -/

/-- the exponents `v_p(n/h)` -/
def kpsOf (n h : ℕ) (S : List ℕ) : List ℕ := S.map fun p => vpN p (n / h + 1) (n / h)

theorem kpsOf_getD (n h : ℕ) (S : List ℕ) (j : ℕ) (hj : j < S.length) :
    (kpsOf n h S).getD j 0 = vpN (S.getD j 0) (n / h + 1) (n / h) := by
  rw [kpsOf, List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hj]; rfl

/-- The base point points to `(u : w)` at every prime of `m = n/h` iff `m ∣ w`. -/
def BasePts (n h : ℕ) (d : CD) (v : Fin 2 → ℚ) : Prop :=
  ∀ j < d.S.length, vpN (d.S.getD j 0) (n / h + 1) (n / h) ≠ 0 →
    PointsTo (d.S.getD j 0) (vpN (d.S.getD j 0) (n / h + 1) (n / h))
      (latt (d.S.getD j 0) (d.base.getD j (dV, dV)).1) (latt (d.S.getD j 0) (d.base.getD j (dV, dV)).2) v

theorem basePts_scale {n h : ℕ} {d : CD} (hS : SPrime d) {v : Fin 2 → ℚ} {s : ℚ} (hs : s ≠ 0)
    (H : BasePts n h d v) : BasePts n h d (s • v) := fun j hj hk => by
  haveI := Fact.mk (hS j hj)
  exact pointsTo_scale hs (H j hj hk)

theorem basePts_iff {n h : ℕ} {d : CD} (hS : SPrime d) (hb : baseOK n h d = true) (hm : 0 < n / h)
    (hSm : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ n / h → ℓ ∈ d.S) (u w : ℤ) (huw : IsCoprime u w) :
    BasePts n h d ![(u : ℚ), w] ↔ ((n / h : ℕ) : ℤ) ∣ w := by
  constructor
  · intro H
    apply dvd_of_local (n / h) hm d.S hSm w
    intro ℓ hℓ hℓp
    obtain ⟨j, hj, rfl⟩ := idx_of_mem hℓ
    haveI := Fact.mk hℓp
    rw [← vpN_fact _ _ hm.ne']
    by_cases hk : vpN (d.S.getD j 0) (n / h + 1) (n / h) = 0
    · rw [hk]; simp
    · have := H j hj hk
      rw [(base_sem hb j hj).1] at this
      have h2 := (base_fibre _ u w huw).mp this
      exact_mod_cast h2
  · intro hw j hj hk
    haveI := Fact.mk (hS j hj)
    rw [(base_sem hb j hj).1]
    apply (base_fibre _ u w huw).mpr
    have : ((d.S.getD j 0 : ℤ) ^ vpN (d.S.getD j 0) (n / h + 1) (n / h)) ∣ ((n / h : ℕ) : ℤ) := by
      rw [vpN_fact _ _ hm.ne']; exact_mod_cast Nat.ordProj_dvd (n / h) (d.S.getD j 0)
    exact this.trans hw

/-- **`G'·∞` through the base point**: some `g ∈ G'` moves `ξ` into the fibre of the base point iff
`ξ ∈ G'·∞`. -/
theorem orbit_iff {n h : ℕ} {d : CD} (hS : SPrime d) (hb : baseOK n h d = true) (hm : 0 < n / h)
    (hSm : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ n / h → ℓ ∈ d.S) {G' : Set M2} (hG : GHyp (n / h) h G')
    (ξ : Fin 2 → ℚ) (hξ : ξ ≠ 0) :
    (∃ g ∈ G', BasePts n h d (g⁻¹.mulVec ξ)) ↔ ∃ g ∈ G', (g.mulVec ξ) 1 = 0 := by
  have hne : ∀ g ∈ G', g⁻¹.mulVec ξ ≠ 0 := by
    intro g hg h0
    apply hξ
    have hu : IsUnit g.det := isUnit_iff_ne_zero.mpr (hG.det_pos g hg).ne'
    rw [← Matrix.one_mulVec ξ, ← Matrix.mul_nonsing_inv g hu, ← Matrix.mulVec_mulVec, h0,
      Matrix.mulVec_zero]
  constructor
  · rintro ⟨g, hg, H⟩
    obtain ⟨u, w, huw, s, hs, hv⟩ := prim_vec _ (hne g hg)
    have H' : BasePts n h d ![(u : ℚ), w] := by
      have := basePts_scale hS (inv_ne_zero hs) H
      rwa [hv, smul_smul, inv_mul_cancel₀ hs, one_smul] at this
    have hw := (basePts_iff hS hb hm hSm u w huw).mp H'
    obtain ⟨a, b, hab⟩ := huw
    set γ : M2 := !![(u : ℚ), -b; w, a] with hγ
    have hγG : γ ∈ G0sc (n / h) := by
      refine ⟨1, one_ne_zero, γ, ?_, ?_, ⟨w, by simp [hγ], hw⟩, by simp⟩
      · intro i j; fin_cases i <;> fin_cases j
        · exact ⟨u, by simp [hγ]⟩
        · exact ⟨-b, by simp [hγ]⟩
        · exact ⟨w, by simp [hγ]⟩
        · exact ⟨a, by simp [hγ]⟩
      · rw [hγ, Matrix.det_fin_two_of]
        have := congrArg (Int.cast : ℤ → ℚ) hab; push_cast at this; linarith
    have hgγ : g * γ ∈ G' := hG.mul g hg γ (hG.gamma0 hγG)
    refine ⟨(g * γ)⁻¹, hG.inv _ hgγ, ?_⟩
    have hγi : γ⁻¹ = !![(a : ℚ), b; -w, u] := by
      apply Matrix.inv_eq_left_inv
      have := congrArg (Int.cast : ℤ → ℚ) hab; push_cast at this
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [hγ, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith
    rw [Matrix.mul_inv_rev, ← Matrix.mulVec_mulVec, hv, hγi]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  · rintro ⟨g, hg, h1⟩
    refine ⟨g⁻¹, hG.inv g hg, ?_⟩
    rw [Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hG.det_pos g hg).ne')]
    have hgi : g⁻¹ ∈ G' := hG.inv g hg
    have hv0 : (g.mulVec ξ) 0 ≠ 0 := by
      intro h0
      have := hne g⁻¹ hgi
      rw [Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hG.det_pos g hg).ne')] at this
      apply this; ext i; fin_cases i
      · exact h0
      · exact h1
    have hv : g.mulVec ξ = (g.mulVec ξ) 0 • ![((1 : ℤ) : ℚ), ((0 : ℤ) : ℚ)] := by
      ext i; fin_cases i <;> simp [h1]
    rw [hv]
    apply basePts_scale hS hv0
    exact (basePts_iff hS hb hm hSm 1 0 isCoprime_one_left).mpr (dvd_zero _)

/-! ## Orbit points of the block -/

/-- **Points of `J` ↔ elements of `G'`** (through the classification's `Hit`). -/
theorem J_iff {n h : ℕ} {d : CD} (hS : SPrime d) {G' : Set M2} (hdet : ∀ g ∈ G', 0 < g.det)
    (hall : ∀ g ∈ G', ∃ o < d.O.length, Hit d g o) {J : List ℕ}
    (hit : ∀ o < d.O.length, (∃ g ∈ G', Hit d g o) ↔ o ∈ J) (ξ : Fin 2 → ℚ) :
    (∃ o ∈ J, o < d.O.length ∧ ∀ j < d.S.length, vpN (d.S.getD j 0) (n / h + 1) (n / h) ≠ 0 →
        PointsTo (d.S.getD j 0) (vpN (d.S.getD j 0) (n / h + 1) (n / h))
          (latt (d.S.getD j 0) (lpt d o j).1) (latt (d.S.getD j 0) (lpt d o j).2) ξ) ↔
      ∃ g ∈ G', BasePts n h d (g⁻¹.mulVec ξ) := by
  constructor
  · rintro ⟨o, hoJ, ho, H⟩
    obtain ⟨g, hg, hgo⟩ := (hit o ho).mpr hoJ
    have hu : IsUnit g.det := isUnit_iff_ne_zero.mpr (hdet g hg).ne'
    refine ⟨g, hg, fun j hj hk => ?_⟩
    haveI := Fact.mk (hS j hj)
    have h1 := pointsTo_congr (hgo j hj).1.symm (hgo j hj).2 (H j hj hk)
    have h2 := h1.smul g⁻¹
    rwa [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul,
      Matrix.one_mul] at h2
  · rintro ⟨g, hg, H⟩
    obtain ⟨o, ho, hgo⟩ := hall g hg
    have hu : IsUnit g.det := isUnit_iff_ne_zero.mpr (hdet g hg).ne'
    refine ⟨o, (hit o ho).mp ⟨g, hg, hgo⟩, ho, fun j hj hk => ?_⟩
    haveI := Fact.mk (hS j hj)
    have h1 := (H j hj hk).smul g
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec] at h1
    exact pointsTo_congr (hgo j hj).1 (hgo j hj).2.symm h1

/-! ## Conjugation by `D = diag(h, 1)` -/

theorem conj_iff {h : ℕ} (hh : 0 < h) {G : Set M2} (a k : ℚ) :
    (∃ g ∈ conjD h G, (g.mulVec ![(h : ℚ) * a, k]) 1 = 0) ↔ ∃ g ∈ G, (g.mulVec ![a, k]) 1 = 0 := by
  have hq : (h : ℚ) ≠ 0 := by exact_mod_cast hh.ne'
  have mem : ∀ g, g ∈ conjD h G ↔ Di h * g * Dh h ∈ G := fun g => by
    simp only [conjD, Dinv hh, Set.mem_setOf_eq]
  constructor
  · rintro ⟨g, hg, h1⟩
    refine ⟨Di h * g * Dh h, (mem g).mp hg, ?_⟩
    simp [Matrix.mulVec, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Di, Dh, Matrix.mul_apply] at h1 ⊢
    linear_combination h1
  · rintro ⟨g, hg, h1⟩
    refine ⟨Dh h * g * Di h, (mem _).mpr ?_, ?_⟩
    · have : Di h * (Dh h * g * Di h) * Dh h = g := by
        simp only [← Matrix.mul_assoc]
        rw [Di_mul_D hh, Matrix.one_mul, Matrix.mul_assoc, Di_mul_D hh, Matrix.mul_one]
      rw [this]; exact hg
    · simp [Matrix.mulVec, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Di, Dh, Matrix.mul_apply] at h1 ⊢
      first | linear_combination h1 | (field_simp; linear_combination h1)

/-! ## The cusp lemma, at the cusp `a/k` -/

/-- `f` has a pole at the cusp `a/k`: it is unbounded at `A∞` for some `A ∈ SL₂(ℤ)` with first
column `(a, k)` (`Moon.PoleAt`). -/
def PoleQ (f : ℂ → ℂ) (a k : ℤ) : Prop :=
  ∃ A : Moon.ZM, A.det = 1 ∧ A 0 0 = a ∧ A 1 0 = k ∧ Moon.PoleAt f A

theorem poleQ_iff {n h : ℕ} {t : ℤ} {f : ℂ → ℂ} {Ztw : ℤ → ℤ → ℂ → ℂ} (I : Moon.Inputs n h t f Ztw)
    (a k : ℤ) (hak : IsCoprime a k) :
    PoleQ f a k ↔ ∃ g ∈ Moon.Gg f h, (g.mulVec ![(a : ℚ), k]) 1 = 0 := by
  have e : ∀ (g : M2) (A : Moon.ZM), A 0 0 = a → A 1 0 = k →
      (g * Moon.zq A) 1 0 = (g.mulVec ![(a : ℚ), k]) 1 := by
    intro g A h0 h1
    simp [Moon.zq, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, h0, h1]
  constructor
  · rintro ⟨A, hA, h0, h1, hP⟩
    obtain ⟨g, hg, h10⟩ := (Moon.cusp_lemma I A hA).mp hP
    exact ⟨g, hg, by rw [← e g A h0 h1]; exact h10⟩
  · rintro ⟨g, hg, h10⟩
    obtain ⟨u, v, huv⟩ := hak
    refine ⟨!![a, -v; k, u], ?_, by simp, by simp, ?_⟩
    · rw [Matrix.det_fin_two_of]; linear_combination huv
    · exact (Moon.cusp_lemma I _ (by rw [Matrix.det_fin_two_of]; linear_combination huv)).mpr
        ⟨g, hg, by rw [e g _ (by simp) (by simp)]; exact h10⟩

/-! ## The mask of a block -/

/-- the points of `J` (one pair per prime) -/
def pairsOf (d : CD) (J : List ℕ) : List (List (V × V)) :=
  (pick d.O 0 J).map fun t =>
    (List.range d.S.length).map fun j => (d.loc.getD j []).getD (t.getD j 0) (dV, dV)

/-- the pole mask computed by `Link.linkJ` -/
def maskJ (n h : ℕ) (d : CD) (J : List ℕ) : ℕ :=
  (pairsOf d J).foldl (fun acc pt =>
    acc ||| ptMask d.S (kpsOf n h d.S) h (cuspList n) (2 ^ (cuspList n).length - 1) pt) 0

theorem cuspList_mem (n i : ℕ) (hi : i < (cuspList n).length) :
    ((cuspList n).getD i (0, 0)).1 ∈ divisorsN n ∧
      Nat.gcd ((cuspList n).getD i (0, 0)).2 ((cuspList n).getD i (0, 0)).1 = 1 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  have hm := List.getElem_mem hi
  generalize (cuspList n)[i] = c at hm ⊢
  unfold cuspList at hm
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range, beq_iff_eq] at hm
  obtain ⟨k, hk, a, ⟨-, hak⟩, rfl⟩ := hm
  exact ⟨hk, hak⟩

theorem divisorsN_pos {n k : ℕ} (hk : k ∈ divisorsN n) : 0 < k := by
  unfold divisorsN at hk
  simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, bne_iff_ne, ne_eq] at hk
  omega

theorem cuspList_cover (n k : ℕ) (hk : k ∈ divisorsN n) :
    ∃ i < (cuspList n).length, ((cuspList n).getD i (0, 0)).1 = k := by
  have hk0 := divisorsN_pos hk
  have hmem : (k, if k = 1 then 0 else 1) ∈ cuspList n := by
    unfold cuspList
    simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range, beq_iff_eq]
    refine ⟨k, hk, _, ⟨?_, ?_⟩, rfl⟩
    · split_ifs <;> omega
    · split_ifs with h1
      · subst h1; rfl
      · exact Nat.gcd_one_left k
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hmem
  refine ⟨i, hi, ?_⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, he]

/-- **The pole mask of a classified block is `G_g·∞`**: the bit of the cusp `a/k` is set iff
`T_g` has a pole at `a/k`. -/
theorem maskJ_bit {n h : ℕ} {t : ℤ} {f : ℂ → ℂ} {Ztw : ℤ → ℤ → ℂ → ℂ} (I : Moon.Inputs n h t f Ztw)
    (d : CD) (hgood : Good d) (hS : SPrime d) (hb : baseOK n h d = true)
    (hSm : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ n / h → ℓ ∈ d.S)
    (hall : ∀ g ∈ conjD h (Moon.Gg f h), ∃ o < d.O.length, Hit d g o) (J : List ℕ)
    (hit : ∀ o < d.O.length, (∃ g ∈ conjD h (Moon.Gg f h), Hit d g o) ↔ o ∈ J)
    (hsort : sortedLt J = true) (hlen : (pick d.O 0 J).length = J.length)
    (i : ℕ) (hi : i < (cuspList n).length) :
    bitAt (maskJ n h d J) i = true ↔
      PoleQ f ((cuspList n).getD i (0, 0)).2 ((cuspList n).getD i (0, 0)).1 := by
  have hn := I.n_pos
  have hh := I.h_pos
  have hhn : h ∣ n := I.h_dvd
  have hm : 0 < n / h := Nat.div_pos (Nat.le_of_dvd hn hhn) hh
  have HM := Moon.mhyp_of_inputs I
  have hG := ghyp_of hn hh hhn HM
  obtain ⟨hk, hak⟩ := cuspList_mem n i hi
  have hk0 := divisorsN_pos hk
  set k := ((cuspList n).getD i (0, 0)).1 with hkdef
  set a := ((cuspList n).getD i (0, 0)).2 with hadef
  obtain ⟨hJb, hpick⟩ := pick_spec d.O 0 J (fun o _ => Nat.zero_le o) hsort hlen
  have hxy : ¬ (((h * a : ℕ) : ℤ) = 0 ∧ (k : ℤ) = 0) := by
    rintro ⟨-, h2⟩; omega
  set ξ : Fin 2 → ℚ := ![(((h * a : ℕ) : ℤ) : ℚ), ((k : ℤ) : ℚ)] with hξ
  have hξ0 : ξ ≠ 0 := by
    intro h0
    have := congrFun h0 1
    simp [hξ] at this; omega
  rw [bitAt_eq, maskJ, foldl_lor, Nat.zero_testBit]
  simp only [Bool.false_eq_true, false_or]
  -- step 1: points of `J`
  have step1 : (∃ pt ∈ pairsOf d J, (ptMask d.S (kpsOf n h d.S) h (cuspList n)
      (2 ^ (cuspList n).length - 1) pt).testBit i = true) ↔
      ∃ o ∈ J, o < d.O.length ∧ ∀ j < d.S.length, vpN (d.S.getD j 0) (n / h + 1) (n / h) ≠ 0 →
        PointsTo (d.S.getD j 0) (vpN (d.S.getD j 0) (n / h + 1) (n / h))
          (latt (d.S.getD j 0) (lpt d o j).1) (latt (d.S.getD j 0) (lpt d o j).2) ξ := by
    simp only [pairsOf, hpick, List.map_map, List.mem_map, Function.comp, Nat.sub_zero]
    constructor
    · rintro ⟨pt, ⟨o, hoJ, rfl⟩, hbit⟩
      have ho : o < d.O.length := by have := hJb o hoJ; omega
      refine ⟨o, hoJ, ho, fun j hj hkj => ?_⟩
      haveI := Fact.mk (hS j hj)
      have := (ptMask_bit _ _ _ _ _ i hi).mp hbit j hj (by rw [kpsOf_getD _ _ _ j hj]; exact hkj)
      rw [kpsOf_getD _ _ _ j hj, getD_range_map _ _ _ _ hj] at this
      exact (onRay_iff hkj (lpt_nf d hgood o ho j hj).2 hxy).mp this
    · rintro ⟨o, hoJ, ho, H⟩
      refine ⟨_, ⟨o, hoJ, rfl⟩, (ptMask_bit _ _ _ _ _ i hi).mpr fun j hj hkj => ?_⟩
      haveI := Fact.mk (hS j hj)
      rw [kpsOf_getD _ _ _ j hj] at hkj ⊢
      rw [getD_range_map _ _ _ _ hj]
      exact (onRay_iff hkj (lpt_nf d hgood o ho j hj).2 hxy).mpr (H j hj hkj)
  rw [step1, J_iff hS hG.det_pos hall hit ξ, orbit_iff hS hb hm hSm hG ξ hξ0]
  rw [hξ]
  have e : ∀ g : M2, (g.mulVec ![(((h * a : ℕ) : ℤ) : ℚ), ((k : ℤ) : ℚ)]) 1 =
      (g.mulVec ![(h : ℚ) * (a : ℚ), (k : ℚ)]) 1 := by
    intro g; push_cast; rfl
  simp only [e]
  rw [conj_iff hh, poleQ_iff I (a : ℤ) (k : ℤ) (Nat.isCoprime_iff_coprime.mpr hak)]
  push_cast; rfl

/-- **The pole cusps computed by the certificate are the analytic pole cusps** (given that the
pole status of `a/k` does not depend on `a`). -/
theorem polesOf_maskJ {n h : ℕ} {t : ℤ} {f : ℂ → ℂ} {Ztw : ℤ → ℤ → ℂ → ℂ}
    (I : Moon.Inputs n h t f Ztw)
    (d : CD) (hgood : Good d) (hS : SPrime d) (hb : baseOK n h d = true)
    (hSm : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ n / h → ℓ ∈ d.S)
    (hall : ∀ g ∈ conjD h (Moon.Gg f h), ∃ o < d.O.length, Hit d g o) (J : List ℕ)
    (hit : ∀ o < d.O.length, (∃ g ∈ conjD h (Moon.Gg f h), Hit d g o) ↔ o ∈ J)
    (hsort : sortedLt J = true) (hlen : (pick d.O 0 J).length = J.length)
    (uni : ∀ k ∈ divisorsN n, ∀ a : ℕ, Nat.gcd a k = 1 → (PoleQ f a k ↔ PoleQ f 1 k)) :
    polesOf n (cuspList n) (maskJ n h d J) =
      some ((divisorsN n).filter fun (k : ℕ) => @decide (PoleQ f 1 (k : ℤ)) (Classical.propDecidable _)) := by
  apply @polesOf_eq n (cuspList n) (maskJ n h d J) (fun k => PoleQ f 1 k)
    (fun _ => Classical.propDecidable _)
  · intro i hi
    rw [maskJ_bit I d hgood hS hb hSm hall J hit hsort hlen i hi]
    obtain ⟨hk, hak⟩ := cuspList_mem n i hi
    exact uni _ hk _ hak
  · exact cuspList_cover n

end MonsterCN.Mask
