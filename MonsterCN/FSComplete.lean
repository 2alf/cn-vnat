import MonsterCN.Neighbours
import MonsterCN.RootFix

/-!
# Completeness of the fixed-set certificates

`chkFSg f gs` is `Classify.chkFS` with *global* generators `gs` (elements of `Γ₀(m)`, `isG0`).
If it holds, every vertex fixed by the elements of `gs` is listed (`fs_complete`): walk the
geodesic `Λ_i = L + p^i ℤ_(p)²` from the root to the vertex `L`; consecutive vertices are equal or
adjacent (`Neighbours.neighbours_complete`), all are fixed, and a fixed neighbour of a listed vertex
is listed (the certificate). Adjacent listed vertices form a listed edge (`fs_edge`).
-/

set_option linter.unusedSectionVars false

namespace MonsterCN.FSComplete

open MonsterCN.Tree MonsterCN.TreeSpec MonsterCN.Serre MonsterCN.Classify MonsterCN.Link

/-- `g ∈ Γ₀(m)`. -/
def isG0 (m : ℕ) (g : Mat) : Bool := detM g == 1 && g.2.2.1 % (m : ℤ) == 0

/-- The fixed-set certificate with global generators. -/
def chkFSg (f : FS) (gs : List Mat) : Bool :=
  f.verts.contains dV &&
  (f.verts.all fun v => gs.all fun g => act f.p g v == v) &&
  (f.verts.all fun v => (neighbours f.p v).all fun w =>
    (if f.verts.contains w then f.edges.contains (v, w) || f.edges.contains (w, v)
     else gs.any fun g => !(act f.p g w == w)))

/-- All fixed-set certificates of `(n, h)` with their global generators. -/
def fsgAll (m : ℕ) (fss : List FS) (gss : List (List Mat)) : Bool :=
  fss.length == gss.length &&
    (List.range fss.length).all fun i =>
      chkFSg (fss.getD i ⟨0, 0, 0, [], []⟩) (gss.getD i []) && (gss.getD i []).all (isG0 m)

variable {p : ℕ} [hp : Fact p.Prime]

theorem matQ_det (g : Mat) : (matQ g).det = (detM g : ℚ) := by
  obtain ⟨a, b, c, d⟩ := g
  simp [matQ, detM, Matrix.det_fin_two_of]

theorem matQ_entries (g : Mat) : ∀ i j, PInt p (matQ g i j) := by
  obtain ⟨a, b, c, d⟩ := g
  intro i j; fin_cases i <;> fin_cases j <;> simp [matQ, PInt.intCast]

/-- Every lattice class has a normal-form representative. -/
theorem exists_nf (Y : M2) (hY : Y.det ≠ 0) : ∃ y : V, NF p y ∧ LEq p (latt p y) Y := by
  -- clear denominators
  set D : ℤ := (((Y 0 0).den * (Y 0 1).den * (Y 1 0).den * (Y 1 1).den : ℕ) : ℤ) with hD
  have hD0 : (D : ℚ) ≠ 0 := by
    rw [hD]; push_cast
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by exact_mod_cast (Y 0 0).den_nz)
      (by exact_mod_cast (Y 0 1).den_nz)) (by exact_mod_cast (Y 1 0).den_nz))
      (by exact_mod_cast (Y 1 1).den_nz)
  have hint : ∀ i j, ∃ z : ℤ, (D : ℚ) * Y i j = z := by
    intro i j
    have key : ∀ q : ℚ, ∀ k : ℕ, q.den ∣ k → ∃ z : ℤ, (k : ℚ) * q = z := by
      intro q k ⟨t, ht⟩
      refine ⟨q.num * t, ?_⟩
      rw [ht]; push_cast
      have : (q.den : ℚ) * q = q.num := by
        have := Rat.mul_den_eq_num q; rw [mul_comm]; exact this
      rw [mul_comm (q.den : ℚ), mul_assoc, this]; ring
    have hD' : (D : ℚ) = ((((Y 0 0).den * (Y 0 1).den * (Y 1 0).den * (Y 1 1).den : ℕ)) : ℚ) := by
      rw [hD]; push_cast; ring
    rw [hD']
    apply key
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
    · exact ⟨(Y 0 1).den * (Y 1 0).den * (Y 1 1).den, by ring⟩
    · exact ⟨(Y 0 0).den * (Y 1 0).den * (Y 1 1).den, by ring⟩
    · exact ⟨(Y 0 0).den * (Y 0 1).den * (Y 1 1).den, by ring⟩
    · exact ⟨(Y 0 0).den * (Y 0 1).den * (Y 1 0).den, by ring⟩
  obtain ⟨a, ha⟩ := hint 0 0
  obtain ⟨b, hb⟩ := hint 0 1
  obtain ⟨c, hc⟩ := hint 1 0
  obtain ⟨d, hd⟩ := hint 1 1
  have hE : colsM a c b d = (D : ℚ) • Y := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [colsM, ← ha, ← hb, ← hc, ← hd]
  have hdet : a * d - b * c ≠ 0 := by
    intro h0
    have : ((D : ℚ) • Y).det = 0 := by
      rw [← hE, colsM, Matrix.det_fin_two_of]; exact_mod_cast h0
    rw [Matrix.det_smul] at this
    exact mul_ne_zero (pow_ne_zero _ hD0) hY this
  refine ⟨canon p a c b d, canon_NF _ _ _ _, ?_⟩
  have h := canon_sound (p := p) a c b d hdet
  rw [hE] at h
  exact h.trans (LEq.smul hD0)

theorem lat_sup_map (g Y A B : M2) (hY : Lat p Y = Lat p A ⊔ Lat p B) :
    Lat p (g * Y) = Lat p (g * A) ⊔ Lat p (g * B) := by
  ext v
  rw [Lat_mul_left, AddSubmonoid.mem_sup]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [hY, AddSubmonoid.mem_sup] at hw
    obtain ⟨a, ha, b, hb, rfl⟩ := hw
    exact ⟨g.mulVec a, (Lat_mul_left g A _).mpr ⟨a, ha, rfl⟩, g.mulVec b,
      (Lat_mul_left g B _).mpr ⟨b, hb, rfl⟩, by rw [Matrix.mulVec_add]⟩
  · rintro ⟨a', ha', b', hb', rfl⟩
    obtain ⟨a, ha, rfl⟩ := (Lat_mul_left g A _).mp ha'
    obtain ⟨b, hb, rfl⟩ := (Lat_mul_left g B _).mp hb'
    refine ⟨a + b, ?_, by rw [Matrix.mulVec_add]⟩
    rw [hY]; exact AddSubmonoid.add_mem_sup ha hb

theorem gl2_scal (g : Mat) (hg : detM g = 1) (c : ℚ) :
    Lat p (matQ g * (c • (1 : M2))) = Lat p (c • (1 : M2)) := by
  have : matQ g * (c • (1 : M2)) = (c • (1 : M2)) * matQ g := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
  rw [this]
  apply Lat_mul_eq (matQ_entries g)
  rw [matQ_det, hg]; simpa using PUnit.one (p := p)

/-- A computationally fixed vertex has an invariant span (for `det g = 1`). -/
theorem fixed_lat (g : Mat) (hg : detM g = 1) (x : V) (hfix : act p g x = x) (c : ℚ) :
    Lat p (matQ g * (c • latt p x)) = Lat p (c • latt p x) := by
  have hgd : (matQ g).det ≠ 0 := by rw [matQ_det, hg]; norm_num
  have h := act_sound (p := p) g x hgd
  rw [hfix] at h
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hxd : (latt p x).det ≠ 0 := by simp [latt, Matrix.det_fin_two_of, zpow_ne_zero _ hp0]
  have e : Lat p (matQ g * latt p x) = Lat p (latt p x) := by
    apply Lat_eq_of_LEq h.symm
    rw [Matrix.det_mul, matQ_det, hg]; simp [hxd]; exact PUnit.one
  rw [Matrix.mul_smul]
  exact le_antisymm (scal_mono _ (le_of_eq e)) (scal_mono _ (le_of_eq e.symm))

/-- A vertex with an invariant span is computationally fixed. -/
theorem act_fixed_of_lat (g : Mat) (hg : detM g = 1) (z : V) (hz : NF p z) (Z : M2)
    (hZd : Z.det ≠ 0) (hzZ : LEq p (latt p z) Z) (hinv : Lat p (matQ g * Z) = Lat p Z) :
    act p g z = z := by
  have hgd : (matQ g).det ≠ 0 := by rw [matQ_det, hg]; norm_num
  have hgZ : (matQ g * Z).det ≠ 0 := by rw [Matrix.det_mul]; exact mul_ne_zero hgd hZd
  have h1 := act_sound (p := p) g z hgd
  have h2 : LEq p (matQ g * Z) Z := LEq_of_Lat_eq hgZ hZd hinv
  exact latt_inj (act_NF _ _) hz (h1.trans ((hzZ.mul_left _).trans (h2.trans hzZ.symm)))

/-- **Fixed-set completeness.** -/
theorem fs_complete (f : FS) (gs : List Mat) (hfp : f.p = p) (hchk : chkFSg f gs = true)
    (hdet : ∀ g ∈ gs, detM g = 1) (x : V) (hx : NF p x) (hfix : ∀ g ∈ gs, act p g x = x) :
    x ∈ f.verts := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  simp only [chkFSg, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨hroot, -⟩, hnb⟩ := hchk
  rw [hfp] at hnb
  set X := latt p x with hX
  have hXd : X.det ≠ 0 := by simp [hX, latt, Matrix.det_fin_two_of, zpow_ne_zero _ hp0]
  -- an integral representative `Y = D • X`
  obtain ⟨y0, -, hy0⟩ := exists_nf (p := p) X hXd
  set D : ℚ := (((X 0 0).den * (X 0 1).den * (X 1 0).den * (X 1 1).den : ℕ) : ℚ) with hD
  have hD0 : D ≠ 0 := by
    rw [hD]; push_cast
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by exact_mod_cast (X 0 0).den_nz)
      (by exact_mod_cast (X 0 1).den_nz)) (by exact_mod_cast (X 1 0).den_nz))
      (by exact_mod_cast (X 1 1).den_nz)
  set Y := D • X with hY
  have hYd : Y.det ≠ 0 := by rw [hY, Matrix.det_smul]; exact mul_ne_zero (pow_ne_zero _ hD0) hXd
  have hYe : ∀ i j, PInt p (Y i j) := by
    intro i j
    have key : ∀ q : ℚ, ∀ k : ℕ, q.den ∣ k → PInt p ((k : ℚ) * q) := by
      intro q k ⟨t, ht⟩
      rw [ht]; push_cast
      have : (q.den : ℚ) * q = q.num := by
        have := Rat.mul_den_eq_num q; rw [mul_comm]; exact this
      rw [mul_comm (q.den : ℚ), mul_assoc, this]
      exact (PInt.natCast t).mul (PInt.intCast _)
    rw [hY, Matrix.smul_apply, smul_eq_mul, hD]
    apply key
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
    · exact ⟨(X 0 1).den * (X 1 0).den * (X 1 1).den, by ring⟩
    · exact ⟨(X 0 0).den * (X 1 0).den * (X 1 1).den, by ring⟩
    · exact ⟨(X 0 0).den * (X 0 1).den * (X 1 1).den, by ring⟩
    · exact ⟨(X 0 0).den * (X 0 1).den * (X 1 0).den, by ring⟩
  have hY1 : Lat p Y ≤ Lat p 1 := by
    have : Y = 1 * Y := by rw [Matrix.one_mul]
    rw [this]; exact Lat_mul_le hYe
  -- `p^d ℤ_(p)² ⊆ Lat Y`
  set d := (val p Y.det).toNat with hd
  have hpd : Lat p ((p : ℚ) ^ d • (1 : M2)) ≤ Lat p Y := by
    have hinv : ∀ i j, PInt p (((p : ℚ) ^ d • Y⁻¹) i j) := by
      intro i j
      rw [Matrix.smul_apply, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply,
        Matrix.adjugate_fin_two, smul_eq_mul, smul_eq_mul, ← mul_assoc]
      have hq : PInt p ((p : ℚ) ^ d * (Y.det)⁻¹) := by
        apply pint_of_val (mul_ne_zero (pow_ne_zero _ hp0) (inv_ne_zero hYd))
        rw [val_mul (pow_ne_zero _ hp0) (inv_ne_zero hYd), val_inv hYd, ← zpow_natCast,
          val_zpow]; omega
      fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, Matrix.empty_val', Matrix.cons_val_fin_one] <;>
        first | exact hq.mul (hYe _ _) | exact hq.mul (hYe _ _).neg
    have : (p : ℚ) ^ d • (1 : M2) = Y * ((p : ℚ) ^ d • Y⁻¹) := by
      rw [Matrix.mul_smul, Matrix.mul_nonsing_inv Y (isUnit_iff_ne_zero.mpr hYd)]
    rw [this]; exact Lat_mul_le hinv
  have hpI : PInt p (p : ℚ) := PInt.natCast p
  have hfixY : ∀ g ∈ gs, Lat p (matQ g * Y) = Lat p Y := fun g hg =>
    fixed_lat g (hdet g hg) x (hfix g hg) D
  have chain : ∀ i : ℕ, ∀ Z : M2, Z.det ≠ 0 →
      Lat p Z = Lat p Y ⊔ Lat p ((p : ℚ) ^ i • (1 : M2)) →
      ∀ z : V, NF p z → LEq p (latt p z) Z → z ∈ f.verts := by
    intro i
    induction i with
    | zero =>
      intro Z hZd hZ z hz hzZ
      have h1 : Lat p Z = Lat p 1 := by rw [hZ, pow_zero, one_smul]; exact sup_eq_right.mpr hY1
      have hnf : NF p dV := ⟨by simp [dV], Or.inl rfl⟩
      have h2 : LEq p Z (latt p dV) := by
        have : latt p dV = 1 := latt_root
        rw [this]; exact LEq_of_Lat_eq hZd (by simp) h1
      have : z = dV := latt_inj hz hnf (hzZ.trans h2)
      rw [this]; exact hroot
    | succ i ih =>
      intro Z' hZ'd hZ' z' hz' hz'Z
      obtain ⟨Z, hZd, hZ⟩ := add_lat (p := p) Y ((p : ℚ) ^ i • (1 : M2)) hYd
      obtain ⟨z, hz, hzZ⟩ := exists_nf (p := p) Z hZd
      have hzv := ih Z hZd hZ z hz hzZ
      have hsc : ∀ j : ℕ, (p : ℚ) • ((p : ℚ) ^ j • (1 : M2)) = (p : ℚ) ^ (j + 1) • (1 : M2) := by
        intro j; rw [smul_smul, pow_succ, mul_comm]
      have r1 : Lat p ((p : ℚ) • Z) ≤ Lat p Z' := by
        have e := lat_sup_map (p := p) ((p : ℚ) • (1 : M2)) Z Y ((p : ℚ) ^ i • (1 : M2)) hZ
        simp only [Matrix.smul_mul, Matrix.one_mul] at e
        rw [e, hZ', hsc]
        exact sup_le_sup_right (Lat_smul_le hpI) _
      have r2 : Lat p Z' ≤ Lat p Z := by
        rw [hZ', hZ]
        refine sup_le_sup_left ?_ _
        rw [← hsc]; exact Lat_smul_le hpI
      rcases Neighbours.neighbours_complete z z' hz hz' Z Z' hZd hZ'd hzZ.symm hz'Z.symm r1 r2
        with h | h
      · rw [h]; exact hzv
      · by_contra hnot
        have hn := hnb z hzv z' h
        rw [if_neg hnot] at hn
        simp only [List.any_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq] at hn
        obtain ⟨g, hg, hmove⟩ := hn
        apply hmove
        apply act_fixed_of_lat g (hdet g hg) z' hz' Z' hZ'd hz'Z
        rw [lat_sup_map (p := p) (matQ g) Z' Y ((p : ℚ) ^ (i + 1) • (1 : M2)) hZ', hfixY g hg,
          gl2_scal g (hdet g hg), hZ']
  have hfin : Lat p Y = Lat p Y ⊔ Lat p ((p : ℚ) ^ d • (1 : M2)) := (sup_eq_left.mpr hpd).symm
  exact chain d Y hYd hfin x hx (LEq.smul hD0).symm

end MonsterCN.FSComplete
