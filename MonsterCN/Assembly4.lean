import MonsterCN.Assembly3

/-!
# Assembly, part 4: global facts

* `smoothB_spec`: an `S`-smooth integer is prime to every prime outside `S`.
* `OffS S g`: `det g > 0` and `g` fixes the root of the tree at every prime outside `S`.
* `stab_G0`: an `OffS` element fixing the base pair at every prime of `S` lies in `Γ₀(m)`
  up to scalars; `g0_fix` is the converse.
* `FixSet`, parity: an element of even determinant valuation fixing the centre setwise
  fixes it pointwise (`fix_pointwise`); `FixSet.inv`.
-/

set_option linter.unusedSectionVars false

namespace MonsterCN.Assembly

open MonsterCN.Tree MonsterCN.TreeSpec MonsterCN.Classify MonsterCN.Link MonsterCN.FSComplete
  MonsterCN.Serre MonsterCN.StabDet

section Smooth

theorem div_vpN (q : ℕ) [hq : Fact q.Prime] (x : ℕ) :
    x = q ^ vpN q (x + 1) x * (x / q ^ vpN q (x + 1) x) := by
  by_cases hx : x = 0
  · subst hx; simp
  · obtain ⟨u, hu, -⟩ := vpN_spec q (x + 1) x (by omega) hx
    exact (Nat.mul_div_cancel' ⟨u, hu⟩).symm

theorem smooth_fold (ℓ : ℕ) (hℓ : ℓ.Prime) : ∀ (S : List ℕ) (x : ℕ), (∀ q ∈ S, q.Prime) →
    ℓ ∉ S → ℓ ∣ x → ℓ ∣ S.foldl (fun x p => x / p ^ vpN p (x + 1) x) x
  | [], _, _, _, h => h
  | q :: S, x, hS, hℓS, h => by
    simp only [List.foldl_cons]
    apply smooth_fold ℓ hℓ S _ (fun r hr => hS r (List.mem_cons_of_mem _ hr))
      (fun h' => hℓS (List.mem_cons_of_mem _ h'))
    have hqp : q.Prime := hS q List.mem_cons_self
    haveI : Fact q.Prime := ⟨hqp⟩
    have hne : ℓ ≠ q := fun h' => hℓS (h' ▸ List.mem_cons_self)
    rw [div_vpN q x] at h
    rcases (Nat.Prime.dvd_mul hℓ).mp h with h1 | h1
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hℓ hqp).mp (hℓ.dvd_of_dvd_pow h1)) hne
    · exact h1

/-- **Smoothness.** -/
theorem smoothB_spec {S : List ℕ} {r : ℕ} (hS : ∀ q ∈ S, q.Prime) (h : smoothB S r = true)
    (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓS : ℓ ∉ S) : ¬ ℓ ∣ r := by
  intro hd
  have := smooth_fold ℓ hℓ S r hS hℓS hd
  simp only [smoothB, beq_iff_eq] at h
  rw [h] at this
  exact hℓ.one_lt.ne' (Nat.dvd_one.mp this)

theorem vpN_fact (q : ℕ) [hq : Fact q.Prime] (x : ℕ) (hx : x ≠ 0) :
    vpN q (x + 1) x = x.factorization q := by
  obtain ⟨u, hu, hqu⟩ := vpN_spec q (x + 1) x (by omega) hx
  have hu0 : u ≠ 0 := by rintro rfl; rw [mul_zero] at hu; exact hx hu
  conv_rhs => rw [hu]
  rw [Nat.factorization_mul (pow_ne_zero _ hq.out.ne_zero) hu0, Finsupp.add_apply,
    Nat.factorization_pow, Finsupp.smul_apply, hq.out.factorization_self,
    Nat.factorization_eq_zero_of_not_dvd hqu]
  simp

end Smooth

section OffS

/-- Positive determinant, and the root is fixed at every prime outside `S`. -/
def OffS (S : List ℕ) (g : M2) : Prop := 0 < g.det ∧ ∀ ℓ : ℕ, ℓ.Prime → ℓ ∉ S → LEq ℓ g 1

theorem leq_one_mul {ℓ : ℕ} [Fact ℓ.Prime] {a b : M2} (ha : LEq ℓ a 1) (hb : LEq ℓ b 1) :
    LEq ℓ (a * b) 1 := by
  have := hb.mul_left a
  rw [Matrix.mul_one] at this
  exact this.trans ha

theorem leq_one_inv {ℓ : ℕ} [Fact ℓ.Prime] {a : M2} (had : a.det ≠ 0) (ha : LEq ℓ a 1) :
    LEq ℓ a⁻¹ 1 := by
  have := ha.mul_left a⁻¹
  rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr had), Matrix.mul_one] at this
  exact this.symm

theorem OffS.mul {S : List ℕ} {a b : M2} (ha : OffS S a) (hb : OffS S b) : OffS S (a * b) :=
  ⟨by rw [Matrix.det_mul]; exact mul_pos ha.1 hb.1, fun ℓ hℓ hS => by
    haveI := Fact.mk hℓ; exact leq_one_mul (ha.2 ℓ hℓ hS) (hb.2 ℓ hℓ hS)⟩

theorem OffS.inv {S : List ℕ} {a : M2} (ha : OffS S a) : OffS S a⁻¹ :=
  ⟨by rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_pos.mpr ha.1, fun ℓ hℓ hS => by
    haveI := Fact.mk hℓ; exact leq_one_inv ha.1.ne' (ha.2 ℓ hℓ hS)⟩

theorem OffS.smul {S : List ℕ} {a : M2} (ha : OffS S a) {c : ℚ} (hc : c ≠ 0) : OffS S (c • a) :=
  ⟨by rw [Matrix.det_smul]; simp only [Fintype.card_fin]; exact mul_pos (by positivity) ha.1,
    fun ℓ hℓ hS => by haveI := Fact.mk hℓ; exact (LEq.smul hc).trans (ha.2 ℓ hℓ hS)⟩

theorem OffS.one (S : List ℕ) : OffS S 1 :=
  ⟨by simp, fun ℓ hℓ _ => by haveI := Fact.mk hℓ; exact LEq.refl _⟩

theorem punit_int {ℓ : ℕ} [Fact ℓ.Prime] (z : ℤ) (hz : ¬ ℓ ∣ z.natAbs) : PUnit ℓ (z : ℚ) := by
  have h1 : PUnit ℓ ((z.natAbs : ℕ) : ℚ) := PUnit.natCast hz
  simp only [Nat.cast_natAbs, Int.cast_abs] at h1
  rcases abs_choice (z : ℚ) with h | h
  · rwa [h] at h1
  · rw [h] at h1; simpa using h1.neg

/-- An integer matrix of positive `S`-smooth determinant is in `OffS`. -/
theorem int_offS {S : List ℕ} (hS : ∀ q ∈ S, q.Prime) (G : Mat) (hpos : 0 < detM G)
    (hsm : smoothB S (detM G).natAbs = true) : OffS S (matQ G) := by
  refine ⟨by rw [matQ_det]; exact_mod_cast hpos, fun ℓ hℓ hℓS => ?_⟩
  haveI := Fact.mk hℓ
  refine ⟨1, one_ne_zero, matQ G, ?_, ?_, by simp⟩
  · intro i j; fin_cases i <;> fin_cases j <;> simp [matQ] <;> exact PInt.intCast _
  · rw [matQ_det]; exact punit_int _ (smoothB_spec hS hsm ℓ hℓ hℓS)

end OffS

section Stab

/-- `Γ₀(m)` up to nonzero scalars. -/
def G0sc (m : ℕ) : Set M2 :=
  {g | ∃ c : ℚ, c ≠ 0 ∧ ∃ γ : M2, (∀ i j, ∃ z : ℤ, γ i j = z) ∧ γ.det = 1 ∧
    (∃ z : ℤ, γ 1 0 = z ∧ (m : ℤ) ∣ z) ∧ g = c • γ}

theorem leq_smul_left {q : ℕ} [Fact q.Prime] {A B : M2} {c : ℚ} (hc : c ≠ 0) (h : LEq q A B) :
    LEq q (c • A) B := (LEq.smul hc).trans h

/-- **The stabiliser of the base pair** in `OffS` is `Γ₀(m)` up to scalars. -/
theorem stab_G0 (m : ℕ) (hm : 0 < m) (S : List ℕ) (hSm : ∀ q : ℕ, q.Prime → q ∣ m → q ∈ S)
    (g : M2) (hg : OffS S g)
    (hfix : ∀ q ∈ S, q.Prime → LEq q g 1 ∧
      LEq q (g * latt q ⟨-((m.factorization q : ℕ) : ℤ), 0, 0⟩)
        (latt q ⟨-((m.factorization q : ℕ) : ℤ), 0, 0⟩)) : g ∈ G0sc m := by
  obtain ⟨hpos, hoff⟩ := hg
  have hall : ∀ q : ℕ, q.Prime → LEq q g 1 ∧
      LEq q (g * latt q ⟨-((m.factorization q : ℕ) : ℤ), 0, 0⟩)
        (latt q ⟨-((m.factorization q : ℕ) : ℤ), 0, 0⟩) := by
    intro q hq
    by_cases hqS : q ∈ S
    · exact hfix q hqS hq
    · haveI := Fact.mk hq
      have h1 := hoff q hq hqS
      have hf : m.factorization q = 0 :=
        Nat.factorization_eq_zero_of_not_dvd (fun h => hqS (hSm q hq h))
      rw [hf]
      simp only [Nat.cast_zero, neg_zero]
      rw [latt_root, Matrix.mul_one]
      exact ⟨h1, h1⟩
  obtain ⟨E', hE', -, r, hr, hdet⟩ := stab_det g hpos [] (by simp) List.nodup_nil
    (fun q hq _ => ⟨1, by simp, by haveI := Fact.mk hq; rw [Matrix.mul_one]; exact (hall q hq).1⟩)
  have hE'0 : E' = [] := List.subset_nil.mp hE'
  subst hE'0
  simp only [List.map_nil, List.prod_nil, mul_one] at hdet
  have hs1 : (r⁻¹ • g).det = 1 := by
    have := sl_part g 1 r 1 hr (by rw [hdet, mul_one]) (by simp)
    rwa [Matrix.mul_one] at this
  have hglob := stab_global m hm (r⁻¹ • g) hs1 (fun q hq => by
    haveI := Fact.mk hq
    obtain ⟨h1, h2⟩ := hall q hq
    refine ⟨?_, ?_⟩
    · rw [latt_root, Matrix.mul_one]; exact leq_smul_left (inv_ne_zero hr) h1
    · rw [Matrix.smul_mul]; exact leq_smul_left (inv_ne_zero hr) h2)
  obtain ⟨hint, hlow⟩ := hglob
  exact ⟨r, hr, r⁻¹ • g, hint, hs1, hlow, by rw [smul_smul, mul_inv_cancel₀ hr, one_smul]⟩

/-- `Γ₀(m)` (up to scalars) fixes the root and `L_m` at every prime. -/
theorem g0_fix (m : ℕ) (g : M2) (hg : g ∈ G0sc m) (q : ℕ) [hq : Fact q.Prime] :
    LEq q g 1 ∧ LEq q (g * latt q ⟨-((m.factorization q : ℕ) : ℤ), 0, 0⟩)
        (latt q ⟨-((m.factorization q : ℕ) : ℤ), 0, 0⟩) := by
  obtain ⟨c, hc, γ, hint, hdet, ⟨z, hz, hmz⟩, rfl⟩ := hg
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast hq.out.ne_zero
  have hγ : ∀ i j, PInt q (γ i j) := fun i j => by
    obtain ⟨w, hw⟩ := hint i j; rw [hw]; exact PInt.intCast w
  have hdu : PUnit q γ.det := by rw [hdet]; exact PUnit.one
  refine ⟨⟨c, hc, γ, hγ, hdu, by rw [Matrix.one_mul]⟩, ?_⟩
  set k := m.factorization q
  have hk : ((q ^ k : ℕ) : ℤ) ∣ z := by
    have := Nat.ordProj_dvd m q
    exact (Int.natCast_dvd_natCast.mpr this).trans hmz
  obtain ⟨w, hw⟩ := hk
  set M : M2 := !![γ 0 0, γ 0 1 * (q : ℚ) ^ k; (w : ℚ), γ 1 1] with hM
  have hqk : ((q : ℚ) ^ k) ≠ 0 := pow_ne_zero _ hq0
  have h10 : γ 1 0 = (q : ℚ) ^ k * w := by rw [hz, hw]; push_cast; ring
  refine ⟨c, hc, M, ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [hM]
    · exact hγ 0 0
    · exact (hγ 0 1).mul ((PInt.natCast q).pow k)
    · exact PInt.intCast w
    · exact hγ 1 1
  · have : M.det = γ.det := by
      rw [hM, Matrix.det_fin_two_of, Matrix.det_fin_two, h10]; field_simp
    rw [this]; exact hdu
  · rw [latt_base, Matrix.smul_mul]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hM, Matrix.mul_apply, Fin.sum_univ_two, zpow_neg, zpow_natCast, h10] <;> field_simp

end Stab

section Parity

variable {p : ℕ} [hp : Fact p.Prime]

theorem latt_det_ne (v : V) : (latt p v).det ≠ 0 := by
  have hq0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  simp [latt, Matrix.det_fin_two_of, zpow_ne_zero _ hq0]

theorem vd_latt (v : V) : vd p (latt p v) = v.a := by
  unfold vd
  rw [latt, Matrix.det_fin_two_of]
  simp only [mul_one, mul_zero, sub_zero]
  exact val_zpow v.a

theorem leq_vd {X Y : M2} (hY : Y.det ≠ 0) (h : LEq p X Y) : vd p X % 2 = vd p Y % 2 := by
  obtain ⟨c, hc, M, hM, hdM, rfl⟩ := h
  have hYM : (Y * M).det ≠ 0 := by rw [Matrix.det_mul]; exact mul_ne_zero hY hdM.1
  rw [vd_smul hYM hc, vd_mul hY hdM.1]
  have : vd p M = 0 := val_unit hdM
  omega

/-- `g` maps the vertex set `c` into itself (as lattice classes). -/
def FixSet (p : ℕ) (g : M2) (c : List V) : Prop :=
  ∀ v ∈ c, ∃ w ∈ c, LEq p (g * latt p v) (latt p w)

theorem FixSet.mul {c : List V} {A B : M2} (hA : FixSet p A c) (hB : FixSet p B c) :
    FixSet p (B * A) c := by
  intro v hv
  obtain ⟨w, hw, h1⟩ := hA v hv
  obtain ⟨x, hx, h2⟩ := hB w hw
  refine ⟨x, hx, ?_⟩
  rw [Matrix.mul_assoc]; exact (h1.mul_left B).trans h2

theorem FixSet.smul {c : List V} {A : M2} (hA : FixSet p A c) {t : ℚ} (ht : t ≠ 0) :
    FixSet p (t • A) c := by
  intro v hv
  obtain ⟨w, hw, h1⟩ := hA v hv
  exact ⟨w, hw, by rw [Matrix.smul_mul]; exact leq_smul_left ht h1⟩

theorem FixSet.inv {c : List V} (hnf : ∀ x ∈ c, NF p x)
    (hcard : ∀ x ∈ c, ∀ y ∈ c, ∀ z ∈ c, x = y ∨ x = z ∨ y = z)
    {A : M2} (hA : A.det ≠ 0) (h : FixSet p A c) : FixSet p A⁻¹ c := by
  have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  have inj : ∀ x ∈ c, ∀ y ∈ c, ∀ z, LEq p (A * latt p x) z → LEq p (A * latt p y) z → x = y := by
    intro x hx y hy z h1 h2
    have := (h1.trans h2.symm).mul_left A⁻¹
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul,
      Matrix.one_mul] at this
    exact latt_inj (hnf x hx) (hnf y hy) this
  have back : ∀ w x, LEq p (A * latt p x) (latt p w) → LEq p (A⁻¹ * latt p w) (latt p x) := by
    intro w x h1
    have := h1.mul_left A⁻¹
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul] at this
    exact this.symm
  intro v hv
  obtain ⟨w, hw, hvw⟩ := h v hv
  by_cases e : w = v
  · rw [e] at hvw; exact ⟨v, hv, back _ _ hvw⟩
  · obtain ⟨x, hx, hwx⟩ := h w hw
    by_cases e2 : x = v
    · rw [e2] at hwx; exact ⟨w, hw, back _ _ hwx⟩
    · rcases hcard v hv w hw x hx with h1 | h1 | h1
      · exact absurd h1.symm e
      · exact absurd h1.symm e2
      · rw [← h1] at hwx
        exact absurd (inj v hv w hw _ hvw hwx).symm e

/-- **Parity.** An element of even determinant valuation mapping the centre into itself fixes
every centre vertex (adjacent vertices have determinant valuations of opposite parity). -/
theorem fix_pointwise {c : List V} (hpar : ∀ x ∈ c, ∀ y ∈ c, x ≠ y → x.a % 2 ≠ y.a % 2)
    {s : M2} (hs : s.det ≠ 0) (hev : vd p s % 2 = 0) (h : FixSet p s c) :
    ∀ v ∈ c, LEq p (s * latt p v) (latt p v) := by
  intro v hv
  obtain ⟨w, hw, hl⟩ := h v hv
  by_cases e : v = w
  · rw [← e] at hl; exact hl
  · exfalso
    have := leq_vd (latt_det_ne w) hl
    rw [vd_mul hs (latt_det_ne v), vd_latt, vd_latt] at this
    exact hpar v hv w hw e (by omega)

end Parity


section AllClosed

/-- `X` maps every orbit tuple to an orbit tuple (all prime coordinates at once). -/
def AllClosed (d : CD) (X : M2) : Prop :=
  ∀ o < d.O.length, ∃ o' < d.O.length, ∀ j < d.S.length,
    PEq (d.S.getD j 0) X (lpt d o j) (lpt d o' j)

/-- All primes of the centre data are prime. -/
def SPrime (d : CD) : Prop := ∀ j < d.S.length, (d.S.getD j 0).Prime

theorem AllClosed.mul {d : CD} (hS : SPrime d) {X Y : M2} (hX : AllClosed d X)
    (hY : AllClosed d Y) : AllClosed d (Y * X) := by
  intro o ho
  obtain ⟨o1, ho1, h1⟩ := hX o ho
  obtain ⟨o2, ho2, h2⟩ := hY o1 ho1
  exact ⟨o2, ho2, fun j hj => by haveI := Fact.mk (hS j hj); exact (h1 j hj).comp (h2 j hj)⟩

theorem AllClosed.smul {d : CD} (hS : SPrime d) {X : M2} (hX : AllClosed d X) {c : ℚ}
    (hc : c ≠ 0) : AllClosed d (c • X) := by
  intro o ho
  obtain ⟨o1, ho1, h1⟩ := hX o ho
  refine ⟨o1, ho1, fun j hj => ?_⟩
  haveI := Fact.mk (hS j hj)
  exact ⟨by rw [Matrix.smul_mul]; exact leq_smul_left hc (h1 j hj).1,
    by rw [Matrix.smul_mul]; exact leq_smul_left hc (h1 j hj).2⟩

theorem AllClosed.one {d : CD} (hS : SPrime d) : AllClosed d 1 := fun o ho =>
  ⟨o, ho, fun j hj => by
    haveI := Fact.mk (hS j hj)
    exact ⟨by rw [Matrix.one_mul]; exact LEq.refl _, by rw [Matrix.one_mul]; exact LEq.refl _⟩⟩

/-- Coordinatewise closure gives closure. -/
theorem all_of_tup (d : CD) (X : M2) (h : ∀ j < d.S.length, TupClosed d j X) :
    AllClosed d X := by
  have key : ∀ J, J ≤ d.S.length → ∀ o < d.O.length, ∃ o' < d.O.length,
      (∀ j < J, PEq (d.S.getD j 0) X (lpt d o j) (lpt d o' j)) ∧
      (∀ k < d.S.length, J ≤ k → lpt d o' k = lpt d o k) := by
    intro J
    induction J with
    | zero => intro _ o ho; exact ⟨o, ho, fun j hj => absurd hj (Nat.not_lt_zero _),
        fun _ _ _ => rfl⟩
    | succ J ih =>
      intro hJ o ho
      obtain ⟨o1, ho1, h1, e1⟩ := ih (by omega) o ho
      obtain ⟨o2, ho2, h2, e2⟩ := h J (by omega) o1 ho1
      refine ⟨o2, ho2, fun j hj => ?_, fun k hk hJk => ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
        · rw [e2 j (by omega) (by omega)]; exact h1 j hj
        · rw [← e1 j (by omega) le_rfl]; exact h2
      · rw [e2 k hk (by omega)]; exact e1 k hk (by omega)
  intro o ho
  obtain ⟨o', ho', h1, -⟩ := key d.S.length le_rfl o ho
  exact ⟨o', ho', h1⟩

theorem perm_lt (d : CD) (gi : ℕ) (h : chkPermG d gi = true) (o : ℕ) (ho : o < d.O.length) :
    BlockCert.ap (d.operm.getD gi []) o < d.O.length := by
  simp only [chkPermG, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at h
  exact (h.2 o ho).1

/-- A generator present at coordinate `j` acts there by `lact`. -/
theorem gen_at (d : CD) (hg : Good d) (gi : ℕ) (hgi : gi < d.gens.length) (j : ℕ)
    (hj : j < d.S.length) (M : Mat) (hM : (d.gens.getD gi []).getD j none = some M) (o : ℕ)
    (ho : o < d.O.length) :
    lpt d (BlockCert.ap (d.operm.getD gi []) o) j = lact (d.S.getD j 0) M (lpt d o j) := by
  have hp := perm_sem d gi (hg.perm gi hgi) o ho
  have hlj := hg.loc gi hgi
  simp only [chkLocG, List.all_eq_true, List.mem_range] at hlj
  have hl := hlj j hj
  rw [hM] at hl
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hl
  obtain ⟨hlen, hact⟩ := hl
  have hi := hg.orng o ho j hj
  have hne : ((d.lperm.getD gi []).getD j []).isEmpty = false := by
    rw [List.isEmpty_eq_false_iff, ← List.length_pos_iff]; omega
  rw [(hp j hj).2, hne, if_neg (by simp)]
  exact (hact _ hi).symm

/-- A generator present at every coordinate with the same matrix closes orbit tuples. -/
theorem gen_global (d : CD) (hg : Good d) (hS : SPrime d) (gi : ℕ) (hgi : gi < d.gens.length)
    (G : Mat) (hG : ∀ j < d.S.length, (d.gens.getD gi []).getD j none = some G)
    (hGd : detM G ≠ 0) : AllClosed d (matQ G) := by
  intro o ho
  refine ⟨_, perm_lt d gi (hg.perm gi hgi) o ho, fun j hj => ?_⟩
  haveI := Fact.mk (hS j hj)
  rw [gen_at d hg gi hgi j hj G (hG j hj) o ho]
  exact ⟨act_LEq G hGd _, act_LEq G hGd _⟩

theorem isGlobal_sem (d : CD) (gi : ℕ) (h : CentreData.isGlobal d gi = true) (j0 : ℕ)
    (hj0 : j0 < d.S.length) :
    ∀ k < d.S.length, (d.gens.getD gi []).getD k none = some (CentreData.genMat d gi j0) := by
  simp only [CentreData.isGlobal, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨hlen, hall⟩ := h
  simp only [CentreData.genMat]
  generalize d.gens.getD gi [] = g at hlen hall ⊢
  have mem : ∀ k < d.S.length, g.getD k none ∈ g := by
    intro k hk
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    exact List.getElem_mem _
  intro k hk
  have e1 := hall _ (mem k hk)
  have e0 := hall _ (mem j0 hj0)
  rw [e1.1, e0.1]
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (e0.1 ▸ e0.2)
  rw [hx]; rfl

/-- Generators map the centre into itself (from `chkFix`). -/
theorem gen_fix (d : CD) (hfix : chkFix d = true) (gi : ℕ) (hgi : gi < d.gens.length) (j : ℕ)
    (hj : j < d.S.length) [Fact (d.S.getD j 0).Prime] (M : Mat)
    (hM : (d.gens.getD gi []).getD j none = some M) (hMd : detM M ≠ 0) :
    FixSet (d.S.getD j 0) (matQ M) (d.centre.getD j []) := by
  simp only [chkFix, List.all_eq_true, List.mem_range] at hfix
  have hmem : d.gens.getD gi [] ∈ d.gens := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hgi]; exact List.getElem_mem _
  have h := hfix _ hmem j hj
  rw [hM] at h
  simp only [fixesC, List.all_eq_true, List.contains_iff_mem] at h
  intro v hv
  exact ⟨_, h v hv, act_LEq M hMd v⟩

end AllClosed

section CShape

/-- The shape of a centre: one vertex, or two adjacent vertices of opposite parity. -/
structure CShape (p : ℕ) (c : List V) : Prop where
  nf : ∀ x ∈ c, NF p x
  card : ∀ x ∈ c, ∀ y ∈ c, ∀ z ∈ c, x = y ∨ x = z ∨ y = z
  par : ∀ x ∈ c, ∀ y ∈ c, x ≠ y → x.a % 2 ≠ y.a % 2
  vert : c.length ≠ 2 → ∃ a, c = [a]

theorem two_mem {α : Type*} {l : List α} (hl : l.length = 2) {a b : α} (ha : a ∈ l)
    (hb : b ∈ l) (hab : a ≠ b) : ∀ x ∈ l, x = a ∨ x = b := by
  match l, hl with
  | [x0, x1], _ =>
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb hx
    rcases hx with rfl | rfl <;> rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      simp_all

theorem act_par {p : ℕ} [Fact p.Prime] (s : Mat) (hs : detM s ≠ 0) (x : V) :
    (act p s x).a % 2 = (vd p (matQ s) + x.a) % 2 := by
  have hsd : (matQ s).det ≠ 0 := by rw [matQ_det]; exact_mod_cast hs
  have h := leq_vd (latt_det_ne (act p s x)) (act_LEq (p := p) s hs x)
  rw [vd_mul hsd (latt_det_ne x), vd_latt, vd_latt] at h
  omega

theorem centre_shape (d : CD) (sig : List Mat) (hsig : CentreData.sigOK d sig = true) (j : ℕ)
    (hj : j < d.S.length) [Fact (d.S.getD j 0).Prime] :
    CShape (d.S.getD j 0) (d.centre.getD j []) := by
  simp only [CentreData.sigOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    bne_iff_ne, ne_eq] at hsig
  obtain ⟨-, hall⟩ := hsig
  obtain ⟨⟨hdet0, hcen⟩, -⟩ := hall j hj
  set s0 := sig.getD j (1, 0, 0, 1)
  set c := d.centre.getD j []
  have hpa := act_par (p := d.S.getD j 0) s0 hdet0 dV
  have hpb := act_par (p := d.S.getD j 0) s0 hdet0 ⟨1, 0, 0⟩
  by_cases hedge : c.length = 2
  · rw [if_pos hedge] at hcen
    simp only [Bool.and_eq_true, List.contains_iff_mem, bne_iff_ne, ne_eq] at hcen
    obtain ⟨⟨hm0, hm1⟩, hne⟩ := hcen
    have hab := two_mem hedge hm0 hm1 hne
    refine ⟨fun x hx => ?_, fun x hx y hy z hz => ?_, fun x hx y hy hxy => ?_,
      fun h => absurd hedge h⟩
    · rcases hab x hx with rfl | rfl <;> exact act_NF _ _
    · rcases hab x hx with rfl | rfl <;> rcases hab y hy with rfl | rfl <;>
        rcases hab z hz with rfl | rfl <;> simp
    · rcases hab x hx with rfl | rfl <;> rcases hab y hy with rfl | rfl
      · exact absurd rfl hxy
      · rw [hpa, hpb]; simp only [dV]; omega
      · rw [hpa, hpb]; simp only [dV]; omega
      · exact absurd rfl hxy
  · rw [if_neg hedge] at hcen
    simp only [beq_iff_eq] at hcen
    rw [hcen]
    refine ⟨fun x hx => ?_, fun x hx y hy z hz => ?_, fun x hx y hy hxy => ?_, fun _ => ⟨_, rfl⟩⟩
    · simp only [List.mem_singleton] at hx; rw [hx]; exact act_NF _ _
    · simp only [List.mem_singleton] at hx hy hz; left; rw [hx, hy]
    · simp only [List.mem_singleton] at hx hy; exact absurd (hx.trans hy.symm) hxy

end CShape


section Orbit

theorem idx_of_mem {S : List ℕ} {q : ℕ} (hq : q ∈ S) : ∃ j < S.length, S.getD j 0 = q := by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hq
  exact ⟨j, hj, by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl⟩

theorem sqTimes_sem {D : ℤ} {q : ℕ} (h : CentreData.sqTimes D q = true) :
    0 < D ∧ ∃ t : ℕ, (D : ℚ) = q * (t : ℚ) ^ 2 := by
  simp only [CentreData.sqTimes, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨hpos, hmod⟩, hsq⟩ := h
  refine ⟨hpos, Nat.sqrt (D / q).toNat, ?_⟩
  have hdvd : (q : ℤ) ∣ D := Int.dvd_of_emod_eq_zero hmod
  have hnn : 0 ≤ D / q := Int.ediv_nonneg hpos.le (by positivity)
  have h1 : D = q * (D / q) := (Int.mul_ediv_cancel' hdvd).symm
  have h2 : ((D / q).toNat : ℤ) = D / q := Int.toNat_of_nonneg hnn
  generalize (D / q).toNat = n at hsq h2 ⊢
  have h3 : (D : ℚ) = (q : ℚ) * (n : ℚ) := by
    have : (D : ℚ) = ((q * (D / q) : ℤ) : ℚ) := by rw [← h1]
    rw [this, ← h2]; push_cast; ring
  rw [h3]
  congr 1
  rw [sq]; exact_mod_cast hsq.symm

theorem lpt_zero (d : CD) (hb : chkB d = true) (j : ℕ) (hj : j < d.S.length) :
    lpt d 0 j = d.base.getD j (dV, dV) := by
  simp only [chkB, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hb
  obtain ⟨h0, hbase⟩ := hb
  rw [lpt, h0]
  have : (List.replicate d.S.length 0).getD j 0 = 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; simp [hj]
  rw [this]
  exact hbase j hj

/-- `Good` from the kernel-checked `chkCentre` and `wellOK`. -/
theorem good_of (d : CD) (hc : chkCentre d = true) (hw : CentreData.wellOK d = true) : Good d := by
  simp only [chkCentre, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨-, -⟩, hloc⟩, -⟩, -⟩, hperm⟩, -⟩, -⟩ := hc
  simp only [CentreData.wellOK, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    beq_iff_eq, decide_eq_true_eq] at hw
  obtain ⟨hw1, hw2⟩ := hw
  have memO : ∀ o < d.O.length, d.O.getD o [] ∈ d.O := by
    intro o ho
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ho]; exact List.getElem_mem _
  exact ⟨hloc, hperm, fun j hj a ha => (hw1 j hj).1.1 a ha,
    fun o ho j hj => (hw2 _ (memO o ho)).2 j hj, fun o ho => (hw2 _ (memO o ho)).1⟩

/-- **Orbit closure.** An element of `OffS` mapping every centre component into itself maps
orbit tuples to orbit tuples: write `g = t⁻¹ (r s) P` with `P` a product of global generators
`W_q` (`det = q·square`, one for each prime of odd determinant valuation) and `det s = 1`; `s`
fixes the centre pointwise by parity, so `sl_tup` applies at every prime. -/
theorem orbit_closed (d : CD) (hg : Good d) (sig : List Mat)
    (hsig : CentreData.sigOK d sig = true) (hw : CentreData.wellOK d = true)
    (hfx : chkFix d = true) (hS : SPrime d) (hnd : d.S.Nodup)
    (hun : ∀ j < d.S.length, ¬ (d.S.getD j 0) ∣ CentreData.unitOf (d.S.getD j 0) ∧
      EdgeGen.primCheck (d.S.getD j 0) (CentreData.unitOf (d.S.getD j 0)) = true)
    (g : M2) (hgS : OffS d.S g)
    (hfix : ∀ j < d.S.length, FixSet (d.S.getD j 0) g (d.centre.getD j [])) :
    AllClosed d g := by
  have hSp : ∀ q ∈ d.S, q.Prime := fun q hq => by
    obtain ⟨j, hj, rfl⟩ := idx_of_mem hq; exact hS j hj
  obtain ⟨E', hE'S, hE'nd, r, hr, hdet⟩ := stab_det g hgS.1 d.S hSp hnd
    (fun q hq hqS => ⟨1, by simp, by rw [Matrix.mul_one]; exact hgS.2 q hq hqS⟩)
  have hprod_pos : 0 < (E'.map fun q : ℕ => (q : ℚ)).prod := by
    apply List.prod_pos
    intro a ha
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
    exact_mod_cast (hSp q (hE'S hq)).pos
  -- each odd prime carries a global generator of determinant `q · t²`
  have hW : ∀ q ∈ E', ∃ W : M2, ∃ t : ℚ, t ≠ 0 ∧ W.det = q * t ^ 2 ∧ AllClosed d W ∧
      ∀ j < d.S.length, FixSet (d.S.getD j 0) W (d.centre.getD j []) := by
    intro q hq
    obtain ⟨j, hj, rfl⟩ := idx_of_mem (hE'S hq)
    haveI := Fact.mk (hS j hj)
    have hsh := centre_shape d sig hsig j hj
    have hedge : (d.centre.getD j []).length = 2 := by
      by_contra hne
      obtain ⟨a, ha⟩ := hsh.vert hne
      obtain ⟨w, hw', hl⟩ := hfix j hj a (by rw [ha]; exact List.mem_singleton_self a)
      rw [ha, List.mem_singleton] at hw'
      rw [hw'] at hl
      have hev := det_even_of_fix (latt_det_ne a) hl
      rw [hdet, padicValRat.mul (pow_ne_zero 2 hr) hprod_pos.ne', padicValRat.pow,
        val_prod_primes _ (hS j hj) E' (fun q hq => hSp q (hE'S hq)) hE'nd, if_pos hq] at hev
      obtain ⟨k, hk⟩ := hev
      push_cast at hk
      omega
    have hwj := hw
    simp only [CentreData.wellOK, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hwj
    have hglob := (hwj.1 j hj).2
    simp only [bne_iff_ne, ne_eq, Bool.or_eq_true, hedge, not_true_eq_false, decide_false,
      Bool.false_eq_true, false_or, List.any_eq_true, List.mem_range, Bool.and_eq_true] at hglob
    obtain ⟨gi, hgi, hgl, hsqt⟩ := hglob
    obtain ⟨hDpos, t, ht⟩ := sqTimes_sem hsqt
    have hG := isGlobal_sem d gi hgl j hj
    have hGd : detM (CentreData.genMat d gi j) ≠ 0 := hDpos.ne'
    have ht0 : (t : ℚ) ≠ 0 := by
      intro h0; rw [h0] at ht
      have : ((detM (CentreData.genMat d gi j) : ℤ) : ℚ) = 0 := by rw [ht]; ring
      exact hGd (by exact_mod_cast this)
    refine ⟨matQ (CentreData.genMat d gi j), t, ht0, by rw [matQ_det, ht],
      gen_global d hg hS gi hgi _ hG hGd, fun k hk => ?_⟩
    haveI := Fact.mk (hS k hk)
    exact gen_fix d hfx gi hgi k hk _ (hG k hk) hGd
  have build : ∀ L : List ℕ, L ⊆ E' → ∃ P : M2, ∃ t : ℚ, t ≠ 0 ∧
      P.det = t ^ 2 * (L.map fun q : ℕ => (q : ℚ)).prod ∧ AllClosed d P ∧
      ∀ j < d.S.length, FixSet (d.S.getD j 0) P (d.centre.getD j []) := by
    intro L
    induction L with
    | nil =>
      intro _
      exact ⟨1, 1, one_ne_zero, by simp, AllClosed.one hS, fun j hj v hv =>
        ⟨v, hv, by haveI := Fact.mk (hS j hj); rw [Matrix.one_mul]; exact LEq.refl _⟩⟩
    | cons q L ih =>
      intro hL
      obtain ⟨P, t, ht, hPd, hPc, hPf⟩ := ih (fun x hx => hL (List.mem_cons_of_mem _ hx))
      obtain ⟨W, u, hu0, hWd, hWc, hWf⟩ := hW q (hL List.mem_cons_self)
      refine ⟨W * P, u * t, mul_ne_zero hu0 ht, ?_, AllClosed.mul hS hPc hWc, fun j hj => by
        haveI := Fact.mk (hS j hj); exact (hPf j hj).mul (hWf j hj)⟩
      rw [Matrix.det_mul, hWd, hPd, List.map_cons, List.prod_cons]; ring
  obtain ⟨P, t, ht, hPd, hPc, hPf⟩ := build E' (List.Subset.refl _)
  have hPdet : P.det ≠ 0 := by rw [hPd]; exact mul_ne_zero (pow_ne_zero _ ht) hprod_pos.ne'
  have hXd : (t • P⁻¹).det * (E'.map fun q : ℕ => (q : ℚ)).prod = 1 := by
    rw [Matrix.det_smul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', hPd]
    simp only [Fintype.card_fin]
    field_simp
  have hs1 : (r⁻¹ • (g * (t • P⁻¹))).det = 1 := sl_part g _ r _ hr hdet hXd
  have hsd : (r⁻¹ • (g * (t • P⁻¹))).det ≠ 0 := by rw [hs1]; exact one_ne_zero
  have hsT : ∀ j < d.S.length, TupClosed d j (r⁻¹ • (g * (t • P⁻¹))) := by
    intro j hj
    haveI := Fact.mk (hS j hj)
    have hsh := centre_shape d sig hsig j hj
    have hfs : FixSet (d.S.getD j 0) (r⁻¹ • (g * (t • P⁻¹))) (d.centre.getD j []) := by
      have h1 := FixSet.inv hsh.nf hsh.card hPdet (hPf j hj)
      exact ((h1.smul ht).mul (hfix j hj)).smul (inv_ne_zero hr)
    have hev : vd (d.S.getD j 0) (r⁻¹ • (g * (t • P⁻¹))) % 2 = 0 := by
      have : vd (d.S.getD j 0) (r⁻¹ • (g * (t • P⁻¹))) = 0 := by
        unfold vd; rw [hs1]; exact val_unit PUnit.one
      rw [this]; rfl
    exact sl_tup d hg sig hsig j hj (hun j hj).1 (hun j hj).2 _ hs1
      (fix_pointwise hsh.par hsd hev hfs)
  have hsA := all_of_tup d _ hsT
  have heq : g = t⁻¹ • ((r • (r⁻¹ • (g * (t • P⁻¹)))) * P) := by
    rw [smul_smul, mul_inv_cancel₀ hr, one_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      inv_mul_cancel₀ ht, one_smul, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hPdet), Matrix.mul_one]
  rw [heq]
  exact (AllClosed.mul hS hPc (hsA.smul hS hr)).smul hS (inv_ne_zero ht)

end Orbit

end MonsterCN.Assembly
