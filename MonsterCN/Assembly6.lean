import MonsterCN.Assembly5

/-!
# Assembly, part 6: the classification theorem (generic form)

For one `(n, h)` with certificate data `fss`, `ds`, `gss` and per-centre data passing the
kernel checks, every group `G'` satisfying `GHyp (n/h) h` has the following property:

* some centre `d ∈ ds` is mapped into itself by `G'` at every prime of `S`;
* `G'·b₀` lies in the orbit `O` of that centre;
* the set of orbit points hit by `G'·b₀` is one of the listed blocks `J ∈ d.L`.

The proof feeds the relation `R x y :⇔ x = y ∨ ∃ a, b ∈ OffS, a b₀ = O[x], b b₀ = O[y],
a⁻¹ b ∈ G'` into `Classify.centre_complete`.
-/

set_option linter.unusedSectionVars false

namespace MonsterCN.Assembly

open MonsterCN.Tree MonsterCN.TreeSpec MonsterCN.Classify MonsterCN.Link MonsterCN.FSComplete
  MonsterCN.Serre MonsterCN.StabDet MonsterCN.Realise

/-! ## Data checks -/

/-- The Monster primes. -/
def mpList : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 41, 47, 59, 71]

theorem mp_all : ∀ p ∈ mpList, p.Prime ∧ ¬ p ∣ CentreData.unitOf p ∧
    EdgeGen.primCheck p (CentreData.unitOf p) = true := by
  decide +kernel

/-- Per `(n, h)`: positivity, `h ∣ n`, the primes are distinct Monster primes and `n` is smooth
over them. -/
def nhOK (n h : ℕ) (fss : List FS) : Bool :=
  decide (0 < n) && decide (0 < h) && n % h == 0 && (fss.map FS.p).all (fun p => mpList.contains p) &&
    decide (fss.map FS.p).Nodup && smoothB (fss.map FS.p) n

/-- Forbidden points given by a matrix are `q · T^{1/q}`, `q > 1` an `S`-prime power. -/
def fwShape (S : List ℕ) (w : ℕ × Option Mat × List ℕ) : Bool :=
  match w.2.1 with
  | some M => M.2.1 == 1 && M.2.2.1 == 0 && M.1 == M.2.2.2 && decide (1 < M.1) &&
      smoothB S (detM M).natAbs
  | none => true

/-- Per centre: the primes are those of the fixed-set certificates, the orbit is nonempty, and
the forbidden matrices have the expected shape. -/
def extraOK (fss : List FS) (d : CD) : Bool :=
  d.S == fss.map FS.p && decide (0 < d.O.length) && d.Fw.all (fwShape d.S)

/-- All kernel-checked data of one centre. -/
structure CentreOK (n h : ℕ) (fss : List FS) (d : CD) : Prop where
  base : baseOK n h d = true
  chk : chkCentre d = true
  sig : ∃ sig, CentreData.sigOK d sig = true
  kw : ∃ kws, CentreData.kwOK d kws = true
  well : CentreData.wellOK d = true
  real : ∃ ws, realCentre d ws = true
  extra : extraOK fss d = true

/-! ## Base point -/

/-- `g` maps the base pair `b₀` to the orbit point `O[o]` at every prime of `S`. -/
def Hit (d : CD) (g : M2) (o : ℕ) : Prop :=
  ∀ j < d.S.length, PEq (d.S.getD j 0) g (d.base.getD j (dV, dV)) (lpt d o j)

section Hit

variable (d : CD) (hS : SPrime d) (hB : chkB d = true)
include hS hB

theorem hit_one : Hit d 1 0 := fun j hj => by
  haveI := Fact.mk (hS j hj)
  rw [lpt_zero d hB j hj]
  exact ⟨by rw [Matrix.one_mul]; exact LEq.refl _, by rw [Matrix.one_mul]; exact LEq.refl _⟩

theorem hit_quot {a b : M2} (ha : a.det ≠ 0) {x : ℕ} (hax : Hit d a x) (hbx : Hit d b x) :
    Hit d (a⁻¹ * b) 0 := by
  intro j hj
  haveI := Fact.mk (hS j hj)
  rw [lpt_zero d hB j hj]
  have key : ∀ X Y : M2, LEq (d.S.getD j 0) (a * X) Y → LEq (d.S.getD j 0) (b * X) Y →
      LEq (d.S.getD j 0) (a⁻¹ * b * X) X := by
    intro X Y h1 h2
    have := (h2.trans h1.symm).mul_left a⁻¹
    rwa [← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr ha), Matrix.one_mul] at this
  exact ⟨key _ _ (hax j hj).1 (hbx j hj).1, key _ _ (hax j hj).2 (hbx j hj).2⟩

theorem hit_unique (hg : Good d) {K : M2} {o : ℕ} (ho : o < d.O.length) (hO : 0 < d.O.length)
    (h0 : Hit d K 0) (ho' : Hit d K o) : ∀ j < d.S.length, lpt d o j = lpt d 0 j := by
  intro j hj
  haveI := Fact.mk (hS j hj)
  have n1 := lpt_nf d hg o ho j hj
  have n0 := lpt_nf d hg 0 hO j hj
  have e1 := latt_inj n1.1 n0.1 (((ho' j hj).1.symm).trans (h0 j hj).1)
  have e2 := latt_inj n1.2 n0.2 (((ho' j hj).2.symm).trans (h0 j hj).2)
  exact Prod.ext e1 e2

end Hit

theorem base_sem {n h : ℕ} {d : CD} (hb : baseOK n h d = true) (j : ℕ) (hj : j < d.S.length) :
    d.base.getD j (dV, dV) =
        (dV, ⟨-((vpN (d.S.getD j 0) (n / h + 1) (n / h) : ℕ) : ℤ), 0, 0⟩) ∧
      d.dl1.getD j dV = ⟨((vpN (d.S.getD j 0) (h + 1) h : ℕ) : ℤ), 0, 0⟩ := by
  simp only [baseOK, List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq] at hb
  exact hb j hj

/-- `Γ₀(m)` fixes the base point. -/
theorem g0_hit {n h : ℕ} {d : CD} (hS : SPrime d) (hB : chkB d = true)
    (hb : baseOK n h d = true) (hm : 0 < n / h) {g : M2} (hg : g ∈ G0sc (n / h)) : Hit d g 0 := by
  intro j hj
  haveI := Fact.mk (hS j hj)
  rw [lpt_zero d hB j hj, (base_sem hb j hj).1, vpN_fact _ _ hm.ne']
  obtain ⟨h1, h2⟩ := g0_fix (n / h) g hg (d.S.getD j 0)
  exact ⟨by rw [latt_dV, Matrix.mul_one]; exact h1, h2⟩

/-- The stabiliser of the base point in `OffS` is `Γ₀(m)` up to scalars. -/
theorem stab_hit {n h : ℕ} {d : CD} (hS : SPrime d) (hB : chkB d = true)
    (hb : baseOK n h d = true) (hm : 0 < n / h)
    (hSm : ∀ q : ℕ, q.Prime → q ∣ n / h → q ∈ d.S) {y : M2} (hy : OffS d.S y)
    (hy0 : Hit d y 0) : y ∈ G0sc (n / h) := by
  apply stab_G0 (n / h) hm d.S hSm y hy
  intro q hq hqp
  obtain ⟨j, hj, rfl⟩ := idx_of_mem hq
  haveI := Fact.mk hqp
  have h0 := hy0 j hj
  rw [lpt_zero d hB j hj, (base_sem hb j hj).1, vpN_fact _ _ hm.ne'] at h0
  obtain ⟨h1, h2⟩ := h0
  rw [latt_dV, Matrix.mul_one] at h1
  exact ⟨h1, h2⟩

/-! ## `D L₁` -/

theorem latt_D (ℓ h : ℕ) [hℓ : Fact ℓ.Prime] (hh : 0 < h) :
    LEq ℓ (latt ℓ ⟨((vpN ℓ (h + 1) h : ℕ) : ℤ), 0, 0⟩) (Dh h) := by
  obtain ⟨u, hu, hpu⟩ := vpN_spec ℓ (h + 1) h (by omega) hh.ne'
  set v := vpN ℓ (h + 1) h
  have hu0 : (u : ℚ) ≠ 0 := by
    have : u ≠ 0 := by rintro rfl; rw [mul_zero] at hu; omega
    exact_mod_cast this
  have hq : (h : ℚ) = (ℓ : ℚ) ^ v * u := by exact_mod_cast hu
  refine ⟨1, one_ne_zero, !![(u : ℚ)⁻¹, 0; 0, 1], ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp
    · exact PInt.inv_natCast hpu
    · exact PInt.zero
    · exact PInt.zero
    · exact PInt.one
  · rw [Matrix.det_fin_two_of]; simp only [mul_one, mul_zero, sub_zero]
    exact (PUnit.natCast hpu).inv
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [latt, Dh, hq, Matrix.mul_apply, Fin.sum_univ_two]
    field_simp

theorem D_off {ℓ h : ℕ} [Fact ℓ.Prime] (hℓ : ¬ ℓ ∣ h) : LEq ℓ (Dh h) 1 := by
  refine ⟨1, one_ne_zero, Dh h, ?_, ?_, by simp⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [Dh]
    · exact PInt.natCast h
    · exact PInt.zero
    · exact PInt.zero
    · exact PInt.one
  · rw [Dh, Matrix.det_fin_two_of]; simp only [mul_one, mul_zero, sub_zero]
    exact PUnit.natCast hℓ

theorem Dh_det {h : ℕ} (hh : 0 < h) : (Dh h).det ≠ 0 := by
  rw [Dh, Matrix.det_fin_two_of]; simp only [mul_one, mul_zero, sub_zero]
  exact_mod_cast hh.ne'

/-! ## The generic theorem -/

theorem getD_map_p (fss : List FS) (j : ℕ) (hj : j < fss.length) :
    (fss.map FS.p).getD j 0 = (fss.getD j ⟨0, 0, 0, [], []⟩).p := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem hj]
  rfl

theorem getD_mem_nat {S : List ℕ} {j : ℕ} (hj : j < S.length) : S.getD j 0 ∈ S := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; exact List.getElem_mem _

/-- **Classification at one `(n, h)`.** -/
theorem classify_generic (n h : ℕ) (fss : List FS) (ds : List CD) (gss : List (List Mat))
    (hnh : nhOK n h fss = true) (hcen : centresOK fss ds = true)
    (hfsg : fsgAll (n / h) fss gss = true) (hds : ∀ d ∈ ds, CentreOK n h fss d)
    (G : Set M2) (hG : GHyp (n / h) h G) :
    ∃ d ∈ ds, (∀ g ∈ G, ∀ j < d.S.length, FixSet (d.S.getD j 0) g (d.centre.getD j [])) ∧
      (∀ g ∈ G, ∃ o < d.O.length, Hit d g o) ∧
      ∃ J ∈ d.L, ∀ o < d.O.length, ((∃ g ∈ G, Hit d g o) ↔ o ∈ J) := by
  set m := n / h with hmdef
  set S := fss.map FS.p with hSdef
  -- arithmetic of `(n, h)`
  simp only [nhOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    List.contains_iff_mem] at hnh
  obtain ⟨⟨⟨⟨⟨hn, hh⟩, hmod⟩, hmp⟩, hnd⟩, hsm⟩ := hnh
  have hhn : h ∣ n := Nat.dvd_of_mod_eq_zero hmod
  have hm : 0 < m := Nat.div_pos (Nat.le_of_dvd hn hhn) hh
  have hmn : m ∣ n := Nat.div_dvd_of_dvd hhn
  have hSp : ∀ q ∈ S, q.Prime := fun q hq => (mp_all q (hmp q hq)).1
  have hSn : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ n → ℓ ∈ S := fun ℓ hℓ hd => by
    by_contra hS; exact smoothB_spec hSp hsm ℓ hℓ hS hd
  have hSm : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ m → ℓ ∈ S := fun ℓ hℓ hd => hSn ℓ hℓ (hd.trans hmn)
  have hSh : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ h → ℓ ∈ S := fun ℓ hℓ hd => hSn ℓ hℓ (hd.trans hhn)
  -- centre selection
  simp only [fsgAll, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hfsg
  obtain ⟨hlen, hfs⟩ := hfsg
  have hsel : ∀ j < fss.length, ∃ c ∈ (fss.getD j ⟨0, 0, 0, [], []⟩).cands,
      ∀ g ∈ G, FixSet (fss.getD j ⟨0, 0, 0, [], []⟩).p g c := by
    intro j hj
    have hpj : (fss.getD j ⟨0, 0, 0, [], []⟩).p.Prime := by
      rw [← getD_map_p fss j hj]
      exact hSp _ (getD_mem_nat (by rw [List.length_map]; exact hj))
    haveI := Fact.mk hpj
    obtain ⟨h1, h2⟩ := hfs j hj
    exact centre_at hG _ _ h1 h2
  obtain ⟨cs, hcs, hcslen, hcsfix⟩ := prods_mem fss _ hsel
  simp only [centresOK, beq_iff_eq] at hcen
  rw [← hcen] at hcs
  obtain ⟨d, hd, hdc⟩ := List.mem_map.mp hcs
  have hok := hds d hd
  obtain ⟨⟨sig, hsig⟩, ⟨kws, hkw⟩, ⟨ws, hws⟩⟩ := And.intro hok.sig (And.intro hok.kw hok.real)
  have hext := hok.extra
  simp only [extraOK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hext
  obtain ⟨⟨hdS, hO⟩, hshape⟩ := hext
  have hdlen : d.S.length = fss.length := by rw [hdS, List.length_map]
  have hS : SPrime d := fun j hj => hSp _ (by rw [hSdef, ← hdS]; exact getD_mem_nat hj)
  have hchk := hok.chk
  have hg := good_of d hchk hok.well
  have hc := hchk
  simp only [chkCentre, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨hfx, -⟩, -⟩, hB⟩, hoplen⟩, -⟩, hFw⟩, -⟩ := hc
  have hdSm : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ m → ℓ ∈ d.S := fun ℓ hℓ hd' => by rw [hdS]; exact hSm ℓ hℓ hd'
  have hoff : ∀ g ∈ G, OffS d.S g := offS_G hG d.S hdSm
  have hfixC : ∀ g ∈ G, ∀ j < d.S.length, FixSet (d.S.getD j 0) g (d.centre.getD j []) := by
    intro g hgG j hj
    rw [hdc, hdS, getD_map_p fss j (by omega)]
    exact hcsfix j (by omega) g hgG
  have hun : ∀ j < d.S.length, ¬ (d.S.getD j 0) ∣ CentreData.unitOf (d.S.getD j 0) ∧
      EdgeGen.primCheck (d.S.getD j 0) (CentreData.unitOf (d.S.getD j 0)) = true := by
    intro j hj
    have := mp_all _ (hmp _ (by rw [← hdS]; exact getD_mem_nat hj))
    exact this.2
  -- orbit inclusion
  have horb : ∀ g ∈ G, ∃ o < d.O.length, Hit d g o := by
    intro g hgG
    obtain ⟨o', ho', hP⟩ := orbit_closed d hg sig hsig hok.well hfx hS (by rw [hdS]; exact hnd)
      hun g (hoff g hgG) (hfixC g hgG) 0 hO
    exact ⟨o', ho', fun j hj => by rw [← lpt_zero d hB j hj]; exact hP j hj⟩
  refine ⟨d, hd, hfixC, horb, ?_⟩
  -- the relation
  have hstab : ∀ y : M2, OffS d.S y → Hit d y 0 → y ∈ G :=
    fun y hy hy0 => hG.gamma0 (stab_hit hS hB hok.base hm hdSm hy hy0)
  set R : ℕ → ℕ → Prop := fun x y => x = y ∨ (x < d.O.length ∧ y < d.O.length ∧
    ∃ a b : M2, OffS d.S a ∧ OffS d.S b ∧ Hit d a x ∧ Hit d b y ∧ a⁻¹ * b ∈ G) with hR
  have hR0 : ∀ x < d.O.length, (R 0 x ↔ ∃ g ∈ G, Hit d g x) := by
    intro x hx
    constructor
    · rintro (rfl | ⟨-, -, a, b, ha, hb, ha0, hbx, hab⟩)
      · exact ⟨1, hG.one, hit_one d hS hB⟩
      · have haG := hstab a ha ha0
        have e : b = a * (a⁻¹ * b) := by
          rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ha.1.ne'),
            Matrix.one_mul]
        exact ⟨b, by rw [e]; exact hG.mul _ haG _ hab, hbx⟩
    · rintro ⟨g, hgG, hgx⟩
      exact Or.inr ⟨hO, hx, 1, g, OffS.one _, hoff g hgG, hit_one d hS hB, hgx,
        by rw [inv_one, Matrix.one_mul]; exact hgG⟩
  have hInv : BlockCert.InvEq d.operm R := by
    refine ⟨fun a => Or.inl rfl, ?_, ?_, ?_⟩
    · rintro x y (rfl | ⟨hx, hy, a, b, ha, hb, hax, hby, hab⟩)
      · exact Or.inl rfl
      · refine Or.inr ⟨hy, hx, b, a, hb, ha, hby, hax, ?_⟩
        have := hG.inv _ hab
        rwa [Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _
          (isUnit_iff_ne_zero.mpr ha.1.ne')] at this
    · rintro x y z (rfl | ⟨hx, hy, a, b, ha, hb, hax, hby, hab⟩)
        (rfl | ⟨hy', hz, b', c, hb', hc', hb'y, hcz, hbc⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨hy', hz, b', c, hb', hc', hb'y, hcz, hbc⟩
      · exact Or.inr ⟨hx, hy, a, b, ha, hb, hax, hby, hab⟩
      · refine Or.inr ⟨hx, hz, a, c, ha, hc', hax, hcz, ?_⟩
        have hbb : b⁻¹ * b' ∈ G :=
          hstab _ (hb.inv.mul hb') (hit_quot d hS hB hb.1.ne' hby hb'y)
        have hbu := isUnit_iff_ne_zero.mpr hb.1.ne'
        have hb'u := isUnit_iff_ne_zero.mpr hb'.1.ne'
        have e : (a⁻¹ * b) * ((b⁻¹ * b') * (b'⁻¹ * c)) = a⁻¹ * c := by
          rw [Matrix.mul_assoc, ← Matrix.mul_assoc b, ← Matrix.mul_assoc b,
            Matrix.mul_nonsing_inv _ hbu, Matrix.one_mul, ← Matrix.mul_assoc b',
            Matrix.mul_nonsing_inv _ hb'u, Matrix.one_mul]
        rw [← e]
        exact hG.mul _ hab _ (hG.mul _ hbb _ hbc)
    · intro P hP x y hxy
      obtain ⟨gi, hgi, rfl⟩ := List.mem_iff_getElem.mp hP
      have hgi' : gi < d.gens.length := by rw [← hoplen]; exact hgi
      have hPe : d.operm[gi] = d.operm.getD gi [] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hgi]; rfl
      rw [hPe]
      simp only [realCentre, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
        List.mem_range] at hws
      obtain ⟨hrpos, hrsm, hrtab⟩ := realGen_sem d gi _ (hws.2 gi hgi')
      set W := matQ (ws.getD gi (1, 0, 0, 1))
      have hWoff : OffS d.S W := int_offS (fun q hq => by
        obtain ⟨j, hj, rfl⟩ := idx_of_mem hq; exact hS j hj) _ hrpos hrsm
      have hstep : ∀ o < d.O.length, ∀ j < d.S.length,
          PEq (d.S.getD j 0) W (lpt d o j) (lpt d (BlockCert.ap (d.operm.getD gi []) o) j) := by
        intro o ho j hj
        haveI := Fact.mk (hS j hj)
        rw [(perm_sem d gi (hg.perm gi hgi') o ho j hj).2]
        exact (hrtab j hj inferInstance).1 _ (hg.orng o ho j hj)
      rcases hxy with rfl | ⟨hx, hy, a, b, ha, hb, hax, hby, hab⟩
      · exact Or.inl rfl
      · refine Or.inr ⟨perm_lt d gi (hg.perm gi hgi') x hx, perm_lt d gi (hg.perm gi hgi') y hy,
          W * a, W * b, hWoff.mul ha, hWoff.mul hb,
          fun j hj => by haveI := Fact.mk (hS j hj); exact (hax j hj).comp (hstep x hx j hj),
          fun j hj => by haveI := Fact.mk (hS j hj); exact (hby j hj).comp (hstep y hy j hj), ?_⟩
        rw [Matrix.mul_inv_rev, Matrix.mul_assoc, ← Matrix.mul_assoc W⁻¹ W b,
          Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hWoff.1.ne'), Matrix.one_mul]
        exact hab
  -- forbidden points
  have hF : ∀ w ∈ d.Fw, ¬ R 0 w.1 := by
    rintro ⟨o, oM, wd⟩ hw hR0o
    have hfw := hFw _ hw
    have hwo : o < d.O.length := by
      simp only [chkFwOne, Bool.and_eq_true, decide_eq_true_eq] at hfw; exact hfw.1
    obtain ⟨g, hgG, hgx⟩ := (hR0 o hwo).mp hR0o
    have inG : ∀ X : M2, OffS d.S X → Hit d X o → X ∈ G := by
      intro X hX hXh
      have h1 : X⁻¹ * g ∈ G := hstab _ (hX.inv.mul (hoff g hgG)) (hit_quot d hS hB hX.1.ne' hXh hgx)
      have e : X = g * (X⁻¹ * g)⁻¹ := by
        rw [Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hX.1.ne'),
          ← Matrix.mul_assoc,
          Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hoff g hgG).1.ne'), Matrix.one_mul]
      rw [e]; exact hG.mul _ hgG _ (hG.inv _ h1)
    have hdSp : ∀ q ∈ d.S, q.Prime := fun q hq => by
      obtain ⟨j, hj, rfl⟩ := idx_of_mem hq; exact hS j hj
    cases oM with
    | some M =>
      have hsh := hshape _ hw
      obtain ⟨q0, b0, c0, e0⟩ := M
      simp only [fwShape, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hsh
      obtain ⟨⟨⟨⟨hb1, hc0⟩, he0⟩, hq1⟩, hsmM⟩ := hsh
      subst hb1 hc0 he0
      have hdetM : detM (q0, 1, 0, q0) = q0 * q0 := by simp [detM]
      have hpos : 0 < detM (q0, 1, 0, q0) := by rw [hdetM]; nlinarith
      have hMoff := int_offS hdSp _ hpos hsmM
      simp only [chkFwOne, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        List.mem_range, beq_iff_eq] at hfw
      have hMhit : Hit d (matQ (q0, 1, 0, q0)) o := by
        intro j hj
        haveI := Fact.mk (hS j hj)
        have e := (hfw.2 j hj).2
        simp only [lact] at e
        rw [← e]
        exact ⟨act_LEq _ hpos.ne' _, act_LEq _ hpos.ne' _⟩
      have hMG := inG _ hMoff hMhit
      have hq0 : (q0 : ℚ) ≠ 0 := by have : (0 : ℤ) < q0 := by omega
                                    exact_mod_cast this.ne'
      have hT : ((q0 : ℚ)⁻¹ • (1 : M2)) * matQ (q0, 1, 0, q0) = !![1, (q0 : ℚ)⁻¹; 0, 1] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [matQ, hq0]
      have hTG := hG.mul _ (hG.gamma0 (g0_scalar _ (inv_ne_zero hq0))) _ hMG
      rw [hT] at hTG
      obtain ⟨z, hz⟩ := hG.width _ hTG
      have hq1' : (1 : ℚ) < q0 := by exact_mod_cast hq1
      have hlt : (q0 : ℚ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq1'
      have hgt : (0 : ℚ) < (q0 : ℚ)⁻¹ := inv_pos.mpr (by linarith)
      rw [hz] at hlt hgt
      have h1 : z < 1 := by exact_mod_cast hlt
      have h2 : 0 < z := by exact_mod_cast hgt
      omega
    | none =>
      obtain ⟨i, hi, hie⟩ := List.mem_iff_getElem.mp hw
      have hk := hkw
      simp only [CentreData.kwOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
        List.mem_range] at hk
      have hki := hk.2 i hi
      have hFi : d.Fw.getD i (0, none, []) = (o, none, wd) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, hie]; rfl
      rw [hFi] at hki
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
        beq_iff_eq, List.any_eq_true, bne_iff_ne, ne_eq] at hki
      obtain ⟨⟨⟨hKpos, hKsm⟩, hKall⟩, ⟨j0, hj0, hne⟩⟩ := hki
      set K := kws.getD i (1, 0, 0, 1)
      have hKoff := int_offS hdSp _ hKpos hKsm
      have hKhit : Hit d (matQ K) o := by
        intro j hj
        haveI := Fact.mk (hS j hj)
        have e := (hKall j hj).1.2
        simp only [lact] at e
        rw [← e]
        exact ⟨act_LEq _ hKpos.ne' _, act_LEq _ hKpos.ne' _⟩
      have hKG := inG _ hKoff hKhit
      -- `K` fixes `D L₁` at every prime
      have hKD : ∀ ℓ : ℕ, ℓ.Prime → LEq ℓ (matQ K * Dh h) (Dh h) := by
        intro ℓ hℓ
        haveI := Fact.mk hℓ
        by_cases hℓS : ℓ ∈ d.S
        · obtain ⟨j, hj, rfl⟩ := idx_of_mem hℓS
          have e := (hKall j hj).2
          rw [(base_sem hok.base j hj).2] at e
          have h1 := act_LEq (p := d.S.getD j 0) K hKpos.ne'
            ⟨((vpN (d.S.getD j 0) (h + 1) h : ℕ) : ℤ), 0, 0⟩
          rw [e] at h1
          have hLD := latt_D (d.S.getD j 0) h hh
          exact ((hLD.symm.mul_left _).trans h1).trans hLD
        · have hK1 := hKoff.2 ℓ hℓ hℓS
          have hD1 := D_off (ℓ := ℓ) (fun hd => hℓS (by rw [hdS]; exact hSh ℓ hℓ hd))
          have h1 := hD1.mul_left (matQ K)
          rw [Matrix.mul_one] at h1
          exact (h1.trans hK1).trans hD1.symm
      have hDu := isUnit_iff_ne_zero.mpr (Dh_det hh)
      set Y := (Dh h)⁻¹ * (matQ K * Dh h) with hY
      have hYdet : Y.det = (matQ K).det := by
        rw [hY, Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
        field_simp [Dh_det hh]
      have hYoff : OffS [] Y := ⟨by rw [hYdet]; exact hKoff.1, fun ℓ hℓ _ => by
        haveI := Fact.mk hℓ
        have := (hKD ℓ hℓ).mul_left (Dh h)⁻¹
        rwa [Matrix.nonsing_inv_mul _ hDu] at this⟩
      obtain ⟨c, hc, γ, hγi, hγd, -, hYe⟩ := stab_G0 1 one_pos [] (fun q hq hd => absurd
        (Nat.le_of_dvd one_pos hd) (by have := hq.two_le; omega)) Y hYoff
        (fun q hq => absurd hq List.not_mem_nil)
      have hKDe : matQ K * Dh h = c • (Dh h * γ) := by
        have : matQ K * Dh h = Dh h * Y := by
          rw [hY, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hDu, Matrix.one_mul]
        rw [this, hYe, Matrix.mul_smul]
      have hKg0 := hG.dl1 _ hKG ⟨c, hc, γ, hγi, hγd, hKDe⟩
      have hK0 := g0_hit hS hB hok.base hm hKg0
      have hu := hit_unique d hS hB hg hwo hO hK0 hKhit j0 hj0
      apply hne
      rw [hu, lpt_zero d hB j0 hj0]
  obtain ⟨J, hJ, hJR⟩ := centre_complete d hchk R hInv hF
  exact ⟨J, hJ, fun o ho => (hR0 o ho).symm.trans (hJR o ho)⟩

/-- Assemble `CentreOK` from the separately kernel-checked facts of one centre. -/
theorem centreOK_of {n h : ℕ} {fss : List FS} {d : CD} {m' : ℕ} {al : List (ℕ × Mat × ℕ)}
    {fl : List Bool} {sig kws ws : List Mat}
    (h1 : (baseOK n h d && chkCentre d && chkAL m' d al && alFlags d al == fl) = true)
    (h2 : (CentreData.sigOK d sig && CentreData.kwOK d kws) = true)
    (h3 : CentreData.wellOK d = true) (h4 : realCentre d ws = true) (h5 : extraOK fss d = true) :
    CentreOK n h fss d := by
  simp only [Bool.and_eq_true] at h1 h2
  exact ⟨h1.1.1.1, h1.1.1.2, ⟨sig, h2.1⟩, ⟨kws, h2.2⟩, h3, ⟨ws, h4⟩, h5⟩

/-- `centreOK_of` for centres whose `chkCentre` was checked in pieces. -/
theorem centreOK_of' {n h : ℕ} {fss : List FS} {d : CD} {m' : ℕ} {al : List (ℕ × Mat × ℕ)}
    {fl : List Bool} {sig kws ws : List Mat}
    (h0 : (baseOK n h d && chkAL m' d al && alFlags d al == fl) = true)
    (h1 : chkCentre d = true)
    (h2 : (CentreData.sigOK d sig && CentreData.kwOK d kws) = true)
    (h3 : CentreData.wellOK d = true) (h4 : realCentre d ws = true) (h5 : extraOK fss d = true) :
    CentreOK n h fss d := by
  simp only [Bool.and_eq_true] at h0 h2
  exact ⟨h0.1.1, h1, ⟨sig, h2.1⟩, ⟨kws, h2.2⟩, h3, ⟨ws, h4⟩, h5⟩

end MonsterCN.Assembly
