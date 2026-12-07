import MonsterCN.Mask

/-!
# Cusp widths of a classified block (paper step 11)

At the cusp `1/k` of `G_g`, the translations `γ_k T^x γ_k⁻¹` (`γ_k = (1 0; k 1)`) that lie in `G_g`
form a subgroup `X_k ⊆ ℚ`. The link certificate (`Link.wOK`) gives a witness `r` and checks, on the
base point of the block, that `w_N/r ∈ X_k` and `w_N/(r p) ∉ X_k` for every prime `p` of `S`
(`w_N = nh / gcd(k², nh)`). Here we prove what this means:

* `inX_iff` — **block–subgroup correspondence**: for an integer matrix `g` of positive determinant
  whose primes lie in `S`, the certificate test `Link.inX` (`g b₀ ∈ J`) holds iff `g ∈ D G_g D⁻¹`;
* `gmat_mem` — `Link.gmat` is `h r · D γ_k T^{w_N/r} γ_k⁻¹ D⁻¹`;
* `pint_ctrans` — elements of `X_k` are integral at every prime outside `S` (root of the tree);
* `width_of_wOK` — **`X_k = (w_N/r)·ℤ`**, i.e. `w_N / r` is the width of `G_g` at `1/k` (`IsWidth`);
* `rhoList_ok` — the certificate's `ρ` list is `ρ_k = 1 − 1/(h w_k)` (reduced) at the pole cusps
  `k < n`, given the positivity and lattice conditions on `ρ_k`.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace MonsterCN.Width

open MonsterCN.Tree MonsterCN.TreeSpec MonsterCN.Link MonsterCN.Classify MonsterCN.Assembly
  MonsterCN.GZ MonsterCN.Mask MonsterCN.FSComplete

/-! ## The translations at the cusp `1/k` -/

/-- `γ_k T^x γ_k⁻¹`, `γ_k = (1 0; k 1)` -/
def ctrans (k : ℕ) (x : ℚ) : M2 := !![1 - k * x, x; -((k : ℚ) * k * x), 1 + k * x]

theorem ctrans_mul (k : ℕ) (x y : ℚ) : ctrans k x * ctrans k y = ctrans k (x + y) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [ctrans, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem ctrans_zero (k : ℕ) : ctrans k 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [ctrans]

theorem ctrans_det (k : ℕ) (x : ℚ) : (ctrans k x).det = 1 := by
  rw [Matrix.det_fin_two]; simp [ctrans]; ring

theorem ctrans_inv (k : ℕ) (x : ℚ) : (ctrans k x)⁻¹ = ctrans k (-x) :=
  Matrix.inv_eq_left_inv (by rw [ctrans_mul, neg_add_cancel, ctrans_zero])

/-- `X_k = {x : γ_k T^x γ_k⁻¹ ∈ G_g}` -/
def Xg {h : ℕ} (hh : 0 < h) (f : ℂ → ℂ) (k : ℕ) : AddSubgroup ℚ where
  carrier := {x | ctrans k x ∈ Moon.Gg f h}
  add_mem' := fun {a b} ha hb => by
    simp only [Set.mem_setOf_eq] at *; rw [← ctrans_mul]; exact Moon.Gg_mul hh ha hb
  zero_mem' := by simp only [Set.mem_setOf_eq]; rw [ctrans_zero]; exact Moon.Gg_one
  neg_mem' := fun {a} ha => by
    simp only [Set.mem_setOf_eq] at *; rw [← ctrans_inv]; exact Moon.Gg_inv hh ha

/-- A subgroup of `ℚ` containing `w ≠ 0` but no `w/p` (`p` prime) is `wℤ`. -/
theorem gen_of (X : AddSubgroup ℚ) {w : ℚ} (hw0 : w ≠ 0) (hw : w ∈ X)
    (hp : ∀ p : ℕ, p.Prime → w / p ∉ X) (x : ℚ) : x ∈ X ↔ ∃ z : ℤ, x = z * w := by
  constructor
  · intro hx
    set q := x / w with hq
    have hxq : x = q * w := by rw [hq, div_mul_cancel₀ _ hw0]
    by_cases hd : q.den = 1
    · refine ⟨q.num, ?_⟩
      rw [hxq]
      congr 1
      exact (Rat.intCast_num_of_den_eq_one hd).symm
    · exfalso
      set b := q.den with hbdef
      have hpp : b.minFac.Prime := Nat.minFac_prime hd
      obtain ⟨c, hc⟩ := Nat.minFac_dvd b
      have hcop : IsCoprime q.num (b : ℤ) := by
        rw [Int.isCoprime_iff_gcd_eq_one]
        simpa [Int.gcd] using q.reduced
      obtain ⟨u, v, huv⟩ := hcop
      have hb0 : (b : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
      have h1 : (u : ℚ) * x + v * w = w / b := by
        have hq' : q = q.num / b := (Rat.num_div_den q).symm
        have e := congrArg (Int.cast : ℤ → ℚ) huv
        push_cast at e
        rw [hxq, hq']
        field_simp
        first | linear_combination e | linear_combination w * e | linear_combination (w - 1) * e
      apply hp _ hpp
      have hm : (c : ℤ) • ((u : ℤ) • x + (v : ℤ) • w) ∈ X :=
        X.zsmul_mem (X.add_mem (X.zsmul_mem hx u) (X.zsmul_mem hw v)) c
      convert hm using 1
      simp only [zsmul_eq_mul, Int.cast_natCast]
      rw [h1]
      have hc0 : (c : ℚ) ≠ 0 := by
        rintro h0
        have : c = 0 := by exact_mod_cast h0
        rw [this, mul_zero] at hc
        exact q.den_nz hc
      have hp0 : (b.minFac : ℚ) ≠ 0 := by exact_mod_cast hpp.ne_zero
      rw [show (b : ℚ) = b.minFac * c by exact_mod_cast hc]
      field_simp
  · rintro ⟨z, rfl⟩
    rw [← zsmul_eq_mul]; exact X.zsmul_mem hw z

/-- **The width at the cusp `1/k`**: `γ_k T^x γ_k⁻¹ ∈ G_g ⟺ x ∈ wℤ`, `w > 0`. -/
def IsWidth (f : ℂ → ℂ) (h k : ℕ) (w : ℚ) : Prop :=
  0 < w ∧ ∀ x : ℚ, ctrans k x ∈ Moon.Gg f h ↔ ∃ z : ℤ, x = z * w

theorem IsWidth.unique {f : ℂ → ℂ} {h k : ℕ} {w w' : ℚ} (h1 : IsWidth f h k w)
    (h2 : IsWidth f h k w') : w = w' := by
  obtain ⟨z, hz⟩ := (h2.2 w).mp ((h1.2 w).mpr ⟨1, by simp⟩)
  obtain ⟨z', hz'⟩ := (h1.2 w').mp ((h2.2 w').mpr ⟨1, by simp⟩)
  have hzz : (z : ℚ) * z' = 1 := by
    apply mul_left_cancel₀ h1.1.ne'
    calc w * ((z : ℚ) * z') = z * (z' * w) := by ring
      _ = w := by rw [← hz', ← hz]
      _ = w * 1 := (mul_one w).symm
  have hz0 : (0 : ℚ) ≤ z := by
    by_contra hneg
    push_neg at hneg
    have : w ≤ 0 := by rw [hz]; exact mul_nonpos_of_nonpos_of_nonneg hneg.le h2.1.le
    linarith [h1.1]
  have hz1 : z = 1 :=
    Int.eq_one_of_mul_eq_one_right (by exact_mod_cast hz0) (by exact_mod_cast hzz)
  rw [hz, hz1]; simp

open Classical in
/-- the width `w_k` of `G_g` at `1/k` (`0` if `X_k` is not cyclic) -/
noncomputable def widthOf (f : ℂ → ℂ) (h k : ℕ) : ℚ :=
  if hw : ∃ w, IsWidth f h k w then hw.choose else 0

theorem widthOf_eq {f : ℂ → ℂ} {h k : ℕ} {w : ℚ} (hw : IsWidth f h k w) : widthOf f h k = w := by
  have he : ∃ w, IsWidth f h k w := ⟨w, hw⟩
  rw [widthOf, dif_pos he]; exact he.choose_spec.unique hw

/-! ## Integrality outside `S` -/

theorem pint_of_leq_one {ℓ : ℕ} [Fact ℓ.Prime] {M : M2} (hM : LEq ℓ M 1) (hd : M.det = 1)
    (i j : Fin 2) : PInt ℓ (M i j) := by
  obtain ⟨c, hc, U, hU, hdU, rfl⟩ := hM
  rw [Matrix.one_mul] at hd ⊢
  have hdet : c ^ 2 * U.det = 1 := by rw [Matrix.det_smul] at hd; simpa using hd
  have hc2 : PUnit ℓ (c ^ 2) := by
    have : c ^ 2 = U.det⁻¹ := by
      calc c ^ 2 = c ^ 2 * U.det * U.det⁻¹ := (mul_inv_cancel_right₀ hdU.1 _).symm
        _ = U.det⁻¹ := by rw [hdet, one_mul]
    rw [this]; exact hdU.inv
  have := PUnit.of_sq hc2
  simp only [Matrix.smul_apply, smul_eq_mul]
  exact this.2.1.mul (hU i j)

theorem not_pint_div {p : ℕ} (hp : p.Prime) (a : ℕ) (ha : ¬ p ∣ a) : ¬ PInt p ((a : ℚ) / p) := by
  intro H
  have hcop : Nat.Coprime (a : ℤ).natAbs (p : ℤ).natAbs := by
    simp only [Int.natAbs_natCast]
    exact Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).mpr ha)
  have := Rat.den_div_eq_of_coprime (a := (a : ℤ)) (b := (p : ℤ)) (by exact_mod_cast hp.pos) hcop
  have h2 : (((a : ℤ) : ℚ) / ((p : ℤ) : ℚ)).den = p := by exact_mod_cast this
  push_cast at h2
  exact H (by rw [h2])

theorem conj_ctrans {h : ℕ} (hh : 0 < h) {G : Set M2} {k : ℕ} {x : ℚ} :
    Dh h * ctrans k x * Di h ∈ conjD h G ↔ ctrans k x ∈ G := by
  show (Dh h)⁻¹ * (Dh h * ctrans k x * Di h) * Dh h ∈ G ↔ _
  rw [Dinv hh]
  simp only [Matrix.mul_assoc]
  rw [Di_mul_D hh, Matrix.mul_one, ← Matrix.mul_assoc, Di_mul_D hh, Matrix.one_mul]

/-- **Integrality.** `X_k ⊆ ℤ_(ℓ)` for every prime `ℓ ∉ S` (`G'` fixes the root of the tree at `ℓ`). -/
theorem pint_ctrans {n h : ℕ} (hh : 0 < h) (hhn : h ∣ n) {S : List ℕ}
    (hSn : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ n → ℓ ∈ S) {G : Set M2} (hG : GHyp (n / h) h (conjD h G))
    {k : ℕ} {x : ℚ} (hx : ctrans k x ∈ G) (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓS : ℓ ∉ S) : PInt ℓ x := by
  haveI := Fact.mk hℓ
  have hSm : ∀ q : ℕ, q.Prime → q ∣ n / h → q ∈ S := fun q hq hd =>
    hSn q hq (hd.trans (Nat.div_dvd_of_dvd hhn))
  have hM : Dh h * ctrans k x * Di h ∈ conjD h G := (conj_ctrans hh).mpr hx
  have hL := (offS_G hG S hSm _ hM).2 ℓ hℓ hℓS
  have hd : (Dh h * ctrans k x * Di h).det = 1 := by rw [conj_up_det hh, ctrans_det]
  have h01 := pint_of_leq_one hL hd 0 1
  rw [conj_up hh] at h01
  simp only [ctrans, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons] at h01
  have hh' : ¬ ℓ ∣ h := fun hd => hℓS (hSn ℓ hℓ (hd.trans hhn))
  have := h01.mul (PInt.inv_natCast hh')
  have hq : (h : ℚ) ≠ 0 := by exact_mod_cast hh.ne'
  rwa [mul_assoc, mul_inv_cancel₀ hq, mul_one] at this

/-! ## The certificate's matrices -/

theorem gmat_eq {h : ℕ} (hh : 0 < h) (k wN r : ℕ) (hr : 0 < r) :
    matQ (gmat k h wN r) = ((h * r : ℕ) : ℚ) • (Dh h * ctrans k ((wN : ℚ) / r) * Di h) := by
  rw [conj_up hh]
  have hr' : (r : ℚ) ≠ 0 := by exact_mod_cast hr.ne'
  have hh' : (h : ℚ) ≠ 0 := by exact_mod_cast hh.ne'
  ext i j; fin_cases i <;> fin_cases j <;> simp [matQ, gmat, ctrans] <;> field_simp <;> ring

theorem gmat_mem {h : ℕ} (hh : 0 < h) {G : Set M2} (hsm : ∀ g ∈ G, ∀ c : ℚ, c ≠ 0 → c • g ∈ G)
    (k wN r : ℕ) (hr : 0 < r) :
    matQ (gmat k h wN r) ∈ conjD h G ↔ ctrans k ((wN : ℚ) / r) ∈ G := by
  have hc : ((h * r : ℕ) : ℚ) ≠ 0 := by
    have : 0 < h * r := Nat.mul_pos hh hr
    exact_mod_cast this.ne'
  rw [gmat_eq hh k wN r hr, ← conj_ctrans hh (G := G)]
  simp only [conjD, Set.mem_setOf_eq, Matrix.mul_smul, Matrix.smul_mul]
  constructor
  · intro H
    have := hsm _ H _ (inv_ne_zero hc)
    rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
  · intro H; exact hsm _ H _ hc

theorem detM_gmat (k h wN r : ℕ) : detM (gmat k h wN r) = ((h * r : ℕ) : ℤ) ^ 2 := by
  simp only [detM, gmat]; push_cast; ring

theorem int_offS' {S : List ℕ} (G : Mat) (hpos : 0 < detM G)
    (hsm : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∉ S → ¬ ℓ ∣ (detM G).natAbs) : OffS S (matQ G) := by
  refine ⟨by rw [matQ_det]; exact_mod_cast hpos, fun ℓ hℓ hℓS => ?_⟩
  haveI := Fact.mk hℓ
  refine ⟨1, one_ne_zero, matQ G, ?_, ?_, by simp⟩
  · intro i j; fin_cases i <;> fin_cases j <;> simp [matQ] <;> exact PInt.intCast _
  · rw [matQ_det]; exact punit_int _ (hsm ℓ hℓ hℓS)

/-! ## Block–subgroup correspondence -/

/-- **`g b₀ ∈ J` ⟺ `g ∈ G'`** for integer matrices of positive determinant whose primes lie in
`S` (`Link.inX` tests the left side on the normal forms of the certificate). -/
theorem inX_iff {n h : ℕ} {d : CD} (hS : SPrime d) (hB : chkB d = true) (hgood : Good d)
    (hb : baseOK n h d = true) (hm : 0 < n / h) (hSm : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ n / h → ℓ ∈ d.S)
    {G' : Set M2} (hG : GHyp (n / h) h G') (hall : ∀ g ∈ G', ∃ o < d.O.length, Hit d g o)
    {J : List ℕ} (hit : ∀ o < d.O.length, (∃ g ∈ G', Hit d g o) ↔ o ∈ J)
    (hsort : sortedLt J = true) (hlen : (pick d.O 0 J).length = J.length)
    (g : Mat) (hpos : 0 < detM g) (hsm : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∉ d.S → ¬ ℓ ∣ (detM g).natAbs) :
    inX d.S ((List.range d.S.length).map fun j => d.base.getD j (dV, dV)) (pairsOf d J) g = true ↔
      matQ g ∈ G' := by
  obtain ⟨hJb, hpick⟩ := pick_spec d.O 0 J (fun o _ => Nat.zero_le o) hsort hlen
  have hdet : detM g ≠ 0 := hpos.ne'
  have key : ∀ o < d.O.length,
      ((List.range d.S.length).map fun j => (d.loc.getD j []).getD ((d.O.getD o []).getD j 0) (dV, dV)) =
        ((List.range d.S.length).map fun j => lact (d.S.getD j 0) g
          (((List.range d.S.length).map fun j => d.base.getD j (dV, dV)).getD j (dV, dV))) ↔
      Hit d (matQ g) o := by
    intro o ho
    rw [List.map_inj_left]
    simp only [List.mem_range]
    constructor
    · intro H j hj
      haveI := Fact.mk (hS j hj)
      have e := H j hj
      rw [getD_range_map _ _ _ _ hj] at e
      change lpt d o j = _ at e
      rw [e]
      exact ⟨act_LEq g hdet _, act_LEq g hdet _⟩
    · intro H j hj
      haveI := Fact.mk (hS j hj)
      rw [getD_range_map _ _ _ _ hj]
      change lpt d o j = _
      have n1 := lpt_nf d hgood o ho j hj
      apply Prod.ext
      · exact latt_inj n1.1 (act_NF g _) (((H j hj).1.symm).trans (act_LEq g hdet _))
      · exact latt_inj n1.2 (act_NF g _) (((H j hj).2.symm).trans (act_LEq g hdet _))
  unfold inX
  simp only [List.any_eq_true, beq_iff_eq, pairsOf, hpick, List.map_map, List.mem_map,
    Function.comp_def, Nat.sub_zero]
  constructor
  · rintro ⟨pt, ⟨o, hoJ, rfl⟩, he⟩
    have ho : o < d.O.length := by have := hJb o hoJ; omega
    have hgo := (key o ho).mp he
    obtain ⟨g', hg', hg'o⟩ := (hit o ho).mpr hoJ
    have hd' : g'.det ≠ 0 := (hG.det_pos g' hg').ne'
    have hq := hit_quot d hS hB hd' hg'o hgo
    have hoff : OffS d.S (g'⁻¹ * matQ g) :=
      (offS_G hG d.S hSm g' hg').inv.mul (int_offS' g hpos hsm)
    have h0 := stab_hit hS hB hb hm hSm hoff hq
    have := hG.mul g' hg' _ (hG.gamma0 h0)
    rwa [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd'),
      Matrix.one_mul] at this
  · intro hg
    obtain ⟨o, ho, hgo⟩ := hall _ hg
    exact ⟨_, ⟨o, (hit o ho).mp ⟨_, hg, hgo⟩, rfl⟩, (key o ho).mpr hgo⟩

/-! ## The width -/

/-- **The width witness of the certificate is the width.** If `Link.wOK` accepts `r` at `1/k`, then
`γ_k T^x γ_k⁻¹ ∈ G_g ⟺ x ∈ (w_N/r)ℤ`. -/
theorem width_of_wOK {n h : ℕ} {t : ℤ} {f : ℂ → ℂ} {Ztw : ℤ → ℤ → ℂ → ℂ}
    (I : Moon.Inputs n h t f Ztw) {d : CD} (hgood : Good d) (hS : SPrime d) (hB : chkB d = true)
    (hb : baseOK n h d = true) (hSn : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ n → ℓ ∈ d.S)
    (hall : ∀ g ∈ conjD h (Moon.Gg f h), ∃ o < d.O.length, Hit d g o) {J : List ℕ}
    (hit : ∀ o < d.O.length, (∃ g ∈ conjD h (Moon.Gg f h), Hit d g o) ↔ o ∈ J)
    (hsort : sortedLt J = true) (hlen : (pick d.O 0 J).length = J.length) (k r : ℕ)
    (hw : wOK d.S ((List.range d.S.length).map fun j => d.base.getD j (dV, dV)) (pairsOf d J)
      n h k r = true) :
    IsWidth f h k (((n * h / Nat.gcd (k * k) (n * h) : ℕ) : ℚ) / r) := by
  have hn := I.n_pos
  have hh := I.h_pos
  have hhn := I.h_dvd
  have hm : 0 < n / h := Nat.div_pos (Nat.le_of_dvd hn hhn) hh
  have hSm : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ n / h → ℓ ∈ d.S := fun ℓ hℓ hd =>
    hSn ℓ hℓ (hd.trans (Nat.div_dvd_of_dvd hhn))
  have hG := ghyp_of hn hh hhn (Moon.mhyp_of_inputs I)
  have hSp : ∀ q ∈ d.S, q.Prime := fun q hq => by
    obtain ⟨j, hj, rfl⟩ := idx_of_mem hq; exact hS j hj
  set wN := n * h / Nat.gcd (k * k) (n * h) with hwN
  simp only [wOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true'] at hw
  obtain ⟨⟨⟨⟨hr, hsmr⟩, -⟩, hr1⟩, hp⟩ := hw
  have hnh : 0 < n * h := Nat.mul_pos hn hh
  have hwN0 : 0 < wN := Nat.div_pos (Nat.le_of_dvd hnh (Nat.gcd_dvd_right _ _))
    (Nat.gcd_pos_of_pos_right _ hnh)
  have hnotS : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∉ d.S → ¬ ℓ ∣ h := fun ℓ hℓ hS' hd =>
    hS' (hSn ℓ hℓ (hd.trans hhn))
  have mem : ∀ s : ℕ, 0 < s → (∀ ℓ : ℕ, ℓ.Prime → ℓ ∉ d.S → ¬ ℓ ∣ s) →
      (inX d.S ((List.range d.S.length).map fun j => d.base.getD j (dV, dV)) (pairsOf d J)
        (gmat k h wN s) = true ↔ ctrans k ((wN : ℚ) / s) ∈ Moon.Gg f h) := by
    intro s hs hss
    have hpos : 0 < detM (gmat k h wN s) := by
      rw [detM_gmat]; have : 0 < h * s := Nat.mul_pos hh hs; positivity
    have hsm : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∉ d.S → ¬ ℓ ∣ (detM (gmat k h wN s)).natAbs := by
      intro ℓ hℓ hℓS hd
      rw [detM_gmat, Int.natAbs_pow, Int.natAbs_natCast] at hd
      rcases (Nat.Prime.dvd_mul hℓ).mp (hℓ.dvd_of_dvd_pow hd) with h' | h'
      · exact hnotS ℓ hℓ hℓS h'
      · exact hss ℓ hℓ hℓS h'
    rw [inX_iff hS hB hgood hb hm hSm hG hall hit hsort hlen _ hpos hsm,
      gmat_mem hh (fun g hg c hc => Moon.Gg_smul hc hg) k wN s hs]
  have hsr : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∉ d.S → ¬ ℓ ∣ r := fun ℓ hℓ hℓS =>
    smoothB_spec hSp hsmr ℓ hℓ hℓS
  have hX : ∀ x, x ∈ Xg hh f k ↔ ctrans k x ∈ Moon.Gg f h := fun x => Iff.rfl
  have hr0 : (0 : ℚ) < r := by exact_mod_cast hr
  have hwpos : (0 : ℚ) < (wN : ℚ) / r := div_pos (by exact_mod_cast hwN0) hr0
  have hwX : (wN : ℚ) / r ∈ Xg hh f k := (mem r hr hsr).mp hr1
  refine ⟨hwpos, fun x => ?_⟩
  rw [← hX, gen_of (Xg hh f k) hwpos.ne' hwX ?_ x]
  intro p hp' hpX
  rw [hX] at hpX
  by_cases hpS : p ∈ d.S
  · have hrp : 0 < r * p := Nat.mul_pos hr hp'.pos
    have e : (wN : ℚ) / r / p = (wN : ℚ) / ((r * p : ℕ) : ℚ) := by push_cast; rw [div_div]
    rw [e] at hpX
    have hss : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∉ d.S → ¬ ℓ ∣ r * p := by
      intro ℓ hℓ hℓS hd
      rcases (Nat.Prime.dvd_mul hℓ).mp hd with h' | h'
      · exact hsr ℓ hℓ hℓS h'
      · exact hℓS (by rw [(Nat.prime_dvd_prime_iff_eq hℓ hp').mp h']; exact hpS)
    have := (mem (r * p) hrp hss).mpr hpX
    rw [hp p hpS] at this
    exact Bool.false_ne_true this
  · haveI := Fact.mk hp'
    have hint := pint_ctrans hh hhn hSn hG hpX p hp' hpS
    have h2 : PInt p ((wN : ℚ) / p) := by
      have := hint.mul (PInt.natCast (p := p) r)
      convert this using 1
      field_simp
    refine not_pint_div hp' wN (fun hd => hpS ?_) h2
    have : p ∣ n * h := hd.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _))
    rcases (Nat.Prime.dvd_mul hp').mp this with h' | h'
    · exact hSn p hp' h'
    · exact hSn p hp' (h'.trans hhn)

/-! ## The `ρ` list -/

/-- the reduced numerator of `ρ = 1 − 1/(h w)` -/
noncomputable def rhoN (h : ℕ) (w : ℚ) : ℕ := (1 - 1 / ((h : ℚ) * w)).num.toNat
/-- the reduced denominator of `ρ = 1 − 1/(h w)` -/
noncomputable def rhoD (h : ℕ) (w : ℚ) : ℕ := (1 - 1 / ((h : ℚ) * w)).den

theorem red_frac (a b : ℕ) (hb : 0 < b) :
    ((a : ℚ) / b).num.toNat = a / Nat.gcd a b ∧ ((a : ℚ) / b).den = b / Nat.gcd a b := by
  set g := Nat.gcd a b with hgdef
  have hg : 0 < g := Nat.gcd_pos_of_pos_right a hb
  have hcop : Nat.Coprime (a / g) (b / g) := Nat.coprime_div_gcd_div_gcd hg
  have hb' : 0 < b / g := Nat.div_pos (Nat.le_of_dvd hb (Nat.gcd_dvd_right a b)) hg
  have hg' : (g : ℚ) ≠ 0 := by exact_mod_cast hg.ne'
  have e : (a : ℚ) / b = (((a / g : ℕ) : ℤ) : ℚ) / (((b / g : ℕ) : ℤ) : ℚ) := by
    simp only [Int.cast_natCast]
    rw [Nat.cast_div (Nat.gcd_dvd_left a b) hg', Nat.cast_div (Nat.gcd_dvd_right a b) hg']
    have : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
    field_simp
  have hc : Nat.Coprime ((a / g : ℕ) : ℤ).natAbs ((b / g : ℕ) : ℤ).natAbs := by
    simpa only [Int.natAbs_natCast] using hcop
  have hb'' : (0 : ℤ) < ((b / g : ℕ) : ℤ) := by exact_mod_cast hb'
  refine ⟨by rw [e, Rat.num_div_eq_of_coprime hb'' hc, Int.toNat_natCast], ?_⟩
  have := Rat.den_div_eq_of_coprime hb'' hc
  rw [e]; exact_mod_cast this

/-- **The certificate's `ρ` list.** If every width witness accepted by `wOK` gives the width
`Wd k`, and `ρ_k = 1 − 1/(h Wd k)` passes the positivity and lattice filters, then `rhoList`
(when not a certificate failure) returns the reduced `ρ_k` at the pole cusps `k < n`. -/
theorem rhoList_ok (n h : ℕ) (S : List ℕ) (base : List (V × V)) (pairs : List (List (V × V)))
    (rs : List (ℕ × ℕ)) (Wd : ℕ → ℚ) : ∀ L : List ℕ,
    (∀ k ∈ L, k < n → ∀ r, wOK S base pairs n h k r = true →
      Wd k = ((n * h / Nat.gcd (k * k) (n * h) : ℕ) : ℚ) / r) →
    (∀ k ∈ L, k < n → ∀ r, wOK S base pairs n h k r = true →
      1 < (h : ℚ) * Wd k ∧ ∃ z : ℤ, ((n / k : ℕ) : ℚ) = z * Wd k) →
    rhoList n h S base pairs rs L ≠ .bad →
    rhoList n h S base pairs rs L =
      .ok ((L.filter fun k => decide (k < n)).map fun k => (k, rhoN h (Wd k), rhoD h (Wd k)))
  | [], _, _, _ => by simp [rhoList]
  | k :: ks, hW, hF, hnb => by
    have hW' : ∀ k' ∈ ks, k' < n → ∀ r, wOK S base pairs n h k' r = true →
        Wd k' = ((n * h / Nat.gcd (k' * k') (n * h) : ℕ) : ℚ) / r :=
      fun k' hk' => hW k' (List.mem_cons_of_mem _ hk')
    have hF' : ∀ k' ∈ ks, k' < n → ∀ r, wOK S base pairs n h k' r = true →
        1 < (h : ℚ) * Wd k' ∧ ∃ z : ℤ, ((n / k' : ℕ) : ℚ) = z * Wd k' :=
      fun k' hk' => hF k' (List.mem_cons_of_mem _ hk')
    have ih := rhoList_ok n h S base pairs rs Wd ks hW' hF'
    by_cases hnk : n ≤ k
    · have e : rhoList n h S base pairs rs (k :: ks) = rhoList n h S base pairs rs ks := by
        rw [rhoList, if_pos hnk]
      rw [e] at hnb ⊢
      rw [ih hnb]
      have : ¬ k < n := by omega
      simp [List.filter_cons, this]
    · have hkn : k < n := by omega
      rw [rhoList, if_neg hnk] at hnb ⊢
      cases hfind : rs.find? (fun x => x.1 == k) with
      | none => rw [hfind] at hnb; exact absurd rfl hnb
      | some x =>
        rw [hfind] at hnb
        simp only at hnb ⊢
        set r := x.2 with hrdef
        set wN := n * h / Nat.gcd (k * k) (n * h) with hwN
        cases hwk : wOK S base pairs n h k r with
        | false => simp only [hwk, Bool.not_false, ite_true] at hnb; exact absurd rfl hnb
        | true =>
          have hWk := hW k (List.mem_cons_self ..) hkn r hwk
          obtain ⟨hF1, z, hz⟩ := hF k (List.mem_cons_self ..) hkn r hwk
          have hr : 0 < r := by
            simp only [wOK, Bool.and_eq_true, decide_eq_true_eq] at hwk
            exact hwk.1.1.1.1
          have hr0 : (0 : ℚ) < r := by exact_mod_cast hr
          rw [hWk] at hF1 hz
          have hlt : r < h * wN := by
            have e : (h : ℚ) * ((wN : ℚ) / r) = h * wN / r := by ring
            rw [e, lt_div_iff₀ hr0, one_mul] at hF1
            exact_mod_cast hF1
          have hdv : (n / k * r) % wN = 0 := by
            apply Nat.mod_eq_zero_of_dvd
            have hr' : (r : ℚ) ≠ 0 := hr0.ne'
            generalize n / k = M at hz ⊢
            have e : ((M * r : ℕ) : ℚ) = ((z * wN : ℤ) : ℚ) := by
              rw [Nat.cast_mul, hz, ← hwN]; push_cast; field_simp
            have e' : ((M * r : ℕ) : ℤ) = z * wN := by exact_mod_cast e
            have : ((wN : ℕ) : ℤ) ∣ ((M * r : ℕ) : ℤ) := ⟨z, by rw [e']; ring⟩
            exact Int.natCast_dvd_natCast.mp this
          have hc : ((n / k * r) % wN != 0 || !decide (r < h * wN)) = false := by
            simp [hdv, hlt]
          simp only [hwk, hc, Bool.not_true, Bool.false_eq_true, ite_false] at hnb ⊢
          have hnb' : rhoList n h S base pairs rs ks ≠ .bad := by
            intro hb; rw [hb] at hnb; exact hnb rfl
          rw [ih hnb']
          simp only [List.filter_cons, hkn, decide_true, ite_true, List.map_cons]
          congr 2
          have hA : 0 < h * wN := by omega
          have eρ : 1 - 1 / ((h : ℚ) * ((wN : ℚ) / r)) = ((h * wN - r : ℕ) : ℚ) / ((h * wN : ℕ) : ℚ) := by
            rw [Nat.cast_sub hlt.le]
            have hw0 : wN ≠ 0 := fun h0 => by rw [h0, mul_zero] at hA; omega
            have hh0 : h ≠ 0 := fun h0 => by rw [h0, zero_mul] at hA; omega
            have : (wN : ℚ) ≠ 0 := by exact_mod_cast hw0
            have : (h : ℚ) ≠ 0 := by exact_mod_cast hh0
            push_cast; field_simp
          obtain ⟨e1, e2⟩ := red_frac (h * wN - r) (h * wN) hA
          rw [hWk, ← hwN]
          simp only [rhoN, rhoD, eρ, e1, e2]

end MonsterCN.Width
