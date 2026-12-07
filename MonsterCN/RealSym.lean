import MonsterCN.Width

/-!
# Real coefficients exclude the `18A` competitors (paper step 14)

The traces of `g` on `V♮` are rational, so `T_g` has real `q`-coefficients:
`T_g(−z̄) = conj T_g(z)` (`IsReal`). Hence `G_g` is stable under conjugation by
`ε = diag(−1, 1)` (`eps_mem`): if `T_g ∘ γ = ζ T_g` then `T_g ∘ (εγε) = ζ̄ T_g`. Since `ε` commutes
with `D = diag(h, 1)`, so is `G' = D G_g D⁻¹` (`conjD_eps`).

The Galois witnesses of the link certificate (`Link.galOK`, the blocks of the `T^{1/3}`- and
`T^{2/3}`-conjugates of `18+2`) give an integer matrix `x = γ₁U` with `x b₀ ∈ J`, i.e. `x ∈ G'`
(`Width.inX_iff`). The kernel checks (`epsCentre`) that `εxε b₀ ∉ J`, i.e. `εxε ∉ G'`. This
contradicts `ε`-stability (`eps_contra`): no block with a Galois witness is the block of a moonshine
group. This replaces the former cited input (Shimura reciprocity) by the reality of the traces.
-/

namespace MonsterCN.RealSym

open Complex MonsterCN.Moon MonsterCN.TreeSpec MonsterCN.Assembly MonsterCN.Link MonsterCN.Classify
  MonsterCN.Tree MonsterCN.Width MonsterCN.Mask

/-- `T_g` has real `q`-coefficients: `f(−z̄) = conj f(z)` on the upper half plane. -/
def IsReal (f : ℂ → ℂ) : Prop :=
  ∀ z : ℂ, 0 < z.im → f (-(starRingEnd ℂ z)) = starRingEnd ℂ (f z)

/-- `ε = diag(−1, 1)`. -/
def eps : M2 := !![-1, 0; 0, 1]

theorem eps_conj (g : M2) : eps * g * eps = !![g 0 0, -g 0 1; -g 1 0, g 1 1] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [eps, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]

theorem mob_eps (g : M2) (z : ℂ) :
    mob (eps * g * eps) z = -(starRingEnd ℂ (mob g (-(starRingEnd ℂ z)))) := by
  rw [eps_conj]
  simp only [mob, mobR, toR_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons,
    Rat.cast_neg, Complex.ofReal_neg, map_div₀, map_add, map_mul, Complex.conj_ofReal, map_neg,
    Complex.conj_conj]
  ring

variable {h : ℕ} {f : ℂ → ℂ}

/-- **`G_g` is `ε`-stable** when `T_g` has real coefficients. -/
theorem eps_mem (hR : IsReal f) {g : M2} (hg : g ∈ Gg f h) : eps * g * eps ∈ Gg f h := by
  obtain ⟨hd, ζ, hζ, hE⟩ := hg
  refine ⟨?_, starRingEnd ℂ ζ, by rw [← map_pow, hζ, map_one], ?_⟩
  · rw [eps_conj, Matrix.det_fin_two_of]
    rw [Matrix.det_fin_two] at hd
    linarith
  · intro z hz
    have hz' : 0 < (-(starRingEnd ℂ z)).im := by simpa using hz
    have hw : 0 < (mob g (-(starRingEnd ℂ z))).im := mob_im_pos hd hz'
    rw [mob_eps, hR _ hw, hE _ hz', map_mul]
    congr 1
    have e := hR _ hz'
    simp only [map_neg, Complex.conj_conj, neg_neg] at e
    exact e.symm

theorem conjD_eps (hh : 0 < h) {G : Set M2} (hG : ∀ g ∈ G, eps * g * eps ∈ G) {g : M2}
    (hg : g ∈ conjD h G) : eps * g * eps ∈ conjD h G := by
  have hq : (h : ℚ) ≠ 0 := by exact_mod_cast hh.ne'
  unfold conjD at hg ⊢
  simp only [Set.mem_setOf_eq, Dinv hh] at hg ⊢
  have e : Di h * (eps * g * eps) * Dh h = eps * (Di h * g * Dh h) * eps := by
    rw [conj_down hh, conj_down hh, eps_conj, eps_conj]
    ext i j; fin_cases i <;> fin_cases j <;> simp [neg_div]
  rw [e]; exact hG _ hg

/-- `ε x ε` for an integer matrix. -/
def epsM (x : Mat) : Mat := (x.1, -x.2.1, -x.2.2.1, x.2.2.2)

theorem matQ_epsM (x : Mat) : matQ (epsM x) = eps * matQ x * eps := by
  rw [eps_conj]
  obtain ⟨a, b, c, d⟩ := x
  ext i j; fin_cases i <;> fin_cases j <;> simp [matQ, epsM]

theorem detM_epsM (x : Mat) : detM (epsM x) = detM x := by
  obtain ⟨a, b, c, d⟩ := x
  simp only [detM, epsM]; ring

/-- The element `x = γ₁U` of a Galois witness. -/
def xOf (w : GW) : Mat := matMul w.1 (w.2.1.1, w.2.1.2.1, 0, w.2.1.2.2.1)

/-- The kernel test: `x b₀ ∈ J`, `εxε b₀ ∉ J`, `det x > 0` with primes in `S`. -/
def epsJ (d : CD) (J : List ℕ) (w : GW) : Bool :=
  let base := (List.range d.S.length).map fun j => d.base.getD j (dV, dV)
  let x := xOf w
  decide (0 < detM x) && smoothB d.S (detM x).natAbs && inX d.S base (pairsOf d J) x &&
    !inX d.S base (pairsOf d J) (epsM x)

/-- `epsJ` for every block of a centre that carries a Galois witness. -/
def epsCentre (d : CD) (gws : List (Option GW)) : Bool :=
  (List.range gws.length).all fun b =>
    match gws.getD b none with
    | none => true
    | some w => epsJ d (d.L.getD b []) w

theorem epsJ_of {d : CD} {gws : List (Option GW)} (he : epsCentre d gws = true) {b : ℕ} {w : GW}
    (hw : gws.getD b none = some w) : epsJ d (d.L.getD b []) w = true := by
  have hb : b < gws.length := by
    by_contra hge
    rw [List.getD_eq_default _ _ (by omega)] at hw
    cases hw
  unfold epsCentre at he
  rw [List.all_eq_true] at he
  have := he b (List.mem_range.mpr hb)
  rw [hw] at this
  exact this

variable {n : ℕ} {t : ℤ} {Ztw : ℤ → ℤ → ℂ → ℂ}

/-- **No block with a Galois witness is the block of a moonshine group with real coefficients.** -/
theorem eps_contra (I : Inputs n h t f Ztw) (hR : IsReal f) {d : CD} (hgood : Good d)
    (hS : SPrime d) (hB : chkB d = true) (hb : baseOK n h d = true)
    (hSn : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ n → ℓ ∈ d.S)
    (hall : ∀ g ∈ conjD h (Gg f h), ∃ o < d.O.length, Hit d g o) {J : List ℕ}
    (hit : ∀ o < d.O.length, (∃ g ∈ conjD h (Gg f h), Hit d g o) ↔ o ∈ J)
    (hsort : sortedLt J = true) (hlen : (pick d.O 0 J).length = J.length) (w : GW)
    (he : epsJ d J w = true) : False := by
  have hn := I.n_pos
  have hh := I.h_pos
  have hhn := I.h_dvd
  have hm : 0 < n / h := Nat.div_pos (Nat.le_of_dvd hn hhn) hh
  have hSm : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ n / h → ℓ ∈ d.S := fun ℓ hℓ hd =>
    hSn ℓ hℓ (hd.trans (Nat.div_dvd_of_dvd hhn))
  have hG := ghyp_of hn hh hhn (Moon.mhyp_of_inputs I)
  have hSp : ∀ q ∈ d.S, q.Prime := fun q hq => by
    obtain ⟨j, hj, rfl⟩ := idx_of_mem hq; exact hS j hj
  unfold epsJ at he
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at he
  obtain ⟨⟨⟨hpos, hsmB⟩, hin⟩, hout⟩ := he
  have hsm : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∉ d.S → ¬ ℓ ∣ (detM (xOf w)).natAbs := fun ℓ hℓ hℓS =>
    smoothB_spec hSp hsmB ℓ hℓ hℓS
  have hx := (inX_iff hS hB hgood hb hm hSm hG hall hit hsort hlen _ hpos hsm).mp hin
  have hx' : matQ (epsM (xOf w)) ∈ conjD h (Gg f h) := by
    rw [matQ_epsM]; exact conjD_eps hh (fun g hg => eps_mem hR hg) hx
  have hpos' : 0 < detM (epsM (xOf w)) := by rw [detM_epsM]; exact hpos
  have hsm' : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∉ d.S → ¬ ℓ ∣ (detM (epsM (xOf w))).natAbs := by
    rw [detM_epsM]; exact hsm
  have := (inX_iff hS hB hgood hb hm hSm hG hall hit hsort hlen _ hpos' hsm').mpr hx'
  rw [this] at hout
  exact Bool.noConfusion hout

end MonsterCN.RealSym
