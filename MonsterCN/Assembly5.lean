import MonsterCN.Assembly4
import MonsterCN.RootFix
import MonsterCN.Neighbours

/-!
# Assembly, part 5: Serre's theorem applied to `G'`

`GHyp m h G` collects the hypotheses on a subgroup `G ⊆ GL₂⁺(ℚ)` (the derived facts of the
paper; the finite index `[G : Γ₀(m)] < ∞` is a cited input, here the hypothesis `fin`).

* `root_off`: `G` fixes the root of the tree at every prime not dividing `m`.
* `centre_at`: at a prime of `S`, `G` maps some candidate centre (a vertex or an edge from the
  fixed-set certificate) into itself.
* `prods_mem`: one candidate per prime gives a member of the product list (`centresOK`).
-/

set_option linter.unusedSectionVars false

namespace MonsterCN.Assembly

open MonsterCN.Tree MonsterCN.TreeSpec MonsterCN.Classify MonsterCN.Link MonsterCN.FSComplete
  MonsterCN.Serre MonsterCN.StabDet MonsterCN.RootFix MonsterCN.Neighbours

/-- `D = diag(h, 1)`, so that `D L₁` is the lattice of the paper. -/
def Dh (h : ℕ) : M2 := !![(h : ℚ), 0; 0, 1]

/-- **Hypotheses on `G'`.** A subgroup of `GL₂⁺(ℚ)` containing `Γ₀(m)` and the scalars, a finite
union of cosets of `Γ₀(m)` (cited finiteness input), of width one at `∞`, whose stabiliser of
`D L₁` is `Γ₀(m)` up to scalars. -/
structure GHyp (m h : ℕ) (G : Set M2) : Prop where
  det_pos : ∀ g ∈ G, 0 < g.det
  mul : ∀ a ∈ G, ∀ b ∈ G, a * b ∈ G
  inv : ∀ a ∈ G, a⁻¹ ∈ G
  gamma0 : G0sc m ⊆ G
  fin : ∃ reps : List M2, (∀ r ∈ reps, r ∈ G) ∧ ∀ g ∈ G, ∃ r ∈ reps, ∃ γ ∈ G0sc m, g = r * γ
  width : ∀ x : ℚ, !![1, x; 0, 1] ∈ G → ∃ z : ℤ, x = z
  dl1 : ∀ g ∈ G, (∃ c : ℚ, c ≠ 0 ∧ ∃ U : M2, (∀ i j, ∃ z : ℤ, U i j = z) ∧ U.det = 1 ∧
    g * Dh h = c • (Dh h * U)) → g ∈ G0sc m

section G0

theorem matQ_int (g : Mat) : ∀ i j, ∃ z : ℤ, matQ g i j = z := by
  intro i j; fin_cases i <;> fin_cases j
  · exact ⟨g.1, by simp [matQ]⟩
  · exact ⟨g.2.1, by simp [matQ]⟩
  · exact ⟨g.2.2.1, by simp [matQ]⟩
  · exact ⟨g.2.2.2, by simp [matQ]⟩

theorem matQ_g0 {m : ℕ} {g : Mat} (h : isG0 m g = true) : matQ g ∈ G0sc m := by
  simp only [isG0, Bool.and_eq_true, beq_iff_eq] at h
  refine ⟨1, one_ne_zero, matQ g, matQ_int g, by rw [matQ_det, h.1]; simp, ⟨g.2.2.1, by simp [matQ],
    Int.dvd_of_emod_eq_zero h.2⟩, by simp⟩

theorem isG0_det {m : ℕ} {g : Mat} (h : isG0 m g = true) : detM g = 1 := by
  simp only [isG0, Bool.and_eq_true, beq_iff_eq] at h; exact h.1

theorem g0_vd {m : ℕ} {g : M2} (hg : g ∈ G0sc m) (p : ℕ) [Fact p.Prime] : vd p g % 2 = 0 := by
  obtain ⟨c, hc, γ, -, hdet, -, rfl⟩ := hg
  rw [vd_smul (by rw [hdet]; exact one_ne_zero) hc]
  have : vd p γ = 0 := by unfold vd; rw [hdet]; exact val_unit PUnit.one
  omega

theorem g0_scalar (m : ℕ) {c : ℚ} (hc : c ≠ 0) : c • (1 : M2) ∈ G0sc m :=
  ⟨c, hc, 1, fun i j => by
    have e : (1 : M2) = matQ (1, 0, 0, 1) := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [matQ]
    rw [e]; exact matQ_int _ i j,
    by simp, ⟨0, by simp, dvd_zero _⟩, rfl⟩

theorem GHyp.one {m h : ℕ} {G : Set M2} (hG : GHyp m h G) : (1 : M2) ∈ G := by
  have := hG.gamma0 (g0_scalar m one_ne_zero); rwa [one_smul] at this

end G0

section SerreG

/-- Serre's theorem for `G'` at a prime `p`, on the finite orbit `reps · root`. -/
theorem serre_G {m h : ℕ} {G : Set M2} (hG : GHyp m h G) (p : ℕ) [Fact p.Prime] :
    ∃ Z W : M2, Z.det ≠ 0 ∧ W.det ≠ 0 ∧ Lat p W ≤ Lat p Z ∧ Lat p ((p : ℚ) • Z) ≤ Lat p W ∧
      ∀ g ∈ G, (vd p g % 2 = 0 → LEq p (g * Z) Z ∧ LEq p (g * W) W) ∧
        (vd p g % 2 = 1 → LEq p (g * Z) W ∧ LEq p (g * W) Z) := by
  obtain ⟨reps, hrG, hrep⟩ := hG.fin
  obtain ⟨r0, hr0, -⟩ := hrep 1 hG.one
  exact serre G (fun g hg => (hG.det_pos g hg).ne') hG.inv reps (List.ne_nil_of_mem hr0)
    (fun X hX => (hG.det_pos X (hrG X hX)).ne') (fun g hg X hX => by
      obtain ⟨r, hr, γ, hγ, he⟩ := hrep (g * X) (hG.mul g hg X (hrG X hX))
      refine ⟨r, hr, ?_⟩
      rw [he]
      have := ((g0_fix m γ hγ p).1).mul_left r
      rwa [Matrix.mul_one] at this)

theorem Tm_eq : Tm = matQ (1, 1, 0, 1) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Tm, matQ]

theorem Lm_eq (m : ℕ) : Lm (m : ℚ) = matQ (1, 0, (m : ℤ), 1) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Lm, matQ]

/-- **`G'` fixes the root at every prime not dividing `m`.** -/
theorem root_off {m h : ℕ} {G : Set M2} (hG : GHyp m h G) (ℓ : ℕ) (hℓ : ℓ.Prime)
    (hdiv : ¬ ℓ ∣ m) : ∀ g ∈ G, LEq ℓ g 1 := by
  haveI := Fact.mk hℓ
  obtain ⟨Z, W, hZd, hWd, -, -, hpar⟩ := serre_G hG ℓ
  have hT : Tm ∈ G0sc m := by rw [Tm_eq]; exact matQ_g0 (by simp [isG0, detM])
  have hL : Lm (m : ℚ) ∈ G0sc m := by rw [Lm_eq]; exact matQ_g0 (by simp [isG0, detM])
  have fixes : ∀ γ ∈ G0sc m, LEq ℓ (γ * Z) Z ∧ LEq ℓ (γ * W) W := fun γ hγ =>
    (hpar γ (hG.gamma0 hγ)).1 (g0_vd hγ ℓ)
  have hmu : PUnit ℓ (m : ℚ) := PUnit.natCast hdiv
  have hZ1 := root_of_fixed (m : ℚ) hmu Z hZd (fixes _ hT).1 (fixes _ hL).1
  have hW1 := root_of_fixed (m : ℚ) hmu W hWd (fixes _ hT).2 (fixes _ hL).2
  intro g hg
  have h1 := hZ1.symm.mul_left g
  rw [Matrix.mul_one] at h1
  rcases Int.emod_two_eq_zero_or_one (vd ℓ g) with he | ho
  · exact h1.trans (((hpar g hg).1 he).1.trans hZ1)
  · exact h1.trans (((hpar g hg).2 ho).1.trans hW1)

theorem offS_G {m h : ℕ} {G : Set M2} (hG : GHyp m h G) (S : List ℕ)
    (hSm : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ m → ℓ ∈ S) : ∀ g ∈ G, OffS S g := fun g hg =>
  ⟨hG.det_pos g hg, fun ℓ hℓ hℓS => root_off hG ℓ hℓ (fun hd => hℓS (hSm ℓ hℓ hd)) g hg⟩

theorem fix_of_ZW {p : ℕ} [Fact p.Prime] {g Z W : M2} {v w : V} (hvZ : LEq p (latt p v) Z)
    (hwW : LEq p (latt p w) W)
    (h : (LEq p (g * Z) Z ∧ LEq p (g * W) W) ∨ (LEq p (g * Z) W ∧ LEq p (g * W) Z))
    (c : List V) (hv : v ∈ c) (hw : w ∈ c) (hc : ∀ x ∈ c, x = v ∨ x = w) : FixSet p g c := by
  intro x hx
  rcases hc x hx with rfl | rfl <;> rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨x, hx, (hvZ.mul_left g).trans (h1.trans hvZ.symm)⟩
  · exact ⟨w, hw, (hvZ.mul_left g).trans (h1.trans hwW.symm)⟩
  · exact ⟨x, hx, (hwW.mul_left g).trans (h2.trans hwW.symm)⟩
  · exact ⟨v, hv, (hwW.mul_left g).trans (h2.trans hvZ.symm)⟩

/-- **Centre selection at one prime.** -/
theorem centre_at {m h : ℕ} {G : Set M2} (hG : GHyp m h G) (f : FS) (gs : List Mat)
    [Fact f.p.Prime] (hchk : chkFSg f gs = true) (hgs : ∀ g ∈ gs, isG0 m g = true) :
    ∃ c ∈ f.cands, ∀ g ∈ G, FixSet f.p g c := by
  obtain ⟨Z, W, hZd, hWd, hWZ, hpZW, hpar⟩ := serre_G hG f.p
  have hdis : ∀ g ∈ G, (LEq f.p (g * Z) Z ∧ LEq f.p (g * W) W) ∨
      (LEq f.p (g * Z) W ∧ LEq f.p (g * W) Z) := by
    intro g hg
    rcases Int.emod_two_eq_zero_or_one (vd f.p g) with he | ho
    · exact Or.inl ((hpar g hg).1 he)
    · exact Or.inr ((hpar g hg).2 ho)
  obtain ⟨v, hv, hvZ⟩ := exists_nf (p := f.p) Z hZd
  obtain ⟨w, hw, hwW⟩ := exists_nf (p := f.p) W hWd
  have hdet1 : ∀ g ∈ gs, detM g = 1 := fun g hg => isG0_det (hgs g hg)
  have hgsG : ∀ g ∈ gs, LEq f.p (matQ g * Z) Z ∧ LEq f.p (matQ g * W) W := fun g hg =>
    (hpar _ (hG.gamma0 (matQ_g0 (hgs g hg)))).1 (g0_vd (matQ_g0 (hgs g hg)) f.p)
  have hu : ∀ g ∈ gs, ∀ X : M2, X.det ≠ 0 → PUnit f.p ((matQ g * X).det / X.det) := by
    intro g hg X hX
    rw [Matrix.det_mul, matQ_det, hdet1 g hg, Int.cast_one, one_mul, div_self hX]
    exact PUnit.one
  have fixv : ∀ g ∈ gs, act f.p g v = v := fun g hg =>
    act_fixed_of_lat g (hdet1 g hg) v hv Z hZd hvZ (Lat_eq_of_LEq (hgsG g hg).1 (hu g hg Z hZd))
  have fixw : ∀ g ∈ gs, act f.p g w = w := fun g hg =>
    act_fixed_of_lat g (hdet1 g hg) w hw W hWd hwW (Lat_eq_of_LEq (hgsG g hg).2 (hu g hg W hWd))
  have hvV := fs_complete f gs rfl hchk hdet1 v hv fixv
  have hwV := fs_complete f gs rfl hchk hdet1 w hw fixw
  rcases neighbours_complete v w hv hw Z W hZd hWd hvZ.symm hwW.symm hpZW hWZ with e | hn
  · subst e
    refine ⟨[w], List.mem_append_left _ (List.mem_map.mpr ⟨w, hvV, rfl⟩), fun g hg =>
      fix_of_ZW hvZ hwW (hdis g hg) [w] (by simp) (by simp) (by simp)⟩
  · have hc := hchk
    simp only [chkFSg, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hc
    have he := hc.2 v hvV w hn
    simp only [hwV, if_true, decide_true, Bool.or_eq_true, List.contains_iff_mem] at he
    rcases he with he | he
    · refine ⟨[v, w], List.mem_append_right _ (List.mem_map.mpr ⟨(v, w), he, rfl⟩), fun g hg =>
        fix_of_ZW hvZ hwW (hdis g hg) [v, w] (by simp) (by simp) (by simp)⟩
    · refine ⟨[w, v], List.mem_append_right _ (List.mem_map.mpr ⟨(w, v), he, rfl⟩), fun g hg =>
        fix_of_ZW hvZ hwW (hdis g hg) [w, v] (by simp) (by simp) (by
          intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; tauto)⟩

end SerreG

section Prods

/-- One candidate per prime lies in the product list of `centresOK`. -/
theorem prods_mem : ∀ (fss : List FS) (Q : ℕ → List V → Prop),
    (∀ j < fss.length, ∃ c ∈ (fss.getD j ⟨0, 0, 0, [], []⟩).cands, Q j c) →
    ∃ cs ∈ fss.foldr (fun f acc => f.cands.flatMap fun c => acc.map fun r => c :: r) [[]],
      cs.length = fss.length ∧ ∀ j < fss.length, Q j (cs.getD j [])
  | [], _, _ => ⟨[], by simp, rfl, fun j hj => absurd hj (by simp)⟩
  | f :: fs, Q, h => by
    obtain ⟨c, hc, hQ⟩ := h 0 (by simp)
    obtain ⟨cs, hcs, hlen, hQs⟩ := prods_mem fs (fun j c => Q (j + 1) c)
      (fun j hj => by simpa using h (j + 1) (by simp; omega))
    refine ⟨c :: cs, ?_, by simp [hlen], fun j hj => ?_⟩
    · simp only [List.foldr_cons]
      exact List.mem_flatMap.mpr ⟨c, by simpa using hc, List.mem_map.mpr ⟨cs, hcs, rfl⟩⟩
    · cases j with
      | zero => simpa using hQ
      | succ j => simpa using hQs j (by simp at hj; omega)

end Prods

end MonsterCN.Assembly
