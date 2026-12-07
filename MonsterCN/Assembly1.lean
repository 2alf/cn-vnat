import MonsterCN.CentreData
import MonsterCN.FSComplete
import MonsterCN.StabDet

/-!
# Assembly, part 1: meaning of the certificate checks for matrices

`PEq p g a b`: `g` maps the vertex pair `a` to the pair `b` at `p` (lattice classes).
`realGen` ⇒ the global witness acts on every local table as the generator (`realGen_sem`);
`chkPermG` ⇒ the orbit permutation is that action (`perm_sem`).
-/

set_option linter.unusedSectionVars false

namespace MonsterCN.Assembly

open MonsterCN.Tree MonsterCN.TreeSpec MonsterCN.Classify MonsterCN.Link MonsterCN.Realise
  MonsterCN.FSComplete

/-- `g` maps the pair `a` to the pair `b` at `p`. -/
def PEq (p : ℕ) (g : M2) (a b : V × V) : Prop :=
  LEq p (g * latt p a.1) (latt p b.1) ∧ LEq p (g * latt p a.2) (latt p b.2)

/-- `act` agrees with the matrix action (as classes). -/
theorem act_LEq {p : ℕ} [Fact p.Prime] (g : Mat) (hg : detM g ≠ 0) (v : V) :
    LEq p (matQ g * latt p v) (latt p (act p g v)) := by
  have hgd : (matQ g).det ≠ 0 := by rw [matQ_det]; exact_mod_cast hg
  exact (act_sound g v hgd).symm

/-- **Realisation, semantically.** -/
theorem realGen_sem (d : CD) (gi : ℕ) (G : Mat) (h : realGen d gi G = true) :
    0 < detM G ∧ smoothB d.S (detM G).natAbs = true ∧
    ∀ j < d.S.length, (Fact (d.S.getD j 0).Prime) →
      (∀ i < (d.loc.getD j []).length,
        PEq (d.S.getD j 0) (matQ G) ((d.loc.getD j []).getD i (dV, dV))
          ((d.loc.getD j []).getD
            (if ((d.lperm.getD gi []).getD j []).isEmpty then i
             else ((d.lperm.getD gi []).getD j []).getD i 0) (dV, dV))) ∧
      fixesC (d.S.getD j 0) G (d.centre.getD j []) = true := by
  simp only [realGen, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    beq_iff_eq] at h
  obtain ⟨⟨hpos, hsm⟩, hall⟩ := h
  refine ⟨hpos, hsm, fun j hj hpj => ?_⟩
  obtain ⟨hfix, htab⟩ := hall j hj
  refine ⟨fun i hi => ?_, hfix⟩
  have e := htab i hi
  simp only [lact] at e
  have hG : detM G ≠ 0 := hpos.ne'
  constructor
  · rw [← congrArg Prod.fst e]; exact act_LEq G hG _
  · rw [← congrArg Prod.snd e]; exact act_LEq G hG _

end MonsterCN.Assembly
