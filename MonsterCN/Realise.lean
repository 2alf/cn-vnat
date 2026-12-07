import MonsterCN.Link

/-!
# Global realisation of the certificate generators

The orbit certificates (`Classify`) use *local* generators (acting at one prime) and global
Atkin–Lehner-type generators. For the block argument every generator's permutation of the orbit
must be the action of a **global** element of the stabiliser of the centre. `realCentre d ws`
checks, for each generator `gi`, a global integer matrix `ws[gi]` with

* `det > 0` and `det` smooth over the primes `S` of `n` (so it fixes the root at every prime
  outside `S`: it lies in `GL₂(ℤ_(ℓ))`),
* fixing the centre at every `p ∈ S`,
* acting on every local table exactly as the generator (its `lperm`, identity where the generator
  is not local).

The witnesses are CRT lifts `σ γ σ⁻¹` (`γ ∈ SL₂(ℤ)`), computed by `data/derived/realise.py`.
-/

namespace MonsterCN.Realise

open MonsterCN.Tree MonsterCN.Classify MonsterCN.Link

/-- One generator: the global matrix `G` realises generator `gi` of the centre `d`. -/
def realGen (d : CD) (gi : Nat) (G : Mat) : Bool :=
  decide (0 < detM G) && smoothB d.S (detM G).natAbs &&
  (List.range d.S.length).all fun j =>
    let p := d.S.getD j 0
    let tab := d.loc.getD j []
    let P := (d.lperm.getD gi []).getD j []
    fixesC p G (d.centre.getD j []) &&
    (List.range tab.length).all fun i =>
      lact p G (tab.getD i (dV, dV)) == tab.getD (if P.isEmpty then i else P.getD i 0) (dV, dV)

/-- All generators of a centre are realised by global elements of its stabiliser. -/
def realCentre (d : CD) (ws : List Mat) : Bool :=
  ws.length == d.gens.length &&
    (List.range d.gens.length).all fun gi => realGen d gi (ws.getD gi (1, 0, 0, 1))

end MonsterCN.Realise
