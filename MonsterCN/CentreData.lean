import MonsterCN.Realise

/-!
# Centre data: σ matrices and global forbidden-point witnesses

* `sigOK d sig` — per prime `p`, an integer matrix `σ` sending the root (and, at an edge centre,
  `diag(p,1)`) onto the centre, such that for every standard generator `g` (`T`, `L` at vertices; `T^p`, `L`, `diag(u²,1)` at edges)
  some generator local at `p` is proportional to `σ g σ⁻¹`.
* `kwOK h d kws` — for every forbidden point given by a word (a point of `Stab(D L₁)·b₀`), a
  global integer matrix `K` (det > 0, `S`-smooth) fixing the centre and `D L₁`, with
  `K b₀ = O[o]` and `O[o] ≠ b₀`.
-/

namespace MonsterCN.CentreData

open MonsterCN.Tree MonsterCN.Classify MonsterCN.Link

/-- `A` and `B` are proportional (both nonzero). -/
def propto (A B : Mat) : Bool :=
  let a := [A.1, A.2.1, A.2.2.1, A.2.2.2]
  let b := [B.1, B.2.1, B.2.2.1, B.2.2.2]
  a.any (· != 0) && b.any (· != 0) &&
    (List.range 4).all fun i => (List.range 4).all fun j =>
      a.getD i 0 * b.getD j 0 == a.getD j 0 * b.getD i 0

/-- `σ g adj(σ)` (proportional to `σ g σ⁻¹`). -/
def conjOf (s g : Mat) : Mat := matMul (matMul s g) (s.2.2.2, -s.2.1, -s.2.2.1, s.1)

/-- The unit generator `u` used for each Monster prime. -/
def unitOf (p : ℕ) : ℕ :=
  ([(2, 5), (3, 2), (5, 2), (7, 3), (11, 2), (13, 2), (17, 3), (19, 2), (23, 5), (29, 2),
    (31, 3), (41, 6), (47, 5), (59, 2), (71, 7)].find? (·.1 == p)).map (·.2) |>.getD 1

def stdGens (p : ℕ) (edge : Bool) : List Mat :=
  if edge then [(1, (p : ℤ), 0, 1), (1, 0, 1, 1), (((unitOf p * unitOf p : ℕ) : ℤ), 0, 0, 1)]
  else [(1, 1, 0, 1), (1, 0, 1, 1)]

/-- Generator `gi` acts only at prime index `j`. -/
def localAt (d : CD) (gi j : ℕ) : Bool :=
  let g := d.gens.getD gi []
  (g.getD j none).isSome && (List.range d.S.length).all fun k => k == j || (g.getD k none).isNone

def genMat (d : CD) (gi j : ℕ) : Mat := ((d.gens.getD gi []).getD j none).getD (1, 0, 0, 1)

def sigOK (d : CD) (sig : List Mat) : Bool :=
  sig.length == d.S.length &&
  (List.range d.S.length).all fun j =>
    let p := d.S.getD j 0
    let s := sig.getD j (1, 0, 0, 1)
    let cen := d.centre.getD j []
    let edge := cen.length == 2
    detM s != 0 &&
    (if edge then cen.contains (act p s dV) && cen.contains (act p s ⟨1, 0, 0⟩) &&
        act p s dV != act p s ⟨1, 0, 0⟩
     else cen == [act p s dV]) &&
    ((stdGens p edge).all fun g =>
      (List.range d.gens.length).any fun gi => localAt d gi j && propto (genMat d gi j) (conjOf s g))

def kwOK (d : CD) (kws : List Mat) : Bool :=
  kws.length == d.Fw.length &&
  (List.range d.Fw.length).all fun i =>
    let w := d.Fw.getD i (0, none, [])
    match w.2.1 with
    | some _ => true
    | none =>
      let K := kws.getD i (1, 0, 0, 1)
      let o := w.1
      decide (0 < detM K) && smoothB d.S (detM K).natAbs &&
      ((List.range d.S.length).all fun j =>
        let p := d.S.getD j 0
        fixesC p K (d.centre.getD j []) &&
        lact p K (d.base.getD j (dV, dV)) == lpt d o j &&
        act p K (d.dl1.getD j dV) == d.dl1.getD j dV) &&
      (List.range d.S.length).any fun j => lpt d o j != d.base.getD j (dV, dV)

/-- Normal-form test for a vertex (`TreeSpec.NF`, decidably). -/
def nfB (p : ℕ) (x : V) : Bool :=
  (x.e == 0 || x.B % p != 0) &&
    (if 0 ≤ x.a + (x.e : ℤ) then decide (x.B < p ^ (x.a + (x.e : ℤ)).toNat) else x.B == 0)

/-- Generator `gi` is global: the same matrix at every prime. -/
def isGlobal (d : CD) (gi : ℕ) : Bool :=
  let g := d.gens.getD gi []
  g.length == d.S.length && g.all fun x => x == g.getD 0 none && x.isSome

/-- `D = q · (square)`, `D > 0`. -/
def sqTimes (D : ℤ) (q : ℕ) : Bool :=
  decide (0 < D) && D % (q : ℤ) == 0 && Nat.sqrt (D / q).toNat * Nat.sqrt (D / q).toNat == (D / q).toNat

/-- Well-formedness: table entries are normal forms, orbit coordinates index into the tables,
and every edge prime `q` has a global generator of determinant `q · (square)`. -/
def wellOK (d : CD) : Bool :=
  (List.range d.S.length).all (fun j =>
    let p := d.S.getD j 0
    (d.loc.getD j []).all (fun pr => nfB p pr.1 && nfB p pr.2) &&
    (d.lperm.all fun row => (row.getD j []).all fun x => decide (x < (d.loc.getD j []).length)) &&
    ((d.centre.getD j []).length != 2 ||
      (List.range d.gens.length).any fun gi => isGlobal d gi && sqTimes (detM (genMat d gi j)) p)) &&
  d.O.all (fun t => t.length == d.S.length &&
    (List.range d.S.length).all fun j => decide (t.getD j 0 < (d.loc.getD j []).length))

end MonsterCN.CentreData
