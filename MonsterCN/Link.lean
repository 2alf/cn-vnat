import MonsterCN.Classify
import MonsterCN.Derived2

/-!
# From the classification certificates to the MAR-19 universe (paper II, steps 10–15)

`Classify.lean` certifies, for every Monster `(n, h)` and every centre `c`, the list `L` of the
possible blocks `J = G'·b₀` through the base point `b₀ = (L₁, L_m)` (`m = n/h`). Here we recompute,
**inside the kernel**, the data of the group `G'` of every listed block, and check that its label
lies in the derived universe `D2Data.univ` of MAR-19, unless a derived filter removes it.

Per block (`linkJ`):
* **poles.** The cusp `a/k` of `G_g` (`k ∣ n`, `0 ≤ a < k`, `gcd(a, k) = 1`) is the cusp
  `(h a : k)` after conjugation by `diag(h, 1)`. A point `(A_p, A'_p)_p` of the orbit *points to* a
  cusp `ξ` if, at every prime with `k_p = v_p(m) > 0`, `A'_p` is the vertex at distance `k_p` from
  `A_p` on the ray toward the end `ξ` (`onRay`). The cusp lies in `G'·∞` iff some point of `J` points
  to it. A per-prime bit mask over the cusp list (`maskOf`) makes this one `&&&`/`|||` per point.
  The pole status at `k` must not depend on `a` (otherwise the group is filtered, step 13);
* **Atkin–Lehner blocks.** If `J` consists of images `W_e b₀` (`al`, checked by `chkAL`), then
  `G' = Γ₀(m) + W` with `W = {e : W_e b₀ ∈ J}`; filter: `X₀(m)/W` of genus zero (`GZ.genusZero`,
  paper I);
* **widths.** At a pole cusp `1/k` (`k < n`), `X = {x : γ_k T^x γ_k⁻¹ ∈ G_g}` (`γ_k = (1 0; k 1)`)
  is `w·ℤ`. With `w_N = nh / gcd(k², nh)`, the certificate gives `r` (`w = w_N / r`, `r` smooth
  over the primes of `n`); we check `w_N ∈ X`, `w ∈ X` and `w/p ∉ X` for every prime `p ∣ n`
  (`wOK`), which forces `w` to be the generator. Membership is tested on the base point
  (`g ∈ G' ⟺ g b₀ ∈ J`);
* **ρ and types.** `ρ_k = 1 − 1/(h w)`; filters: `(n/k)/w ∈ ℤ` and `0 < ρ_k < 1` (step 13);
  admissible types `t` of order `h` with `(ρ_k − k²t/n²)/(k/n) ∈ ℤ` (EMS Prop. 5.12);
  filter: some type exists;
* the label `⟨n, h, W, extra, poles, ρ, types⟩` is in `univ`;
* exclusions (step 14–15): a block with a valid **Galois witness** (`galOK`: an element of the
  block group whose Shimura twist is not in it) is removed (18A, the `T^{1/3}`-conjugates of
  `18+2`): for its element `x` the kernel shows `εxε ∉ G'`, `ε = diag(−1, 1)`
  (`RealSym.epsCentre`), contradicting the `ε`-stability forced by real coefficients
  (`RealSym.eps_contra`); a
  block whose group is **identified** as `⟨Γ₀(12), T^{1/2}W₃⟩` or `⟨Γ₀(28), T^{1/2}W₇⟩` (`exclOK`)
  is removed by the branch value (12E, 24D, 28C; `Vnat.Model.excl`, with the values proved in
  `BranchValue`). For 28C, genus one by Accola's formula (`accola28`) is an independent check.

Paper-level inputs (not formalized): the block–subgroup correspondence (`g ∈ G' ⟺ g b₀ ∈ J` for
`g` integral outside the primes of `n`), the ray description of `G'·∞`, `X = w·ℤ` with `w_N/w`
smooth over the primes of `n`, and the reduction of the cusps `a/k` to `0 ≤ a < k` (`T ∈ G'`).
-/

namespace MonsterCN.Link

open MonsterCN MonsterCN.Tree MonsterCN.Classify MonsterCN.GZ MonsterCN.Derived MonsterCN.D2Data

/-- The cusps `(k, a)`: `k ∣ n`, `0 ≤ a < k`, `gcd(a, k) = 1`. -/
def cuspList (n : Nat) : List (Nat × Nat) :=
  (divisorsN n).flatMap fun k =>
    ((List.range k).filter fun a => Nat.gcd a k == 1).map fun a => (k, a)

/-- `A'` is the vertex at distance `kp` from `A` on the ray toward the end `(x : y)` of `ℙ¹(ℚ_p)`
(always true if `kp = 0`). The ray is `[ℤ_p w + p^i L_A]`, `w` primitive in `L_A` on the line. -/
def onRay (p kp : Nat) (A A' : V) (x y : Int) : Bool :=
  if kp == 0 then true else
  let c := cols p A
  let al := c.2.2 * x - c.2.1 * y
  let be := c.1.1 * y - c.1.2 * x
  if al == 0 && be == 0 then false else
  let v := if al == 0 then vpI p be else if be == 0 then vpI p al else min (vpI p al) (vpI p be)
  let q : Int := ((p ^ v : Nat) : Int)
  let al2 := al / q
  let be2 := be / q
  let P : Int := ((p ^ kp : Nat) : Int)
  let sw := al2 % (p : Int) != 0
  canon p (c.1.1 * al2 + c.2.1 * be2) (c.1.2 * al2 + c.2.2 * be2)
    (P * (if sw then c.2.1 else c.1.1)) (P * (if sw then c.2.2 else c.1.2)) == A'

/-- Bit `i` is set iff the pair `pr` points (at `p`) to the `i`-th cusp `(h a : k)`. -/
def maskOf (p kp h : Nat) (cs : List (Nat × Nat)) (pr : V × V) : Nat :=
  cs.foldr (fun c acc => 2 * acc +
    (if onRay p kp pr.1 pr.2 ((h * c.2 : Nat) : Int) (c.1 : Int) then 1 else 0)) 0

/-- The cusps a point (one pair per prime) points to. -/
def ptMask (S kps : List Nat) (h : Nat) (cs : List (Nat × Nat)) (full : Nat) (pt : List (V × V)) :
    Nat :=
  (List.range S.length).foldl (fun m j =>
    if kps.getD j 0 == 0 then m
    else m &&& maskOf (S.getD j 0) (kps.getD j 0) h cs (pt.getD j (dV, dV))) full

def bitAt (M i : Nat) : Bool := (M >>> i) % 2 == 1

/-- Pole cusps `k ∣ n`, or `none` if the status of `a/k` depends on `a`. -/
def polesOf (n : Nat) (cs : List (Nat × Nat)) (M : Nat) : Option (List Nat) :=
  let st := (divisorsN n).map fun k =>
    let bs := ((List.range cs.length).filter fun i => (cs.getD i (0, 0)).1 == k).map (bitAt M)
    (k, bs.all id, bs.all fun b => !b)
  if st.all (fun x => x.2.1 || x.2.2) then some ((st.filter fun x => x.2.1).map Prod.fst) else none

/-- `diag(h,1) γ_k T^x γ_k⁻¹ diag(h,1)⁻¹` for `x = w_N / r`, scaled by `h r`. -/
def gmat (k h wN r : Nat) : Mat :=
  ((h : Int) * ((r : Int) - (k * wN : Nat)), ((h * h * wN : Nat) : Int), -((k * k * wN : Nat) : Int),
    ((h * (r + k * wN) : Nat) : Int))

/-- `g b₀ ∈ J` (`pairs` = the points of `J`, one pair per prime). -/
def inX (S : List Nat) (base : List (V × V)) (pairs : List (List (V × V))) (g : Mat) : Bool :=
  let imgs := (List.range S.length).map fun j => lact (S.getD j 0) g (base.getD j (dV, dV))
  pairs.any fun pt => pt == imgs

def smoothB (S : List Nat) (r : Nat) : Bool := S.foldl (fun x p => x / p ^ vpN p (x + 1) x) r == 1

/-- The width witness `r` at the cusp `1/k`. -/
def wOK (S : List Nat) (base : List (V × V)) (pairs : List (List (V × V))) (n h k r : Nat) : Bool :=
  let wN := n * h / Nat.gcd (k * k) (n * h)
  decide (0 < r) && smoothB S r && inX S base pairs (gmat k h wN 1) && inX S base pairs (gmat k h wN r) &&
    S.all fun p => !inX S base pairs (gmat k h wN (r * p))

/-- Outcome of a block: certificate failure, derived filter, or data. -/
inductive Res where
  | bad
  | filt
  | ok (rho : List (Nat × Nat × Nat))

/-- `ρ_k = 1 − r/(h w_N)` (reduced) at the pole cusps `k < n`, with the lattice and positivity
filters. -/
def rhoList (n h : Nat) (S : List Nat) (base : List (V × V)) (pairs : List (List (V × V)))
    (rs : List (Nat × Nat)) : List Nat → Res
  | [] => .ok []
  | k :: ks =>
    if n ≤ k then rhoList n h S base pairs rs ks else
    match rs.find? (fun x => x.1 == k) with
    | none => .bad
    | some x =>
      let r := x.2
      let wN := n * h / Nat.gcd (k * k) (n * h)
      if !wOK S base pairs n h k r then .bad
      else if (n / k * r) % wN != 0 || !decide (r < h * wN) then .filt
      else match rhoList n h S base pairs rs ks with
        | .ok l =>
          let g := Nat.gcd (h * wN - r) (h * wN)
          .ok ((k, (h * wN - r) / g, h * wN / g) :: l)
        | o => o

/-- Anomaly types `t ∈ [0, n)` of order `h` compatible with the `ρ_k` (EMS Prop. 5.12). -/
def typesOf (n h : Nat) (rho : List (Nat × Nat × Nat)) : List Nat :=
  (List.range n).filter fun t => n / Nat.gcd n t == h && rho.all fun x =>
    ((x.2.1 : Int) * n * n - (x.2.2 : Int) * x.1 * x.1 * t) % ((x.2.2 * n * x.1 : Nat) : Int) == 0

/-! ## Exclusions -/

def matMul (x y : Mat) : Mat :=
  (x.1 * y.1 + x.2.1 * y.2.2.1, x.1 * y.2.1 + x.2.1 * y.2.2.2,
    x.2.2.1 * y.1 + x.2.2.2 * y.2.2.1, x.2.2.1 * y.2.1 + x.2.2.2 * y.2.2.2)

def detM (x : Mat) : Int := x.1 * x.2.2.2 - x.2.1 * x.2.2.1

/-- A Galois witness: `γ₁ ∈ SL₂(ℤ)`; `U = (A, B; 0, C)/den`; `d`, `d⁻¹ mod L`; `γ₁' ∈ SL₂(ℤ)`. -/
abbrev GW := Mat × (Int × Int × Int × Nat) × Nat × Nat × Mat

/-- **Galois stability** (step 14; input (Q) + Shimura reciprocity, `h = 1`, `L = 4n²`): if
`g = γ₁U` lies in `G_g`, so does `γ₁'·D_d U D_d⁻¹` for any `γ₁' ≡ D_d γ₁ D_d⁻¹ (mod L)`.
The witness shows `g b₀ ∈ J` (so `g ∈ G'`, `g` integral outside the primes of `n`) and
`g' b₀ ∉ J` (so `g' ∉ G'`): the block group is not Galois stable. -/
def galOK (n h : Nat) (S : List Nat) (base : List (V × V)) (pairs : List (List (V × V)))
    (w : GW) : Bool :=
  let L : Nat := 4 * n * n
  let Li : Int := (L : Int)
  let g1 := w.1
  let U := w.2.1
  let d := w.2.2.1
  let di := w.2.2.2.1
  let g2 := w.2.2.2.2
  h == 1 && detM g1 == 1 && detM g2 == 1 && Nat.gcd d L == 1 && (d * di) % L == 1 % L &&
    (g2.1 - g1.1) % Li == 0 && (g2.2.1 - g1.2.1 * (d : Int)) % Li == 0 &&
    (g2.2.2.1 - g1.2.2.1 * (di : Int)) % Li == 0 && (g2.2.2.2 - g1.2.2.2) % Li == 0 &&
    U.1 != 0 && U.2.2.1 != 0 && smoothB S U.2.2.2 && smoothB S U.1.natAbs &&
    smoothB S U.2.2.1.natAbs &&
    inX S base pairs (matMul g1 (U.1, U.2.1, 0, U.2.2.1)) &&
    !inX S base pairs (matMul g2 (U.1, (d : Int) * U.2.1, 0, U.2.2.1))

/-- `T^{1/2} W₃` (level 12) and `T^{1/2} W₇` (level 28), scaled to integer matrices. -/
def x12 : Mat := (18, 13, 24, 18)
def x28 : Mat := (42, 31, 56, 42)

theorem x_spec : matMul (2, 1, 0, 2) (3, 2, 12, 9) = x12 ∧ detM (3, 2, 12, 9) = 3 ∧
    matMul (2, 1, 0, 2) (7, 5, 28, 21) = x28 ∧ detM (7, 5, 28, 21) = 7 := by decide

/-- The groups excluded by the branch-value argument (step 15; `Vnat.Model.excl`), identified
exactly: `G' = Γ₀(m) ∪ x Γ₀(m)` (conjugated coordinates). `⟨Γ₀(12), T^{1/2}W₃⟩` at `(12, 1)` and
`(24, 2)` (12E, 24D: `F_K(P) = −10 ≠ 2 = −2κ`), `⟨Γ₀(28), T^{1/2}W₇⟩` at `(28, 1)` (28C:
`F_K(P) = −5 ≠ 2`; also genus 1, `accola28`). -/
def exclX : List (Nat × Nat × Mat) := [(12, 1, x12), (24, 2, x12), (28, 1, x28)]

/-- `J = {b₀, x b₀}` with `x b₀ ≠ b₀`: the block group is `⟨Γ₀(m), x⟩`. -/
def exclOK (n h : Nat) (S : List Nat) (base : List (V × V)) (pairs : List (List (V × V)))
    (J : List Nat) : Bool :=
  J.length == 2 && exclX.any fun e => e.1 == n && e.2.1 == h &&
    !inX S base [base] e.2.2 && inX S base pairs e.2.2

/-- **28C (Accola).** `V₄ = ⟨W₇, T^{1/2}⟩` acts on `X₀(28)` (genus 2) with quotients
`X₀(28)/W₇` (genus 0), `X(⟨Γ₀(28), T^{1/2}⟩) ≅ X₀(14)` (genus 1, conjugation by `diag(2,1)`),
`X(⟨Γ₀(28), T^{1/2}W₇⟩)`, and `X(K) ≅ X₀(14)/W₇` (genus 0). Accola's formula
`g(C) + 2 g(C/V₄) = Σ g(C/H)` gives genus `2 + 0 − 0 − 1 = 1` for `⟨Γ₀(28), T^{1/2}W₇⟩`.
The genera, by the genus formulas of paper I: -/
theorem accola28 : twelveG 28 = 24 ∧ genusZero 28 [1, 7] = true ∧ twelveG 14 = 12 ∧
    genusZero 14 [1, 7] = true ∧ (24 : Int) / 12 + 2 * 0 - 0 - 12 / 12 = 1 := by
  decide +kernel

/-- Indices `i, i+1, …` of `O` listed (strictly increasing) in `J`, returned as orbit tuples. -/
def pick : List (List Nat) → Nat → List Nat → List (List Nat)
  | [], _, _ => []
  | _, _, [] => []
  | t :: ts, i, j :: js => if i == j then t :: pick ts (i + 1) js else pick ts (i + 1) (j :: js)

def sortedLt (J : List Nat) : Bool := (J.zip J.tail).all fun x => decide (x.1 < x.2)

/-- The label of the group of block `J` at centre `d` (with Atkin–Lehner witnesses `al` and width
witnesses `rs`) is filtered, in `univ`, or excluded; `false` if a certificate check fails. -/
def linkJ (n h : Nat) (d : CD) (al : List (Nat × Mat × Nat)) (gw : Option GW)
    (rs : List (Nat × Nat)) (J : List Nat) : Bool :=
  let S := d.S
  let kps := S.map fun p => vpN p (n / h + 1) (n / h)
  let pts := pick d.O 0 J
  let base := (List.range S.length).map fun j => d.base.getD j (dV, dV)
  let pairs := pts.map fun t =>
    (List.range S.length).map fun j => (d.loc.getD j []).getD (t.getD j 0) (dV, dV)
  let cs := cuspList n
  let M := pairs.foldl (fun acc pt => acc ||| ptMask S kps h cs (2 ^ cs.length - 1) pt) 0
  sortedLt J && pts.length == J.length &&
  match gw with
  | some w => galOK n h S base pairs w
  | none =>
  if exclOK n h S base pairs J then true else
  match polesOf n cs M with
  | none => true
  | some poles =>
    let isal := J.all fun o => al.any fun w => w.2.2 == o
    let W := if isal then (al.filter fun w => J.contains w.2.2).map Prod.fst else []
    if isal && !genusZero (n / h) W then true else
    match rhoList n h S base pairs rs poles with
    | .bad => false
    | .filt => true
    | .ok rho =>
      let ts := typesOf n h rho
      ts.isEmpty || univ.contains ⟨n, h, W, !isal, poles, rho, ts⟩

/-- All listed blocks of a centre (`gws`: Galois witnesses, `rss`: width witnesses). -/
def linkCentre (n h : Nat) (d : CD) (al : List (Nat × Mat × Nat)) (gws : List (Option GW))
    (rss : List (List (Nat × Nat))) : Bool :=
  baseOK n h d && (List.range d.L.length).all fun b =>
    linkJ n h d al (gws.getD b none) (rss.getD b []) (d.L.getD b [])

/-- sanity: `onRay` on the base pair `(v₀, v₋₁)` at `p = 2` sees `∞ = (1 : 0)`, not `0 = (0 : 1)`. -/
theorem onRay_sanity :
    onRay 2 1 dV ⟨-1, 0, 0⟩ 1 0 = true ∧ onRay 2 1 dV ⟨-1, 0, 0⟩ 0 1 = false ∧
    onRay 2 1 dV ⟨-1, 0, 0⟩ 1 2 = true ∧ onRay 2 1 dV ⟨-1, 0, 0⟩ 1 1 = false := by
  decide +kernel

end MonsterCN.Link
