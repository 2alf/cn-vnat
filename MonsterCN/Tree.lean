import MonsterCN.Data.Atlas

/-!
# Vertices of the Bruhat–Tits tree of `PGL₂(ℚ_p)`, with integer arithmetic only

A vertex is the homothety class of a `ℤ_p`-lattice in `ℚ_p²`. Every class has a unique
representative `ℤ_p (p^a, 0) + ℤ_p (b, 1)` with `b ∈ ℤ[1/p] / p^a ℤ_p`; we store `b = B / p^e` with
`0 ≤ b < p^a` and `e = 0` or `p ∤ B`.

`canon p x₁ y₁ x₂ y₂` returns the class of the span of the integer columns `(x₁,y₁)`, `(x₂,y₂)`;
`act p g v` applies an integer matrix `g` (columns convention) to a vertex. These are plain
computable definitions: they are used to *recompute*, inside the kernel, the finite tables of the
group-classification certificate (`Classify*.lean`).
-/

namespace MonsterCN.Tree

/-- A vertex `ℤ_p (p^a, 0) + ℤ_p (B/p^e, 1)`. -/
structure V where
  a : Int
  B : Nat
  e : Nat
deriving DecidableEq, Repr

/-- `p`-adic valuation of a natural number (`0 ↦ 0`), with fuel. -/
def vpN (p : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | f + 1, x => if x ≠ 0 ∧ x % p = 0 then 1 + vpN p f (x / p) else 0

/-- `p`-adic valuation of an integer; the fuel `|x| + 1` always suffices (`TreeSpec.vpI_spec`). -/
def vpI (p : Nat) (x : Int) : Nat := vpN p (x.natAbs + 1) x.natAbs

/-- `b^e mod m` by binary recursion (fuel = number of bits). -/
def powMod (m : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 1 % m
  | f + 1, b, e =>
    if e = 0 then 1 % m
    else
      let r := powMod m f (b * b % m) (e / 2)
      if e % 2 = 1 then r * b % m else r

/-- inverse of a unit `u` modulo `p^k` (`k ≥ 1`), via Euler (fuel `e + 1` suffices). -/
def invMod (p k u : Nat) : Nat :=
  let M := p ^ k
  let e := p ^ (k - 1) * (p - 1) - 1
  powMod M (e + 1) (u % M) e

/-- strip factors `p` from `B` while `e > 0`. -/
def norm (p : Nat) : Nat → Nat → Nat → Nat × Nat
  | 0, B, e => (B, e)
  | f + 1, B, e => if e > 0 ∧ B % p = 0 then norm p f (B / p) (e - 1) else (B, e)

/-- The numerator `B₀ ∈ [0, p^k)` of the canonical `b = B₀ / p^v ≡ x_w / y_w (mod p^{k-v})`. -/
def canonB (p : Nat) (xw yw : Int) (v k : Nat) : Nat :=
  let M := p ^ k
  let u := yw.natAbs / p ^ v
  let xwm := (xw % (M : Int)).toNat
  let ui := invMod p k u
  if yw < 0 then (M - xwm * ui % M) % M else xwm * ui % M

/-- The class of the `ℤ_p`-span of `(xw,yw)`, `(xo,yo)` when `v_p(yw) ≤ v_p(yo)`, `yw ≠ 0`. -/
def canonW (p : Nat) (xw yw xo yo : Int) : V :=
  let v := vpI p yw
  let D := xo * yw - yo * xw
  let a : Int := (vpI p D : Int) - 2 * (v : Int)
  let k : Int := a + v
  if k ≤ 0 then ⟨a, 0, 0⟩
  else
    let r := norm p (v + 1) (canonB p xw yw v k.toNat) v
    ⟨a, r.1, r.2⟩

/-- The class of the `ℤ_p`-span of the integer columns `(x₁,y₁)`, `(x₂,y₂)` (not both `y = 0`):
the column of smaller `y`-valuation goes first (`TreeSpec.canon_sound`). -/
def canon (p : Nat) (x1 y1 x2 y2 : Int) : V :=
  if (y2 == 0 || (y1 != 0 && decide (vpI p y1 ≤ vpI p y2))) = true then canonW p x1 y1 x2 y2
  else canonW p x2 y2 x1 y1

/-- integer basis columns of (a scalar multiple of) the vertex lattice. -/
def cols (p : Nat) (x : V) : (Int × Int) × (Int × Int) :=
  let s : Nat := x.e + (if x.a < 0 then (-x.a).toNat else 0)
  (((p ^ (x.a + s).toNat : Nat), 0), ((x.B * p ^ (s - x.e) : Nat), (p ^ s : Nat)))

/-- An integer matrix `(m₁₁ m₁₂; m₂₁ m₂₂)`. -/
abbrev Mat := Int × Int × Int × Int

def act (p : Nat) (g : Mat) (x : V) : V :=
  let ((c1, d1), (c2, d2)) := cols p x
  let (A, B, C, D) := g
  canon p (A * c1 + B * d1) (C * c1 + D * d1) (A * c2 + B * d2) (C * c2 + D * d2)

/-- sanity: the root vertex is fixed by `SL₂(ℤ)` generators, and `diag(p,1)` moves it. -/
theorem sanity :
    act 2 (1, 1, 0, 1) ⟨0, 0, 0⟩ = ⟨0, 0, 0⟩ ∧ act 2 (0, -1, 1, 0) ⟨0, 0, 0⟩ = ⟨0, 0, 0⟩ ∧
    act 2 (2, 0, 0, 1) ⟨0, 0, 0⟩ = ⟨1, 0, 0⟩ ∧ act 3 (1, 0, 3, 1) ⟨-1, 0, 0⟩ = ⟨-1, 0, 0⟩ := by
  decide +kernel

end MonsterCN.Tree
