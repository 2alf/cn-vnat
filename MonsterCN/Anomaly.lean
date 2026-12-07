import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import MonsterCN.Data.Atlas

/-!
# The h-rule from the anomaly (arithmetic part of MAR-18)

For `g` of order `n` in the automorphism group of a holomorphic VOA, the anomaly of `⟨g⟩` is a class
in `H³(ℤ/n, U(1)) ≅ ℤ/n`, represented by the cocycle
`ω_a(x, y, z) = exp(2πi · a · x · (y + z − [y + z]_n) / n²)`; `h(g)` is its order.

* If `p ∣ n`, then `⟨g^p⟩ ≅ ℤ/(n/p)` (generator `g^p`) and `ω_a` restricts to `ω_{a mod n/p}`
  (substitute `x = p x'`, … and use `[p y' + p z']_n = p [y' + z']_{n/p}`).
* If `p ∤ n`, then `g^p` generates the same group, and changing the generator by the unit `p`
  multiplies the class by `p²`.

These two cocycle identities are standard and are **not** formalized here. What is formalized is the
arithmetic that turns them into the h-rule: in both cases the new order is `h / gcd(h, p)`.
-/

namespace MonsterCN.Anomaly

open MonsterCN

/-- Finite check of the restriction identity on the range of Monster element orders:
`(n/p) / gcd(n/p, a) = h / gcd(h, p)` with `h = n / gcd(n, a)`. -/
theorem restrict_identity :
    ∀ n, n < 120 → ∀ p ∈ monsterPrimes, n % p = 0 → ∀ a, a < n →
      (n / p) / Nat.gcd (n / p) a = (n / Nat.gcd n a) / Nat.gcd (n / Nat.gcd n a) p := by
  decide +kernel

/-- **Restriction (`p ∣ n`).** If the anomaly class of `⟨g⟩` is `a mod n`, of order `h`, then the
anomaly class `a mod n/p` of `⟨g^p⟩` has order `h / gcd(h, p)`. -/
theorem restrict_order {n p : ℕ} (hn : 0 < n) (hn' : n < 120) (hp : p ∈ monsterPrimes)
    (hpn : p ∣ n) (a : ℕ) :
    addOrderOf ((a : ZMod (n / p))) =
      addOrderOf ((a : ZMod n)) / Nat.gcd (addOrderOf ((a : ZMod n))) p := by
  have hp0 : 0 < p := by
    simp only [monsterPrimes, List.mem_cons, List.mem_nil_iff, or_false] at hp
    omega
  have hm : n / p ≠ 0 := by
    have : p ≤ n := Nat.le_of_dvd hn hpn
    exact (Nat.div_pos this hp0).ne'
  have hmdvd : n / p ∣ n := Nat.div_dvd_of_dvd hpn
  -- reduce `a` modulo `n`
  have e1 : ((a : ℕ) : ZMod n) = ((a % n : ℕ) : ZMod n) := (ZMod.natCast_mod a n).symm
  have e2 : ((a : ℕ) : ZMod (n / p)) = ((a % n : ℕ) : ZMod (n / p)) := by
    rw [ZMod.natCast_eq_natCast_iff']
    exact (Nat.mod_mod_of_dvd a hmdvd).symm
  rw [e1, e2, ZMod.addOrderOf_coe _ hm, ZMod.addOrderOf_coe _ hn.ne']
  exact restrict_identity n hn' p hp (Nat.mod_eq_zero_of_dvd hpn) (a % n) (Nat.mod_lt a hn)

/-- **Change of generator (`p ∤ n`).** Multiplying the class by `p²` keeps its order, and
`h / gcd(h, p) = h` since `h ∣ n`. -/
theorem coprime_order {n p : ℕ} (hn : 0 < n) (hcop : Nat.Coprime p n) (a : ℕ) :
    addOrderOf (((p ^ 2 * a : ℕ) : ZMod n)) =
      addOrderOf ((a : ZMod n)) / Nat.gcd (addOrderOf ((a : ZMod n))) p := by
  rw [ZMod.addOrderOf_coe _ hn.ne', ZMod.addOrderOf_coe _ hn.ne']
  have h1 : Nat.gcd n (p ^ 2 * a) = Nat.gcd n a := by
    rw [Nat.gcd_comm, Nat.Coprime.gcd_mul_left_cancel a (Nat.Coprime.pow_left 2 hcop), Nat.gcd_comm]
  have h2 : Nat.gcd (n / Nat.gcd n a) p = 1 := by
    have hd : n / Nat.gcd n a ∣ n := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left n a)
    exact Nat.Coprime.symm (Nat.Coprime.coprime_dvd_right hd hcop)
  rw [h1, h2, Nat.div_one]

/-! ## The cocycle identities -/

/-- The standard 3-cocycle on `ℤ/n`, as a rational number mod 1:
`ω_a(x, y, z) = a · x · (y + z − [y + z]_n) / n²` (for representatives `0 ≤ x, y, z < n`). -/
def omega (n a x y z : ℕ) : ℚ := (a * x * (y + z - (y + z) % n) : ℕ) / ((n : ℚ) ^ 2)

/-- Closed form: `y + z − [y + z]_n = n · ⌊(y + z)/n⌋`, so `ω_a(x,y,z) = a x ⌊(y+z)/n⌋ / n`. -/
theorem omega_eq (n a x y z : ℕ) (hn : 0 < n) :
    omega n a x y z = ((a * x * ((y + z) / n) : ℕ) : ℚ) / n := by
  unfold omega
  have hq : y + z - (y + z) % n = n * ((y + z) / n) := by
    have := Nat.div_add_mod (y + z) n
    omega
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [hq]
  simp only [Nat.cast_mul]
  field_simp

/-- **Restriction.** On the subgroup `p·ℤ/n ≅ ℤ/m` (`n = p m`, generator `p`), `ω_a` restricts to
the cocycle `ω_a` of `ℤ/m`. -/
theorem omega_restrict (p m a x y z : ℕ) (hp : 0 < p) (hm : 0 < m) :
    omega (p * m) a (p * x) (p * y) (p * z) = omega m a x y z := by
  rw [omega_eq _ _ _ _ _ (Nat.mul_pos hp hm), omega_eq _ _ _ _ _ hm, ← Nat.mul_add,
    Nat.mul_div_mul_left _ _ hp]
  have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  have hm' : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  simp only [Nat.cast_mul]
  field_simp

/-- `ω_a` on `ℤ/m` depends only on `a mod m` up to an integer, i.e. as a `U(1)`-valued cocycle. -/
theorem omega_shift (m a x y z : ℕ) (hm : 0 < m) :
    ∃ t : ℤ, omega m (a + m) x y z = omega m a x y z + t := by
  refine ⟨((x * ((y + z) / m) : ℕ) : ℤ), ?_⟩
  rw [omega_eq _ _ _ _ _ hm, omega_eq _ _ _ _ _ hm]
  have hm' : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  simp only [Int.cast_mul, Int.cast_natCast, Nat.cast_mul, Nat.cast_add]
  field_simp

end MonsterCN.Anomaly
