import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination
import MonsterCN.Derived

/-!
# The cusp lemma (MAR-18 / paper II)

`Γ₀(m)+W` (Conway's notation) consists of the Atkin–Lehner matrices
`(e a, b; m c, e d)` with `det = e`, for `e ∈ W` (`e ∣ m`, `gcd(e, m/e) = 1`), up to scalars.
Such a matrix sends `∞` to the cusp `(e a : m c)`. A cusp `(x : y)` of `ℙ¹(ℚ)` is written as a pair
of integers, and two pairs are the same cusp iff they are proportional.

* `alImage_iff`: for coprime `x, y`, the cusp `x/y` is the image of `∞` under some `W_e`
  iff `gcd(y, m) = m/e`.
* `pole_iff_orbit`: `Γ₀(n|h)+W = D⁻¹(Γ₀(n/h)+W)D` with `D = diag(h, 1)`, so the cusp `a/k`
  (`gcd(a, k) = 1`) lies in the orbit of `∞` iff `D(a/k) = ha/k` lies in the `Γ₀(n/h)+W`-orbit of
  `∞`; this holds iff `pole ⟨n, h, W⟩ |k|`, the Boolean test used in `Derived.lean`.
-/

namespace MonsterCN.Cusp

open MonsterCN MonsterCN.Derived

/-- The cusp `(x : y)` is the image of `∞` under an Atkin–Lehner matrix
`(e a, b; m c, e d)` of determinant `e`. -/
def ALImage (m e : ℕ) (x y : ℤ) : Prop :=
  ∃ a b c d : ℤ, (e : ℤ) * e * a * d - m * b * c = e ∧ x * (m * c) = y * (e * a)

/-- The cusp `(x : y)` lies in the `Γ₀(m)+W`-orbit of `∞`. -/
def InOrbit (m : ℕ) (W : List ℕ) (x y : ℤ) : Prop := ∃ e ∈ W, ALImage m e x y

/-- Proportional pairs give the same cusp. -/
theorem alImage_scale {m e : ℕ} {g x y : ℤ} (hg : g ≠ 0) :
    ALImage m e (g * x) (g * y) ↔ ALImage m e x y := by
  constructor
  · rintro ⟨a, b, c, d, h1, h2⟩
    refine ⟨a, b, c, d, h1, mul_left_cancel₀ hg ?_⟩
    linear_combination h2
  · rintro ⟨a, b, c, d, h1, h2⟩
    exact ⟨a, b, c, d, h1, by linear_combination g * h2⟩

theorem inOrbit_scale {m : ℕ} {W : List ℕ} {g x y : ℤ} (hg : g ≠ 0) :
    InOrbit m W (g * x) (g * y) ↔ InOrbit m W x y := by
  simp only [InOrbit, alImage_scale hg]

/-- **Cusp lemma.** For coprime `x, y`: `x/y = W_e(∞)` for some Atkin–Lehner `W_e` of level `m`
iff `gcd(y, m) = m/e`. -/
theorem alImage_iff {m e : ℕ} (hm : 0 < m) (he0 : 0 < e) (he : e ∣ m)
    (hcop : Nat.Coprime e (m / e)) {x y : ℤ} (hxy : IsCoprime x y) :
    ALImage m e x y ↔ Int.gcd y m = m / e := by
  obtain ⟨f, rfl⟩ := he
  have hf : e * f / e = f := Nat.mul_div_cancel_left f he0
  rw [hf] at hcop ⊢
  have hf0 : 0 < f := Nat.pos_of_mul_pos_left hm
  have he' : (e : ℤ) ≠ 0 := by exact_mod_cast he0.ne'
  constructor
  · rintro ⟨a, b, c, d, hdet, hx⟩
    push_cast at hdet hx
    have h1 : (e : ℤ) * a * d - f * b * c = 1 := by
      refine mul_left_cancel₀ he' ?_
      linear_combination hdet
    have h2 : x * (f * c) = y * a := by
      refine mul_left_cancel₀ he' ?_
      linear_combination hx
    have hac : IsCoprime a ((f : ℤ) * c) := ⟨e * d, -b, by linear_combination h1⟩
    have hce : IsCoprime c (e : ℤ) := ⟨-(f * b), a * d, by linear_combination h1⟩
    have hy1 : y ∣ (f : ℤ) * c :=
      hxy.symm.dvd_of_dvd_mul_left ⟨a, by rw [h2]⟩
    have hy2 : (f : ℤ) * c ∣ y :=
      hac.symm.dvd_of_dvd_mul_right ⟨x, by rw [← h2]; ring⟩
    have hya : y.natAbs = f * c.natAbs := by
      rw [Nat.dvd_antisymm (Int.natAbs_dvd_natAbs.mpr hy1) (Int.natAbs_dvd_natAbs.mpr hy2),
        Int.natAbs_mul, Int.natAbs_natCast]
    have hce' : Nat.gcd c.natAbs e = 1 := by
      have := Int.isCoprime_iff_gcd_eq_one.mp hce
      simpa [Int.gcd] using this
    rw [Int.gcd, hya, Int.natAbs_natCast, Nat.mul_comm e f, Nat.gcd_mul_left, hce', Nat.mul_one]
  · intro hg
    have hfy : (f : ℤ) ∣ y := by
      have : ((Int.gcd y ((e * f : ℕ) : ℤ) : ℕ) : ℤ) ∣ y := Int.gcd_dvd_left _ _
      rwa [hg] at this
    obtain ⟨c, rfl⟩ := hfy
    have hce : IsCoprime c (e : ℤ) := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      have h' : Nat.gcd (f * c.natAbs) (f * e) = f := by
        have := hg
        rwa [Int.gcd, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast,
          Nat.mul_comm e f] at this
      rw [Nat.gcd_mul_left] at h'
      have : Nat.gcd c.natAbs e = 1 := by
        have := Nat.eq_of_mul_eq_mul_left hf0 (h'.trans (Nat.mul_one f).symm)
        exact this
      simpa [Int.gcd] using this
    have hef : IsCoprime (e : ℤ) (f : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
    have hey : IsCoprime (e : ℤ) ((f : ℤ) * c) := hef.mul_right hce.symm
    have hexy : IsCoprime ((e : ℤ) * x) ((f : ℤ) * c) := hey.mul_left hxy
    obtain ⟨u, v, huv⟩ := hexy
    refine ⟨x, -v, c, u, ?_, ?_⟩
    · push_cast
      linear_combination (e : ℤ) * huv
    · push_cast
      ring

/-- **Cusp lemma for `Γ₀(n|h)+W`.** For `gcd(a, k) = 1`, the cusp `a/k` is equivalent to `∞`
under `Γ₀(n|h)+W` iff `pole ⟨n, h, W⟩ |k|`. -/
theorem pole_iff_orbit {n h : ℕ} {W : List ℕ} (hn : 0 < n) (hh : 0 < h) (hhn : h ∣ n)
    (hW : ∀ e ∈ W, 0 < e ∧ e ∣ n / h ∧ Nat.Coprime e (n / h / e)) {a k : ℤ}
    (hak : IsCoprime a k) :
    InOrbit (n / h) W (h * a) k ↔ pole ⟨n, h, W⟩ k.natAbs = true := by
  have hm : 0 < n / h := Nat.div_pos (Nat.le_of_dvd hn hhn) hh
  set g := Int.gcd ((h : ℤ) * a) k with hgdef
  have hgN : g = Nat.gcd h k.natAbs := by
    have hc : Nat.Coprime a.natAbs k.natAbs := by
      have := Int.isCoprime_iff_gcd_eq_one.mp hak
      simpa [Int.gcd] using this
    rw [hgdef, Int.gcd, Int.natAbs_mul, Int.natAbs_natCast, Nat.Coprime.gcd_mul_right_cancel h hc]
  have hgpos : 0 < g := by rw [hgN]; exact Nat.gcd_pos_of_pos_left _ hh
  have hg0 : (g : ℤ) ≠ 0 := by exact_mod_cast hgpos.ne'
  have hx : (h : ℤ) * a = g * ((h * a) / g) :=
    (Int.mul_ediv_cancel' (Int.gcd_dvd_left _ _)).symm
  have hy : k = g * (k / g) := (Int.mul_ediv_cancel' (Int.gcd_dvd_right _ _)).symm
  have hcop : IsCoprime ((h * a : ℤ) / g) (k / g) :=
    Int.isCoprime_iff_gcd_eq_one.mpr (Int.gcd_div_gcd_div_gcd hgpos)
  have hyabs : (k / (g : ℤ)).natAbs = k.natAbs / Nat.gcd h k.natAbs := by
    rw [← hgN, Int.natAbs_ediv_of_dvd (Int.gcd_dvd_right _ _), Int.natAbs_natCast]
  conv_lhs => rw [hx, hy]
  rw [inOrbit_scale hg0]
  simp only [InOrbit, pole, List.any_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨e, he, hal⟩
    obtain ⟨he0, hed, hec⟩ := hW e he
    refine ⟨e, he, ?_⟩
    rw [← (alImage_iff hm he0 hed hec hcop).mp hal, Int.gcd, hyabs, Int.natAbs_natCast]
  · rintro ⟨e, he, hge⟩
    obtain ⟨he0, hed, hec⟩ := hW e he
    refine ⟨e, he, (alImage_iff hm he0 hed hec hcop).mpr ?_⟩
    rw [Int.gcd, hyabs, Int.natAbs_natCast]
    exact hge

end MonsterCN.Cusp
