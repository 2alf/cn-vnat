import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import MonsterCN.Tree

/-!
# Correctness of the integer lattice normal form (`Tree.lean`)

The certificates compute with `Tree.canon` / `Tree.act`. Here we prove what they compute: the
homothety class of a `ℤ_(p)`-lattice in `ℚ²` (Part 2–4), so that equalities **and inequalities** of
computed vertices are statements about lattices.

Part 1: the arithmetic helpers (`vpN`, `powMod`, `invMod`, `norm`) are correct; the fuel used in
`Tree.lean` (`|x| + 1`, `e + 1`, `v + 1`) always suffices.
-/

set_option linter.unusedSectionVars false

namespace MonsterCN.TreeSpec

open MonsterCN.Tree

/-! ## Part 1: arithmetic -/

theorem vpN_zero (p f : ℕ) : vpN p f 0 = 0 := by
  cases f <;> simp [vpN]

/-- `vpN` with enough fuel splits `x = p^v · u`, `p ∤ u`. -/
theorem vpN_spec (p : ℕ) [hp : Fact p.Prime] : ∀ f x, x < f → x ≠ 0 →
    ∃ u, x = p ^ vpN p f x * u ∧ ¬ p ∣ u := by
  intro f
  induction f with
  | zero => intro x hx; omega
  | succ f ih =>
    intro x hx hx0
    simp only [vpN]
    split_ifs with h
    · obtain ⟨-, hdvd⟩ := h
      have hd : p ∣ x := Nat.dvd_of_mod_eq_zero hdvd
      have hp2 := hp.out.two_le
      have hlt : x / p < f := by
        have : x / p < x := Nat.div_lt_self (Nat.pos_of_ne_zero hx0) (by omega)
        omega
      obtain ⟨y, rfl⟩ := hd
      have hy : y ≠ 0 := by rintro rfl; simp at hx0
      rw [Nat.mul_div_cancel_left _ hp.out.pos] at hlt ⊢
      obtain ⟨u, hu, hpu⟩ := ih y hlt hy
      refine ⟨u, ?_, hpu⟩
      rw [pow_add, pow_one, mul_assoc, ← hu, mul_comm]
    · refine ⟨x, by simp, ?_⟩
      intro hd
      exact h ⟨hx0, Nat.mod_eq_zero_of_dvd hd⟩

theorem vpI_spec (p : ℕ) [Fact p.Prime] (x : ℤ) (hx : x ≠ 0) :
    ∃ u, x.natAbs = p ^ vpI p x * u ∧ ¬ p ∣ u :=
  vpN_spec p _ _ (Nat.lt_succ_self _) (Int.natAbs_ne_zero.mpr hx)

theorem powMod_spec (m : ℕ) : ∀ f b e, e < f → powMod m f b e = b ^ e % m := by
  intro f
  induction f with
  | zero => intro b e he; omega
  | succ f ih =>
    intro b e he
    simp only [powMod]
    split_ifs with h0 h1
    · simp [h0]
    · have hlt : e / 2 < f := by omega
      rw [ih _ _ hlt]
      have he' : e = 2 * (e / 2) + 1 := by omega
      conv_rhs => rw [he']
      rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod, sq]
      simp [Nat.mul_mod, Nat.pow_mod]
    · have hlt : e / 2 < f := by omega
      rw [ih _ _ hlt]
      have he' : e = 2 * (e / 2) := by omega
      conv_rhs => rw [he']
      rw [pow_mul, sq, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod]

theorem invMod_spec (p k u : ℕ) [hp : Fact p.Prime] (hk : 1 ≤ k) (hu : ¬ p ∣ u) :
    u * invMod p k u % p ^ k = 1 % p ^ k := by
  have hp1 := hp.out.one_lt
  have htot : Nat.totient (p ^ k) = p ^ (k - 1) * (p - 1) := Nat.totient_prime_pow hp.out (by omega)
  have hpos : 0 < p ^ (k - 1) * (p - 1) :=
    Nat.mul_pos (pow_pos hp.out.pos _) (by omega)
  simp only [invMod]
  rw [powMod_spec _ _ _ _ (Nat.lt_succ_self _)]
  have hcop : Nat.Coprime u (p ^ k) :=
    Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr hu).symm
  have heul := Nat.ModEq.pow_totient hcop
  rw [htot] at heul
  have h1 : (u % p ^ k) ^ (p ^ (k - 1) * (p - 1) - 1) % p ^ k ≡
      u ^ (p ^ (k - 1) * (p - 1) - 1) [MOD p ^ k] :=
    (Nat.mod_modEq _ _).trans ((Nat.mod_modEq u _).pow _)
  have h2 := Nat.ModEq.mul_left u h1
  rw [← pow_succ', Nat.sub_add_cancel hpos] at h2
  exact h2.trans heul

/-- `norm` strips common factors `p` without changing `B / p^e`, and ends reduced. -/
theorem norm_spec (p : ℕ) [hp : Fact p.Prime] : ∀ f B e, e ≤ f →
    ((norm p f B e).1 : ℚ) / (p : ℚ) ^ (norm p f B e).2 = (B : ℚ) / (p : ℚ) ^ e ∧
    ((norm p f B e).2 = 0 ∨ ¬ p ∣ (norm p f B e).1) ∧ (norm p f B e).2 ≤ e := by
  intro f
  induction f with
  | zero =>
    intro B e he
    have : e = 0 := by omega
    subst this
    simp [norm]
  | succ f ih =>
    intro B e he
    simp only [norm]
    split_ifs with h
    · obtain ⟨he0, hB⟩ := h
      obtain ⟨h1, h2, h3⟩ := ih (B / p) (e - 1) (by omega)
      refine ⟨?_, h2, by omega⟩
      rw [h1]
      have hd : p ∣ B := Nat.dvd_of_mod_eq_zero hB
      obtain ⟨c, rfl⟩ := hd
      have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
      rw [Nat.mul_div_cancel_left _ hp.out.pos]
      have : e = (e - 1) + 1 := by omega
      conv_rhs => rw [this, pow_succ]
      push_cast
      field_simp
    · refine ⟨rfl, ?_, le_refl _⟩
      by_cases he0 : e = 0
      · exact Or.inl he0
      · right
        intro hd
        exact h ⟨by omega, Nat.mod_eq_zero_of_dvd hd⟩

/-! ## Part 2: lattice classes

A `ℤ_(p)`-lattice in `ℚ²` is given by a basis matrix `X` (columns); `X` and `Y` span homothetic
lattices iff `X = c • (Y * M)` with `c ≠ 0` and `M ∈ GL₂(ℤ_(p))` (`LEq`). -/

/-- `q ∈ ℤ_(p)`. -/
def PInt (p : ℕ) (q : ℚ) : Prop := ¬ p ∣ q.den

/-- `q ∈ ℤ_(p)ˣ`. -/
def PUnit (p : ℕ) (q : ℚ) : Prop := q ≠ 0 ∧ PInt p q ∧ PInt p q⁻¹

abbrev M2 := Matrix (Fin 2) (Fin 2) ℚ

/-- Homothety of the lattices spanned by the columns. -/
def LEq (p : ℕ) (X Y : M2) : Prop :=
  ∃ c : ℚ, c ≠ 0 ∧ ∃ M : M2, (∀ i j, PInt p (M i j)) ∧ PUnit p M.det ∧ X = c • (Y * M)

section PInt

variable {p : ℕ} [hp : Fact p.Prime]

theorem PInt.mul {q r : ℚ} (hq : PInt p q) (hr : PInt p r) : PInt p (q * r) := fun h =>
  ((Nat.Prime.dvd_mul hp.out).not.mpr (not_or.mpr ⟨hq, hr⟩)) (h.trans (Rat.mul_den_dvd q r))

theorem PInt.add {q r : ℚ} (hq : PInt p q) (hr : PInt p r) : PInt p (q + r) := fun h =>
  ((Nat.Prime.dvd_mul hp.out).not.mpr (not_or.mpr ⟨hq, hr⟩)) (h.trans (Rat.add_den_dvd q r))

theorem PInt.neg {q : ℚ} (hq : PInt p q) : PInt p (-q) := by
  unfold PInt; rwa [Rat.den_neg_eq_den]

theorem PInt.sub {q r : ℚ} (hq : PInt p q) (hr : PInt p r) : PInt p (q - r) := by
  rw [sub_eq_add_neg]; exact hq.add hr.neg

theorem PInt.intCast (z : ℤ) : PInt p (z : ℚ) := by
  simp [PInt, hp.out.ne_one]

theorem PInt.natCast (z : ℕ) : PInt p (z : ℚ) := by
  simpa using PInt.intCast (p := p) (z : ℤ)

theorem PInt.zero : PInt p 0 := by simpa using PInt.natCast (p := p) 0

theorem PInt.one : PInt p 1 := by simpa using PInt.natCast (p := p) 1

theorem PInt.inv_natCast {u : ℕ} (hu : ¬ p ∣ u) : PInt p (u : ℚ)⁻¹ := by
  unfold PInt
  rw [Rat.inv_natCast_den]
  split_ifs
  · simp [hp.out.ne_one]
  · exact hu

theorem PInt.div_natCast (z : ℤ) {u : ℕ} (hu : ¬ p ∣ u) : PInt p ((z : ℚ) / u) := by
  rw [div_eq_mul_inv]; exact (PInt.intCast z).mul (PInt.inv_natCast hu)

theorem PInt.pow {q : ℚ} (hq : PInt p q) (n : ℕ) : PInt p (q ^ n) := by
  induction n with
  | zero => simpa using PInt.one
  | succ n ih => rw [pow_succ]; exact ih.mul hq

theorem PUnit.mul {q r : ℚ} (hq : PUnit p q) (hr : PUnit p r) : PUnit p (q * r) :=
  ⟨mul_ne_zero hq.1 hr.1, hq.2.1.mul hr.2.1, by rw [mul_inv]; exact hq.2.2.mul hr.2.2⟩

theorem PUnit.inv {q : ℚ} (hq : PUnit p q) : PUnit p q⁻¹ :=
  ⟨inv_ne_zero hq.1, hq.2.2, by rw [inv_inv]; exact hq.2.1⟩

theorem PUnit.one : PUnit p 1 := ⟨one_ne_zero, PInt.one, by simpa using PInt.one⟩

theorem PUnit.neg {q : ℚ} (hq : PUnit p q) : PUnit p (-q) :=
  ⟨neg_ne_zero.mpr hq.1, hq.2.1.neg, by rw [inv_neg]; exact hq.2.2.neg⟩

theorem PUnit.natCast {u : ℕ} (hu : ¬ p ∣ u) : PUnit p (u : ℚ) := by
  refine ⟨?_, PInt.natCast u, PInt.inv_natCast hu⟩
  have : u ≠ 0 := by rintro rfl; exact hu (dvd_zero p)
  exact_mod_cast this

end PInt

section LEq

variable {p : ℕ} [hp : Fact p.Prime]

theorem mat_entries_mul {M N : M2} (hM : ∀ i j, PInt p (M i j)) (hN : ∀ i j, PInt p (N i j)) :
    ∀ i j, PInt p ((M * N) i j) := by
  intro i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  exact ((hM i 0).mul (hN 0 j)).add ((hM i 1).mul (hN 1 j))

theorem one_entries : ∀ i j, PInt p ((1 : M2) i j) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [PInt.one, PInt.zero]

theorem LEq.refl (X : M2) : LEq p X X :=
  ⟨1, one_ne_zero, 1, one_entries, by simpa using PUnit.one, by simp⟩

theorem LEq.trans {X Y Z : M2} (h1 : LEq p X Y) (h2 : LEq p Y Z) : LEq p X Z := by
  obtain ⟨c, hc, M, hM, hdM, rfl⟩ := h1
  obtain ⟨c', hc', N, hN, hdN, rfl⟩ := h2
  refine ⟨c * c', mul_ne_zero hc hc', N * M, mat_entries_mul hN hM, ?_, ?_⟩
  · rw [Matrix.det_mul]; exact hdN.mul hdM
  · rw [Matrix.smul_mul, Matrix.mul_assoc, smul_smul, mul_comm c c']

theorem LEq.symm {X Y : M2} (h : LEq p X Y) : LEq p Y X := by
  obtain ⟨c, hc, M, hM, hdM, rfl⟩ := h
  refine ⟨c⁻¹, inv_ne_zero hc, M.det⁻¹ • M.adjugate, ?_, ?_, ?_⟩
  · intro i j
    rw [Matrix.smul_apply, Matrix.adjugate_fin_two]
    fin_cases i <;> fin_cases j <;> simp only [smul_eq_mul] <;>
      first
      | exact hdM.2.2.mul (hM _ _)
      | exact hdM.2.2.mul (hM _ _).neg
      | (simp; first | exact hdM.2.2.mul (hM _ _) | exact hdM.2.2.mul (hM _ _).neg)
  · rw [Matrix.det_smul, Matrix.det_adjugate]
    simp only [Fintype.card_fin]
    have : (M.det⁻¹) ^ 2 * M.det ^ (2 - 1) = M.det⁻¹ := by
      norm_num
      field_simp [hdM.1]
    rw [this]
    exact hdM.inv
  · rw [Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_smul, Matrix.mul_adjugate, smul_smul,
      smul_smul, Matrix.mul_smul, Matrix.mul_one]
    rw [inv_mul_cancel₀ hc, inv_mul_cancel₀ hdM.1, one_smul, one_smul]

theorem LEq.smul {X : M2} {c : ℚ} (hc : c ≠ 0) : LEq p (c • X) X :=
  ⟨c, hc, 1, one_entries, by simpa using PUnit.one, by simp⟩

theorem LEq.mul_right {X M : M2} (hM : ∀ i j, PInt p (M i j)) (hd : PUnit p M.det) :
    LEq p (X * M) X :=
  ⟨1, one_ne_zero, M, hM, hd, by simp⟩

theorem LEq.mul_left {X Y : M2} (g : M2) (h : LEq p X Y) : LEq p (g * X) (g * Y) := by
  obtain ⟨c, hc, M, hM, hdM, rfl⟩ := h
  exact ⟨c, hc, M, hM, hdM, by rw [Matrix.mul_smul, Matrix.mul_assoc]⟩

end LEq

/-! ## Part 3: `canon` computes the lattice class -/

/-- The lattice of a vertex `⟨a, B, e⟩`: columns `(p^a, 0)`, `(B/p^e, 1)`. -/
def latt (p : ℕ) (x : V) : M2 := !![(p : ℚ) ^ x.a, (x.B : ℚ) / (p : ℚ) ^ x.e; 0, 1]

/-- The matrix with integer columns `(x₁, y₁)`, `(x₂, y₂)`. -/
def colsM (x1 y1 x2 y2 : ℤ) : M2 := !![(x1 : ℚ), x2; y1, y2]

section Canon

variable {p : ℕ} [hp : Fact p.Prime]

theorem PInt.of_abs {q : ℚ} (h : PInt p |q|) : PInt p q := by
  rcases abs_choice q with h1 | h1
  · rwa [h1] at h
  · rw [h1] at h; simpa using h.neg

theorem natAbs_cast (x : ℤ) : (x.natAbs : ℚ) = |(x : ℚ)| := by
  rw [Nat.cast_natAbs, Int.cast_abs]

/-- `p`-adic integrality of a ratio of integers from the valuations. -/
theorem pint_ratio (yw yo : ℤ) (hyw : yw ≠ 0) (hyo : yo ≠ 0) (h : vpI p yw ≤ vpI p yo) :
    PInt p ((yo : ℚ) / yw) := by
  obtain ⟨uw, hw, hpw⟩ := vpI_spec p yw hyw
  obtain ⟨uo, ho, hpo⟩ := vpI_spec p yo hyo
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
  have huw : (uw : ℚ) ≠ 0 := by
    have : uw ≠ 0 := by rintro rfl; exact hpw (dvd_zero p)
    exact_mod_cast this
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have key : (yo.natAbs : ℚ) / yw.natAbs = (((p ^ d * uo : ℕ) : ℤ) : ℚ) / (uw : ℕ) := by
    rw [ho, hw, hd]
    push_cast
    rw [pow_add]
    field_simp
  have h1 : PInt p ((yo.natAbs : ℚ) / yw.natAbs) := key ▸ PInt.div_natCast _ hpw
  rw [natAbs_cast, natAbs_cast, ← abs_div] at h1
  exact PInt.of_abs h1

/-- `y_w² p^a / D` is a `p`-adic unit when `a = v_p(D) − 2 v_p(y_w)`. -/
theorem punit_Q (yw D : ℤ) (hyw : yw ≠ 0) (hD : D ≠ 0) :
    PUnit p ((yw : ℚ) ^ 2 * (p : ℚ) ^ ((vpI p D : ℤ) - 2 * (vpI p yw : ℤ)) / D) := by
  obtain ⟨uw, hw, hpw⟩ := vpI_spec p yw hyw
  obtain ⟨uD, hDu, hpD⟩ := vpI_spec p D hD
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have huD : (uD : ℚ) ≠ 0 := by
    have : uD ≠ 0 := by rintro rfl; exact hpD (dvd_zero p)
    exact_mod_cast this
  have hsq : (yw : ℚ) ^ 2 = ((yw.natAbs : ℕ) : ℚ) ^ 2 := by
    rw [natAbs_cast, sq_abs]
  have hz : (p : ℚ) ^ ((vpI p D : ℤ) - 2 * (vpI p yw : ℤ)) =
      (p : ℚ) ^ vpI p D / (p : ℚ) ^ (2 * vpI p yw) := by
    rw [zpow_sub₀ hp0, show (2 * (vpI p yw : ℤ)) = ((2 * vpI p yw : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast, zpow_natCast]
  have hU : PUnit p ((uw : ℚ) ^ 2 * (uD : ℚ)⁻¹) := by
    rw [sq]; exact ((PUnit.natCast hpw).mul (PUnit.natCast hpw)).mul (PUnit.natCast hpD).inv
  rcases Int.natAbs_eq D with h | h
  · have hDq : (D : ℚ) = (D.natAbs : ℚ) := by
      have := congrArg (Int.cast : ℤ → ℚ) h; rwa [Int.cast_natCast] at this
    have : (yw : ℚ) ^ 2 * (p : ℚ) ^ ((vpI p D : ℤ) - 2 * (vpI p yw : ℤ)) / D =
        (uw : ℚ) ^ 2 * (uD : ℚ)⁻¹ := by
      rw [hsq, hz, hDq, hw, hDu]
      push_cast
      field_simp
      ring
    rw [this]; exact hU
  · have hDq : (D : ℚ) = -(D.natAbs : ℚ) := by
      have := congrArg (Int.cast : ℤ → ℚ) h; rwa [Int.cast_neg, Int.cast_natCast] at this
    have : (yw : ℚ) ^ 2 * (p : ℚ) ^ ((vpI p D : ℤ) - 2 * (vpI p yw : ℤ)) / D =
        -((uw : ℚ) ^ 2 * (uD : ℚ)⁻¹) := by
      rw [hsq, hz, hDq, hw, hDu]
      push_cast
      field_simp
      ring
    rw [this]; exact hU.neg

/-- The basis change: from `(x_w, y_w), (x_o, y_o)` to `(p^a, 0), (b, 1)`. -/
theorem key_step (xw yw xo yo : ℤ) (a : ℤ) (b : ℚ) (hyw : yw ≠ 0)
    (hD : xo * yw - yo * xw ≠ 0)
    (hQ : PUnit p ((yw : ℚ) ^ 2 * (p : ℚ) ^ a / ((xo * yw - yo * xw : ℤ) : ℚ)))
    (hρ : PInt p ((yo : ℚ) / yw))
    (hb : PInt p ((b - (xw : ℚ) / yw) / (p : ℚ) ^ a)) :
    LEq p !![(p : ℚ) ^ a, b; 0, 1] (colsM xw yw xo yo) := by
  set Q := (yw : ℚ) ^ 2 * (p : ℚ) ^ a / ((xo * yw - yo * xw : ℤ) : ℚ) with hQdef
  set ρ := (yo : ℚ) / yw with hρdef
  set β := (b - (xw : ℚ) / yw) / (p : ℚ) ^ a with hβdef
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hpa : (p : ℚ) ^ a ≠ 0 := zpow_ne_zero _ hp0
  have hyw' : (yw : ℚ) ≠ 0 := by exact_mod_cast hyw
  have hD' : (xo : ℚ) * yw - yo * xw ≠ 0 := by exact_mod_cast hD
  have hD'' : -((xw : ℚ) * yo) + yw * xo ≠ 0 := by
    intro h; apply hD'; linarith
  have hD3 : (yw : ℚ) * xo - yo * xw ≠ 0 := by intro h; apply hD'; linarith
  have hQ1 : Q * ((xo : ℚ) - ρ * xw) = yw * (p : ℚ) ^ a := by
    rw [hQdef, hρdef]; push_cast; field_simp
  have hρ1 : ρ * yw = yo := by rw [hρdef]; field_simp
  have hβ1 : β * (p : ℚ) ^ a = b - xw / yw := by rw [hβdef]; field_simp
  have hxw : (yw : ℚ) * (xw / yw) = xw := by field_simp
  set N : M2 := !![-ρ * Q, 1 - ρ * Q * β; Q, Q * β] with hN
  have hmat : colsM xw yw xo yo * N = (yw : ℚ) • !![(p : ℚ) ^ a, b; 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [colsM, hN, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination hQ1
    · linear_combination β * hQ1 + (yw : ℚ) * hβ1 - hxw
    · linear_combination (-Q) * hρ1
    · linear_combination (-Q * β) * hρ1
  refine ⟨(yw : ℚ)⁻¹, inv_ne_zero hyw', N, ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j
    · show PInt p (-ρ * Q); rw [neg_mul]; exact (hρ.mul hQ.2.1).neg
    · show PInt p (1 - ρ * Q * β); exact PInt.one.sub ((hρ.mul hQ.2.1).mul hb)
    · show PInt p Q; exact hQ.2.1
    · show PInt p (Q * β); exact hQ.2.1.mul hb
  · rw [hN, Matrix.det_fin_two_of]
    have : -ρ * Q * (Q * β) - (1 - ρ * Q * β) * Q = -Q := by ring
    rw [this]; exact hQ.neg
  · rw [hmat, smul_smul, inv_mul_cancel₀ hyw', one_smul]

/-- `y = s · p^{v_p(y)} · u`, `s = ±1`, `p ∤ u`. -/
theorem int_form (y : ℤ) (hy : y ≠ 0) :
    ∃ s u : ℤ, (s = 1 ∨ s = -1) ∧ 0 < u ∧ ¬ (p : ℤ) ∣ u ∧ y = s * ((p : ℤ) ^ vpI p y * u) ∧
      y.natAbs / p ^ vpI p y = u.toNat := by
  obtain ⟨u, hu, hpu⟩ := vpI_spec p y hy
  set v := vpI p y with hv
  have hu0 : u ≠ 0 := by rintro rfl; exact hpu (dvd_zero p)
  have hdiv : y.natAbs / p ^ v = u := by
    rw [hu, Nat.mul_div_cancel_left _ (pow_pos hp.out.pos _)]
  rcases Int.natAbs_eq y with h | h
  · refine ⟨1, u, Or.inl rfl, by omega, fun hd => hpu (Int.natCast_dvd_natCast.mp hd), ?_, ?_⟩
    · nth_rewrite 1 [h]; rw [hu]; push_cast; ring
    · simp [hdiv]
  · refine ⟨-1, u, Or.inr rfl, by omega, fun hd => hpu (Int.natCast_dvd_natCast.mp hd), ?_, ?_⟩
    · nth_rewrite 1 [h]; rw [hu]; push_cast; ring
    · simp [hdiv]

/-- Branch `a + v ≤ 0` of `canonW`: `b = 0` is congruent to `x_w / y_w` mod `p^a`. -/
theorem congr_le (xw yw : ℤ) (hyw : yw ≠ 0) (a : ℤ) (hk : a + (vpI p yw : ℤ) ≤ 0) :
    PInt p ((0 - (xw : ℚ) / yw) / (p : ℚ) ^ a) := by
  obtain ⟨s, u, hs, hu0, hpu, hy, -⟩ := int_form (p := p) yw hyw
  set v := vpI p yw with hv
  obtain ⟨n, hn⟩ : ∃ n : ℕ, a = -(v : ℤ) - n := ⟨(-(a + v)).toNat, by omega⟩
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hu' : ((u.toNat : ℕ) : ℚ) = (u : ℚ) := by
    rw [show ((u.toNat : ℕ) : ℚ) = ((u.toNat : ℤ) : ℚ) by push_cast; ring, Int.toNat_of_nonneg hu0.le]
  have hpu' : ¬ p ∣ u.toNat := fun hd =>
    hpu (by rw [← Int.toNat_of_nonneg hu0.le]; exact Int.natCast_dvd_natCast.mpr hd)
  have hu0' : (u : ℚ) ≠ 0 := by exact_mod_cast hu0.ne'
  have key : (0 - (xw : ℚ) / yw) / (p : ℚ) ^ a =
      ((-s * xw * (p : ℤ) ^ n : ℤ) : ℚ) / ((u.toNat : ℕ) : ℚ) := by
    rw [hu', hn, zpow_sub₀ hp0, zpow_neg, zpow_natCast, zpow_natCast]
    nth_rewrite 1 [hy]
    rcases hs with rfl | rfl <;> push_cast <;> field_simp <;> ring
  rw [key]
  exact PInt.div_natCast _ hpu'

theorem natCast_modEq {a b m : ℕ} (h : a % m = b % m) : (a : ℤ) ≡ b [ZMOD m] := by
  unfold Int.ModEq; rw [← Int.natCast_mod, ← Int.natCast_mod, h]

/-- Branch `a + v > 0` of `canonW`: `b = B₀/p^v ≡ x_w/y_w (mod p^a)`. -/
theorem congr_gt (xw yw : ℤ) (hyw : yw ≠ 0) (a : ℤ) (K : ℕ) (hK : (K : ℤ) = a + vpI p yw)
    (hK1 : 1 ≤ K) :
    PInt p ((((canonB p xw yw (vpI p yw) K : ℕ) : ℚ) / (p : ℚ) ^ vpI p yw - (xw : ℚ) / yw) /
      (p : ℚ) ^ a) := by
  obtain ⟨s, u, hs, hu0, hpu, hy, hdiv⟩ := int_form (p := p) yw hyw
  set v := vpI p yw with hv
  set U := u.toNat with hUdef
  have hU : (U : ℤ) = u := Int.toNat_of_nonneg hu0.le
  have hpU : ¬ p ∣ U := fun hd => hpu (by rw [← hU]; exact Int.natCast_dvd_natCast.mpr hd)
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hMpos : 0 < p ^ K := pow_pos hp.out.pos _
  set B0 := canonB p xw yw v K with hB0
  -- the congruence `B₀ U ≡ s x_w (mod p^K)`
  have hinv := invMod_spec p K U hK1 hpU
  have h2 : ((U * invMod p K U : ℕ) : ℤ) ≡ 1 [ZMOD (p ^ K : ℕ)] := by
    have := natCast_modEq (m := p ^ K) hinv; simpa using this
  have h3 : (((xw % ((p ^ K : ℕ) : ℤ)).toNat : ℕ) : ℤ) ≡ xw [ZMOD (p ^ K : ℕ)] := by
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hMpos.ne'))]
    exact Int.mod_modEq _ _
  have hcong : (B0 : ℤ) * U ≡ s * xw [ZMOD (p ^ K : ℕ)] := by
    simp only [hB0, canonB, hdiv]
    set xwm := (xw % ((p ^ K : ℕ) : ℤ)).toNat
    set ui := invMod p K U
    have h2' : (ui : ℤ) * U ≡ 1 [ZMOD (p ^ K : ℕ)] := by
      have : ((U * ui : ℕ) : ℤ) = (ui : ℤ) * U := by push_cast; ring
      rw [← this]; exact h2
    split_ifs with hneg
    · -- `y_w < 0`, `s = -1`
      have hs' : s = -1 := by
        rcases hs with rfl | rfl
        · exfalso; rw [hy] at hneg; have := pow_pos (show (0 : ℤ) < p by exact_mod_cast hp.out.pos) v
          nlinarith
        · rfl
      subst hs'
      have hlt : xwm * ui % p ^ K < p ^ K := Nat.mod_lt _ hMpos
      have e1 : (((p ^ K - xwm * ui % p ^ K) % p ^ K : ℕ) : ℤ) ≡ -((xwm : ℤ) * ui)
          [ZMOD (p ^ K : ℕ)] := by
        rw [Int.natCast_mod, Nat.cast_sub hlt.le, Int.natCast_mod]
        have := (Int.mod_modEq ((p ^ K : ℕ) - ((xwm * ui : ℕ) : ℤ) % (p ^ K : ℕ) : ℤ)
          (p ^ K : ℕ))
        refine this.trans ?_
        have h4 : ((xwm * ui : ℕ) : ℤ) % (p ^ K : ℕ) ≡ (xwm * ui : ℕ) [ZMOD (p ^ K : ℕ)] :=
          Int.mod_modEq _ _
        have h5 : ((p ^ K : ℕ) : ℤ) ≡ 0 [ZMOD (p ^ K : ℕ)] := by
          unfold Int.ModEq; simp
        have := h5.sub h4
        simpa using this
      have := (e1.mul_right (U : ℤ))
      refine this.trans ?_
      have h6 : -((xwm : ℤ) * ui) * U = -((xwm : ℤ) * (ui * U)) := by ring
      rw [h6]
      have h7 : (xwm : ℤ) * (ui * U) ≡ xw [ZMOD (p ^ K : ℕ)] := by
        have h8 := h2'.mul_left (xwm : ℤ)
        rw [mul_one] at h8
        exact h8.trans h3
      have := h7.neg
      simpa using this
    · -- `y_w > 0`, `s = 1`
      have hs' : s = 1 := by
        rcases hs with rfl | rfl
        · rfl
        · exfalso; apply hneg; rw [hy]; have := pow_pos (show (0 : ℤ) < p by exact_mod_cast hp.out.pos) v
          nlinarith
      subst hs'
      have e1 : (((xwm * ui % p ^ K : ℕ)) : ℤ) ≡ (xwm : ℤ) * ui [ZMOD (p ^ K : ℕ)] := by
        rw [Int.natCast_mod]; push_cast; exact Int.mod_modEq _ _
      refine (e1.mul_right (U : ℤ)).trans ?_
      have h6 : (xwm : ℤ) * ui * U = (xwm : ℤ) * (ui * U) := by ring
      rw [h6, one_mul]
      have h8 := h2'.mul_left (xwm : ℤ)
      rw [mul_one] at h8
      exact h8.trans h3
  obtain ⟨t, ht⟩ := (Int.ModEq.dvd hcong.symm)
  have ht' : (B0 : ℚ) * U - s * xw = (p : ℚ) ^ K * t := by
    have := congrArg (Int.cast : ℤ → ℚ) ht; push_cast at this; linarith
  have hUq : (U : ℚ) = (u : ℚ) := by exact_mod_cast hU
  have hu0' : (u : ℚ) ≠ 0 := by exact_mod_cast hu0.ne'
  have ha : (p : ℚ) ^ a = (p : ℚ) ^ K / (p : ℚ) ^ v := by
    rw [show a = (K : ℤ) - v by omega, zpow_sub₀ hp0, zpow_natCast, zpow_natCast]
  have e1 : (((B0 : ℕ) : ℚ) / (p : ℚ) ^ v - (xw : ℚ) / yw) / (p : ℚ) ^ a =
      ((B0 : ℚ) * U - s * xw) / ((p : ℚ) ^ K * U) := by
    rw [ha, hUq]
    nth_rewrite 1 [hy]
    rcases hs with rfl | rfl <;> push_cast <;> field_simp <;> ring
  rw [e1, ht']
  have : (p : ℚ) ^ K * t / ((p : ℚ) ^ K * U) = (t : ℚ) / (U : ℕ) := by
    have hpK : (p : ℚ) ^ K ≠ 0 := pow_ne_zero _ hp0
    have hU0 : (U : ℚ) ≠ 0 := by rw [hUq]; exact hu0'
    field_simp
  rw [this]
  exact PInt.div_natCast t hpU

theorem latt_mk (a : ℤ) (B e : ℕ) :
    latt p ⟨a, B, e⟩ = !![(p : ℚ) ^ a, (B : ℚ) / (p : ℚ) ^ e; 0, 1] := rfl

/-- **`canonW` computes the lattice class.** -/
theorem canonW_sound (xw yw xo yo : ℤ) (hyw : yw ≠ 0) (hρ : PInt p ((yo : ℚ) / yw))
    (hD : xo * yw - yo * xw ≠ 0) :
    LEq p (latt p (canonW p xw yw xo yo)) (colsM xw yw xo yo) := by
  have hQ := punit_Q (p := p) yw (xo * yw - yo * xw) hyw hD
  unfold canonW
  dsimp only
  split_ifs with hk
  · rw [latt_mk]
    have : ((0 : ℕ) : ℚ) / (p : ℚ) ^ (0 : ℕ) = 0 := by simp
    rw [this]
    exact key_step xw yw xo yo _ 0 hyw hD hQ hρ (congr_le xw yw hyw _ hk)
  · rw [latt_mk]
    obtain ⟨h1, -, -⟩ := norm_spec p (vpI p yw + 1)
      (canonB p xw yw (vpI p yw) ((vpI p (xo * yw - yo * xw) : ℤ) - 2 * (vpI p yw : ℤ) +
        (vpI p yw : ℤ)).toNat) (vpI p yw) (by omega)
    rw [h1]
    exact key_step xw yw xo yo _ _ hyw hD hQ hρ
      (congr_gt xw yw hyw _ _ (by omega) (by omega))

theorem swap_entries : ∀ i j, PInt p ((!![0, 1; 1, 0] : M2) i j) := by
  intro i j; fin_cases i <;> fin_cases j <;> simp [PInt.one, PInt.zero]

theorem swap_det : PUnit p (!![0, 1; 1, 0] : M2).det := by
  rw [Matrix.det_fin_two_of]; simpa using (PUnit.one (p := p)).neg

/-- **`canon` computes the lattice class** of the span of two independent integer columns. -/
theorem canon_sound (x1 y1 x2 y2 : ℤ) (hdet : x1 * y2 - x2 * y1 ≠ 0) :
    LEq p (latt p (canon p x1 y1 x2 y2)) (colsM x1 y1 x2 y2) := by
  unfold canon
  split_ifs with hf
  · simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, bne_iff_ne, ne_eq,
      decide_eq_true_eq] at hf
    have hy1 : y1 ≠ 0 := by
      rintro rfl
      rcases hf with h | h
      · subst h; simp at hdet
      · exact h.1 rfl
    have hρ : PInt p ((y2 : ℚ) / y1) := by
      by_cases hy2 : y2 = 0
      · subst hy2; simpa using PInt.zero (p := p)
      · rcases hf with h | h
        · exact absurd h hy2
        · exact pint_ratio y1 y2 hy1 hy2 h.2
    exact canonW_sound x1 y1 x2 y2 hy1 hρ (by intro h; apply hdet; linarith)
  · simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, bne_iff_ne, ne_eq,
      decide_eq_true_eq, not_or, not_and, not_le] at hf
    obtain ⟨hy2, hf2⟩ := hf
    have hρ : PInt p ((y1 : ℚ) / y2) := by
      by_cases hy1 : y1 = 0
      · subst hy1; simpa using PInt.zero (p := p)
      · exact pint_ratio y2 y1 hy2 hy1 (hf2 hy1).le
    have h := canonW_sound x2 y2 x1 y1 hy2 hρ (by intro h; apply hdet; linarith)
    have hswap : colsM x2 y2 x1 y1 = colsM x1 y1 x2 y2 * !![0, 1; 1, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [colsM]
    rw [hswap] at h
    exact h.trans (LEq.mul_right swap_entries swap_det)

/-- The integer matrix `(A B; C D)` as a rational matrix. -/
def matQ (g : Mat) : M2 := !![(g.1 : ℚ), g.2.1; g.2.2.1, g.2.2.2]

/-- `cols` is a nonzero scalar multiple of the vertex lattice basis. -/
theorem cols_eq (x : V) : ∃ c : ℚ, c ≠ 0 ∧
    colsM (cols p x).1.1 (cols p x).1.2 (cols p x).2.1 (cols p x).2.2 = c • latt p x := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  set s : ℕ := x.e + (if x.a < 0 then (-x.a).toNat else 0) with hs
  have has : 0 ≤ x.a + s := by
    rw [hs]; split_ifs with h <;> push_cast <;> omega
  have hes : x.e ≤ s := by rw [hs]; omega
  refine ⟨(p : ℚ) ^ s, pow_ne_zero _ hp0, ?_⟩
  have e1 : (p : ℚ) ^ (x.a + s).toNat = (p : ℚ) ^ s * (p : ℚ) ^ x.a := by
    rw [← zpow_natCast, Int.toNat_of_nonneg has, zpow_add₀ hp0, zpow_natCast, mul_comm]
  have e2 : (x.B : ℚ) * (p : ℚ) ^ (s - x.e) = (p : ℚ) ^ s * ((x.B : ℚ) / (p : ℚ) ^ x.e) := by
    rw [show s = (s - x.e) + x.e by omega, pow_add]
    field_simp
    ring_nf
    rw [show s - x.e + x.e - x.e = s - x.e by omega]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [colsM, cols, latt, ← hs] <;> first | exact e1 | exact e2

/-- **`act` computes the action on lattice classes**: `latt (g · x) ≈ g · latt x`. -/
theorem act_sound (g : Mat) (x : V) (hg : (matQ g).det ≠ 0) :
    LEq p (latt p (act p g x)) (matQ g * latt p x) := by
  obtain ⟨c, hc, hcols⟩ := cols_eq (p := p) x
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hlatt : (latt p x).det ≠ 0 := by
    simp [latt, Matrix.det_fin_two_of, zpow_ne_zero _ hp0]
  rcases hx : cols p x with ⟨⟨c1, d1⟩, ⟨c2, d2⟩⟩
  rw [hx] at hcols
  obtain ⟨A, B, C, D⟩ := g
  have himg : colsM (A * c1 + B * d1) (C * c1 + D * d1) (A * c2 + B * d2) (C * c2 + D * d2) =
      matQ (A, B, C, D) * colsM c1 d1 c2 d2 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [colsM, matQ, Matrix.mul_apply] <;> ring
  have hdet : (A * c1 + B * d1) * (C * c2 + D * d2) - (A * c2 + B * d2) * (C * c1 + D * d1) ≠ 0 := by
    have h1 : ((colsM (A * c1 + B * d1) (C * c1 + D * d1) (A * c2 + B * d2)
        (C * c2 + D * d2)).det) ≠ 0 := by
      rw [himg, Matrix.det_mul, hcols, Matrix.det_smul]
      exact mul_ne_zero hg (mul_ne_zero (pow_ne_zero _ hc) hlatt)
    rw [colsM, Matrix.det_fin_two_of] at h1
    intro h; apply h1; exact_mod_cast h
  have hs := canon_sound (p := p) _ _ _ _ hdet
  simp only [act, hx]
  rw [himg, hcols, Matrix.mul_smul] at hs
  exact hs.trans (LEq.smul hc)

end Canon

/-! ## Part 4: the normal form is unique -/

section NF

variable {p : ℕ} [hp : Fact p.Prime]

/-- Normal form: `0 ≤ B/p^e < p^a`, reduced. -/
def NF (p : ℕ) (x : V) : Prop :=
  (x.B : ℚ) / (p : ℚ) ^ x.e < (p : ℚ) ^ x.a ∧ (x.e = 0 ∨ ¬ p ∣ x.B)

theorem canonB_lt (xw yw : ℤ) (v k : ℕ) : canonB p xw yw v k < p ^ k := by
  have hM : 0 < p ^ k := pow_pos hp.out.pos _
  unfold canonB
  dsimp only
  split_ifs <;> exact Nat.mod_lt _ hM

theorem canonW_NF (xw yw xo yo : ℤ) : NF p (canonW p xw yw xo yo) := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hp0' : (0 : ℚ) < p := by exact_mod_cast hp.out.pos
  unfold canonW
  dsimp only
  split_ifs with hk
  · exact ⟨by simp [zpow_pos hp0'], Or.inl rfl⟩
  · set v := vpI p yw
    set a : ℤ := (vpI p (xo * yw - yo * xw) : ℤ) - 2 * (v : ℤ)
    set K := (a + v).toNat
    obtain ⟨h1, h2, -⟩ := norm_spec p (v + 1) (canonB p xw yw v K) v (by omega)
    refine ⟨?_, h2⟩
    show ((norm p (v + 1) (canonB p xw yw v K) v).1 : ℚ) /
      (p : ℚ) ^ (norm p (v + 1) (canonB p xw yw v K) v).2 < (p : ℚ) ^ a
    rw [h1]
    have hlt : (canonB p xw yw v K : ℚ) < (p : ℚ) ^ K := by exact_mod_cast canonB_lt xw yw v K
    have ha : (p : ℚ) ^ a = (p : ℚ) ^ K / (p : ℚ) ^ v := by
      rw [show a = (K : ℤ) - v by omega, zpow_sub₀ hp0, zpow_natCast, zpow_natCast]
    rw [ha]
    exact div_lt_div_of_pos_right hlt (pow_pos hp0' _)

theorem canon_NF (x1 y1 x2 y2 : ℤ) : NF p (canon p x1 y1 x2 y2) := by
  unfold canon; split_ifs <;> exact canonW_NF _ _ _ _

theorem act_NF (g : Mat) (x : V) : NF p (act p g x) := by
  simp only [act]; exact canon_NF _ _ _ _

/-- A `p`-adic unit power of `p` has exponent zero. -/
theorem zpow_punit {n : ℤ} (h : PUnit p ((p : ℚ) ^ n)) : n = 0 := by
  by_contra hn
  rcases lt_or_gt_of_ne hn with hneg | hpos
  · obtain ⟨k, hk, rfl⟩ : ∃ k : ℕ, 0 < k ∧ n = -(k : ℤ) := ⟨n.natAbs, by omega, by omega⟩
    have : ((p : ℚ) ^ (-(k : ℤ))) = ((p ^ k : ℕ) : ℚ)⁻¹ := by
      rw [zpow_neg, zpow_natCast]; push_cast; rfl
    rw [this] at h
    apply h.2.1
    rw [Rat.inv_natCast_den]; simp only [pow_ne_zero _ hp.out.ne_zero, if_false]
    exact dvd_pow_self p hk.ne'
  · obtain ⟨k, hk, rfl⟩ : ∃ k : ℕ, 0 < k ∧ n = (k : ℤ) := ⟨n.toNat, by omega, by omega⟩
    have : ((p : ℚ) ^ (k : ℤ)) = ((p ^ k : ℕ) : ℚ) := by rw [zpow_natCast]; push_cast; rfl
    rw [this] at h
    apply h.2.2
    rw [Rat.inv_natCast_den]; simp only [pow_ne_zero _ hp.out.ne_zero, if_false]
    exact dvd_pow_self p hk.ne'

/-- A `p`-integral rational of the form `N / p^k` is an integer. -/
theorem int_of_pint_div {N : ℤ} {k : ℕ} (h : PInt p ((N : ℚ) / (p : ℚ) ^ k)) :
    ∃ z : ℤ, (N : ℚ) / (p : ℚ) ^ k = z := by
  set q := (N : ℚ) / (p : ℚ) ^ k with hq
  have hden : (q.den : ℤ) ∣ ((p ^ k : ℕ) : ℤ) := by
    have := Rat.den_dvd N ((p ^ k : ℕ) : ℤ)
    rw [Rat.divInt_eq_div] at this
    push_cast at this ⊢
    simpa [hq] using this
  have hden' : q.den ∣ p ^ k := by exact_mod_cast hden
  obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow hp.out).mp hden'
  have hi0 : i = 0 := by
    by_contra h0
    exact h (hi ▸ dvd_pow_self p h0)
  have h1 : q.den = 1 := by rw [hi, hi0, pow_zero]
  exact ⟨q.num, ((Rat.den_eq_one_iff q).mp h1).symm⟩

/-- Equal reduced fractions `B/p^e`. -/
theorem frac_inj {B B' e e' : ℕ} (h : (B : ℚ) / (p : ℚ) ^ e = (B' : ℚ) / (p : ℚ) ^ e')
    (hr : e = 0 ∨ ¬ p ∣ B) (hr' : e' = 0 ∨ ¬ p ∣ B') : B = B' ∧ e = e' := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hN : B * p ^ e' = B' * p ^ e := by
    have : (B : ℚ) * (p : ℚ) ^ e' = B' * (p : ℚ) ^ e := by
      field_simp at h; linarith
    exact_mod_cast this
  have key : ∀ {B B' e e' : ℕ}, B * p ^ e' = B' * p ^ e → e ≤ e' → (e' = 0 ∨ ¬ p ∣ B') →
      B = B' ∧ e = e' := by
    intro B B' e e' hN hle hr'
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    have h2 : B * p ^ d = B' := by
      have hpe : 0 < p ^ e := pow_pos hp.out.pos _
      have h3 : (B * p ^ d) * p ^ e = B' * p ^ e := by rw [← hN, pow_add]; ring
      exact Nat.eq_of_mul_eq_mul_right hpe h3
    rcases Nat.eq_zero_or_pos d with hd | hd
    · subst hd; simpa using h2
    · exfalso
      rcases hr' with h | h
      · omega
      · have hpd : p ^ d = p * p ^ (d - 1) := by rw [← pow_succ']; congr 1; omega
        exact h ⟨B * p ^ (d - 1), by rw [← h2, hpd]; ring⟩
  rcases le_total e e' with hle | hle
  · exact key hN hle hr'
  · obtain ⟨h1, h2⟩ := key hN.symm hle hr
    exact ⟨h1.symm, h2.symm⟩

/-- **The normal form is unique**: normal-form vertices with homothetic lattices are equal. So
distinct computed vertices are distinct lattice classes. -/
theorem latt_inj {x y : V} (hx : NF p x) (hy : NF p y) (h : LEq p (latt p x) (latt p y)) :
    x = y := by
  obtain ⟨c, hc, M, hM, hdM, he⟩ := h
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hp0' : (0 : ℚ) < p := by exact_mod_cast hp.out.pos
  have e10 := congrFun (congrFun he 1) 0
  have e11 := congrFun (congrFun he 1) 1
  have e00 := congrFun (congrFun he 0) 0
  have e01 := congrFun (congrFun he 0) 1
  simp [latt, Matrix.vecMul, dotProduct, Fin.sum_univ_two] at e10 e11 e00 e01
  have hM10 : M 1 0 = 0 := by
    rcases e10 with h | h
    · exact absurd h hc
    · exact h
  rw [hM10] at e00
  simp only [mul_zero, add_zero] at e00
  have hcM11 : c * M 1 1 = 1 := e11.symm
  have h11 : M 1 1 ≠ 0 := by intro h0; rw [h0] at hcM11; simp at hcM11
  have hdet : M.det = M 0 0 * M 1 1 := by rw [Matrix.det_fin_two, hM10]; ring
  have hcinv : c⁻¹ = M 1 1 := by
    field_simp; linarith [hcM11]
  have hcPInt : PInt p c := by
    have h00 : M 0 0 ≠ 0 := by
      intro h0; rw [hdet, h0] at hdM; exact hdM.1 (by simp)
    have : c = M 0 0 * M.det⁻¹ := by
      rw [hdet, mul_inv, ← mul_assoc, mul_inv_cancel₀ h00, one_mul]
      exact eq_inv_of_mul_eq_one_left hcM11
    rw [this]; exact (hM 0 0).mul hdM.2.2
  have hcU : PUnit p c := ⟨hc, hcPInt, hcinv ▸ hM 1 1⟩
  -- `p^(a_x − a_y) = c · M₀₀ = c² det M`
  have hpya : (p : ℚ) ^ y.a ≠ 0 := zpow_ne_zero _ hp0
  have hpow : (p : ℚ) ^ (x.a - y.a) = c * c * M.det := by
    rw [zpow_sub₀ hp0, e00, hdet]
    have l : c * ((p : ℚ) ^ y.a * M 0 0) / (p : ℚ) ^ y.a = c * M 0 0 := by field_simp
    rw [l]
    linear_combination (-(c * M 0 0)) * hcM11
  have ha : x.a = y.a := by
    have := zpow_punit (p := p) (n := x.a - y.a) (by rw [hpow]; exact (hcU.mul hcU).mul hdM)
    omega
  -- `b_x − b_y = c M₀₁ p^a`
  have hb : (x.B : ℚ) / (p : ℚ) ^ x.e - (y.B : ℚ) / (p : ℚ) ^ y.e =
      c * M 0 1 * (p : ℚ) ^ y.a := by
    rw [e01]
    linear_combination ((y.B : ℚ) / (p : ℚ) ^ y.e) * hcM11
  have ht : PInt p (c * M 0 1) := hcPInt.mul (hM 0 1)
  -- `t = c M₀₁` is an integer
  obtain ⟨z, hz⟩ : ∃ z : ℤ, c * M 0 1 = z := by
    set N : ℤ := (x.B : ℤ) * (p : ℤ) ^ y.e - (y.B : ℤ) * (p : ℤ) ^ x.e with hNdef
    have htN : c * M 0 1 = (N : ℚ) * (p : ℚ) ^ (-(y.a + x.e + y.e)) := by
      have h1 : c * M 0 1 = ((x.B : ℚ) / (p : ℚ) ^ x.e - (y.B : ℚ) / (p : ℚ) ^ y.e) /
          (p : ℚ) ^ y.a := by
        rw [hb]; field_simp
      rw [h1, zpow_neg, zpow_add₀ hp0, zpow_add₀ hp0, zpow_natCast, zpow_natCast, hNdef]
      push_cast; field_simp
    rcases le_or_gt 0 (y.a + x.e + y.e) with hm | hm
    · obtain ⟨k, hk⟩ : ∃ k : ℕ, y.a + x.e + y.e = k := ⟨(y.a + x.e + y.e).toNat, by omega⟩
      rw [htN, hk, zpow_neg, zpow_natCast, ← div_eq_mul_inv] at ht ⊢
      exact int_of_pint_div ht
    · obtain ⟨k, hk⟩ : ∃ k : ℕ, -(y.a + x.e + y.e) = k := ⟨(-(y.a + x.e + y.e)).toNat, by omega⟩
      exact ⟨N * (p : ℤ) ^ k, by rw [htN, hk, zpow_natCast]; push_cast; ring⟩
  -- `|z| < 1`
  have hbx := hx.1
  have hby := hy.1
  rw [ha] at hbx
  have hnx : 0 ≤ (x.B : ℚ) / (p : ℚ) ^ x.e := by positivity
  have hny : 0 ≤ (y.B : ℚ) / (p : ℚ) ^ y.e := by positivity
  have hpa : 0 < (p : ℚ) ^ y.a := zpow_pos hp0' _
  have hzb : (z : ℚ) * (p : ℚ) ^ y.a = (x.B : ℚ) / (p : ℚ) ^ x.e - (y.B : ℚ) / (p : ℚ) ^ y.e := by
    rw [hb, hz]
  have hz0 : z = 0 := by
    have h1 : (z : ℚ) * (p : ℚ) ^ y.a < 1 * (p : ℚ) ^ y.a := by rw [hzb]; linarith
    have h2 : (-1) * (p : ℚ) ^ y.a < (z : ℚ) * (p : ℚ) ^ y.a := by rw [hzb]; linarith
    have h3 : (z : ℚ) < 1 := lt_of_mul_lt_mul_right h1 hpa.le
    have h4 : (-1 : ℚ) < z := lt_of_mul_lt_mul_right h2 hpa.le
    have : z < 1 := by exact_mod_cast h3
    have : -1 < z := by exact_mod_cast h4
    omega
  have hbeq : (x.B : ℚ) / (p : ℚ) ^ x.e = (y.B : ℚ) / (p : ℚ) ^ y.e := by
    have := hzb; rw [hz0] at this; simp at this; linarith
  obtain ⟨hB, he'⟩ := frac_inj hbeq hx.2 hy.2
  rcases x with ⟨xa, xB, xe⟩
  rcases y with ⟨ya, yB, ye⟩
  dsimp only at ha hB he'
  subst ha hB he'
  rfl


end NF

/-! ## Part 5: the stabiliser of the base pair is `Γ₀(m)` -/

section Stab

variable {p : ℕ} [hp : Fact p.Prime]

/-- A rational whose square is `p`-integral is `p`-integral. -/
theorem PInt.of_sq {r : ℚ} (h : PInt p (r ^ 2)) : PInt p r := by
  intro hd
  apply h
  rw [Rat.den_pow]
  exact dvd_pow hd two_ne_zero

theorem PUnit.of_sq {r : ℚ} (h : PUnit p (r ^ 2)) : PUnit p r := by
  refine ⟨fun h0 => h.1 (by rw [h0]; ring), PInt.of_sq h.2.1, PInt.of_sq ?_⟩
  rw [inv_pow]; exact h.2.2

theorem latt_root : latt p ⟨0, 0, 0⟩ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [latt]

theorem latt_base (k : ℕ) : latt p ⟨-(k : ℤ), 0, 0⟩ = !![(p : ℚ) ^ (-(k : ℤ)), 0; 0, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [latt]

/-- **Local stabiliser of the base pair** `(L₁, L_{-k})` at `p`: up to a scalar `c`, `g` is in
`GL₂(ℤ_(p))` with lower-left entry divisible by `p^k`. -/
theorem stab_base (k : ℕ) (g : M2) (hg0 : LEq p (g * latt p ⟨0, 0, 0⟩) (latt p ⟨0, 0, 0⟩))
    (hgk : LEq p (g * latt p ⟨-(k : ℤ), 0, 0⟩) (latt p ⟨-(k : ℤ), 0, 0⟩)) :
    ∃ c : ℚ, c ≠ 0 ∧ (∀ i j, PInt p (g i j / c)) ∧ PUnit p (g.det / c ^ 2) ∧
      PInt p (g 1 0 / (c * (p : ℚ) ^ k)) := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  obtain ⟨c, hc, M, hM, hdM, he⟩ := hg0
  rw [latt_root, Matrix.mul_one, Matrix.one_mul] at he
  obtain ⟨c', hc', M', hM', hdM', he'⟩ := hgk
  rw [latt_base] at he'
  have hgM : ∀ i j, g i j / c = M i j := by
    intro i j; rw [he]; simp [Matrix.smul_apply]; field_simp
  have hdet : g.det / c ^ 2 = M.det := by
    rw [he, Matrix.det_smul]; simp; field_simp
  -- entries of the second relation
  have e10 := congrFun (congrFun he' 1) 0
  have e11 := congrFun (congrFun he' 1) 1
  simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] at e10 e11
  -- determinants: `det g = c'² det M'`
  have hdet' : g.det = c' ^ 2 * M'.det := by
    have := congrArg Matrix.det he'
    rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_mul] at this
    simp [Matrix.det_fin_two_of] at this
    have hpk' : ((p : ℚ) ^ k)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ hp0)
    exact mul_right_cancel₀ hpk' (by rw [this]; ring)
  have hratio : PUnit p (c' / c) := by
    apply PUnit.of_sq
    have : (c' / c) ^ 2 = M.det * M'.det⁻¹ := by
      rw [← hdet, hdet']; field_simp [hdM'.1]
    rw [this]; exact hdM.mul hdM'.inv
  refine ⟨c, hc, fun i j => (hgM i j) ▸ hM i j, hdet ▸ hdM, ?_⟩
  have : g 1 0 / (c * (p : ℚ) ^ k) = (c' / c) * M' 1 0 := by
    have hpk : (p : ℚ) ^ k ≠ 0 := pow_ne_zero _ hp0
    field_simp at e10 ⊢
    linear_combination e10
  rw [this]; exact hratio.2.1.mul (hM' 1 0)

/-- A rational that is `p`-integral at every prime is an integer. -/
theorem int_of_pint_all {q : ℚ} (h : ∀ p : ℕ, p.Prime → PInt p q) : ∃ z : ℤ, q = z := by
  have hden : q.den = 1 := by
    by_contra hne
    obtain ⟨p, hpp, hpd⟩ := Nat.exists_prime_and_dvd hne
    exact h p hpp hpd
  exact ⟨q.num, ((Rat.den_eq_one_iff q).mp hden).symm⟩

end Stab

/-- **Global stabiliser of the base point.** A rational matrix of determinant `1` that fixes the
root at every prime and the base pair `(L₁, L_m)` at every prime `p ∣ m` lies in `Γ₀(m)`. -/
theorem stab_global (m : ℕ) (hm : 0 < m) (g : M2) (hdet : g.det = 1)
    (hfix : ∀ p : ℕ, p.Prime →
      (LEq p (g * latt p ⟨0, 0, 0⟩) (latt p ⟨0, 0, 0⟩) ∧
        LEq p (g * latt p ⟨-((m.factorization p : ℕ) : ℤ), 0, 0⟩)
          (latt p ⟨-((m.factorization p : ℕ) : ℤ), 0, 0⟩))) :
    (∀ i j, ∃ z : ℤ, g i j = z) ∧ ∃ z : ℤ, g 1 0 = z ∧ (m : ℤ) ∣ z := by
  -- at each prime, `g` is `p`-integral (the scalar is a unit since `det g = 1`)
  have hloc : ∀ p : ℕ, p.Prime → (∀ i j, PInt p (g i j)) ∧
      PInt p (g 1 0 / (p : ℚ) ^ (m.factorization p)) := by
    intro p hpp
    haveI := Fact.mk hpp
    obtain ⟨h0, hk⟩ := hfix p hpp
    obtain ⟨c, hc, hint, hdu, hdiv⟩ := stab_base (p := p) _ g h0 hk
    have hcU : PUnit p c := by
      have h1 := hdu.inv
      rw [hdet, one_div, inv_inv] at h1
      exact PUnit.of_sq h1
    refine ⟨fun i j => ?_, ?_⟩
    · have := (hint i j).mul hcU.2.1
      rwa [div_mul_cancel₀ _ hc] at this
    · have := hdiv.mul hcU.2.1
      have hp0 : (p : ℚ) ^ (m.factorization p) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hpp.ne_zero)
      rwa [show g 1 0 / (c * (p : ℚ) ^ (m.factorization p)) * c =
        g 1 0 / (p : ℚ) ^ (m.factorization p) by field_simp] at this
  have hint : ∀ i j, ∃ z : ℤ, g i j = z := fun i j => int_of_pint_all (fun p hp => (hloc p hp).1 i j)
  refine ⟨hint, ?_⟩
  obtain ⟨z, hz⟩ := hint 1 0
  refine ⟨z, hz, ?_⟩
  -- `p^{v_p(m)} ∣ z` for every prime `p`
  have hpk : ∀ p : ℕ, p.Prime → ((p ^ (m.factorization p) : ℕ) : ℤ) ∣ z := by
    intro p hpp
    haveI := Fact.mk hpp
    have h := (hloc p hpp).2
    rw [hz] at h
    obtain ⟨w, hw⟩ := int_of_pint_div h
    refine ⟨w, ?_⟩
    have hp0 : (p : ℚ) ^ (m.factorization p) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hpp.ne_zero)
    have : (z : ℚ) = ((p ^ (m.factorization p) : ℕ) : ℚ) * w := by
      push_cast; field_simp at hw; linarith
    exact_mod_cast this
  -- assemble over the factorisation of `m`
  by_cases hz0 : z = 0
  · exact ⟨0, by simp [hz0]⟩
  · have hza : z.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hz0
    have : m ∣ z.natAbs := (Nat.factorization_prime_le_iff_dvd hm.ne' hza).mp fun p hpp =>
      (hpp.pow_dvd_iff_le_factorization hza).mp (by
        have := Int.natAbs_dvd_natAbs.mpr (hpk p hpp); simpa using this)
    exact Int.natCast_dvd.mpr this

/-! ## Part 6: the ray relation and its fibre over the base point -/

section Ray

variable {p : ℕ} [hp : Fact p.Prime]

/-- `X'` is the vertex at distance `k` from `X` on the ray toward the end `ξ`: some
`ℤ_(p)`-basis `(w, u)` of `X` has `w ∈ ℚ ξ`, and `X' ≈ (w, p^k u)`. -/
def PointsTo (p k : ℕ) (X X' : M2) (ξ : Fin 2 → ℚ) : Prop :=
  ∃ N : M2, (∀ i j, PInt p (N i j)) ∧ PUnit p N.det ∧
    (∃ t : ℚ, (X * N) 0 0 = t * ξ 0 ∧ (X * N) 1 0 = t * ξ 1) ∧
    LEq p X' (X * N * !![1, 0; 0, (p : ℚ) ^ k])

/-- The ray relation is equivariant. -/
theorem PointsTo.smul {k : ℕ} {X X' : M2} {ξ : Fin 2 → ℚ} (g : M2) (h : PointsTo p k X X' ξ) :
    PointsTo p k (g * X) (g * X') (g.mulVec ξ) := by
  obtain ⟨N, hN, hdN, ⟨t, h0, h1⟩, hL⟩ := h
  refine ⟨N, hN, hdN, ⟨t, ?_, ?_⟩, ?_⟩
  · simp only [Matrix.mul_assoc, Matrix.mul_apply, Fin.sum_univ_two, Matrix.mulVec, dotProduct] at *
    linear_combination g 0 0 * h0 + g 0 1 * h1
  · simp only [Matrix.mul_assoc, Matrix.mul_apply, Fin.sum_univ_two, Matrix.mulVec, dotProduct] at *
    linear_combination g 1 0 * h0 + g 1 1 * h1
  · have := hL.mul_left g
    simpa [Matrix.mul_assoc] using this

/-- A `p`-integral non-unit is divisible by `p`. -/
theorem PInt.div_p_of_not_unit {a : ℚ} (ha : PInt p a) (h0 : a ≠ 0) (hn : ¬ PInt p a⁻¹) :
    PInt p (a / p) := by
  have hnum : p ∣ a.num.natAbs := by
    unfold PInt at hn; rw [Rat.den_inv_of_ne_zero h0] at hn; exact not_not.mp hn
  obtain ⟨n', hn'⟩ : (p : ℤ) ∣ a.num := Int.natCast_dvd.mpr hnum
  have : a / p = (n' : ℚ) / (a.den : ℕ) := by
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
    nth_rewrite 1 [← Rat.num_div_den a]
    rw [hn']; push_cast; field_simp
  rw [this]; exact PInt.div_natCast n' ha

/-- `1/p` is not `p`-integral. -/
theorem not_pint_inv_p : ¬ PInt p ((p : ℚ)⁻¹) := by
  unfold PInt; rw [Rat.inv_natCast_den, if_neg hp.out.ne_zero]; exact fun h => h dvd_rfl

/-- **Fibre of the ray relation over the base point** `(L₁, L_{-k})`: it points to the cusp
`x/y` (`gcd(x, y) = 1`) iff `p^k ∣ y`. -/
theorem base_fibre (k : ℕ) (x y : ℤ) (hxy : IsCoprime x y) :
    PointsTo p k (latt p ⟨0, 0, 0⟩) (latt p ⟨-(k : ℤ), 0, 0⟩) ![(x : ℚ), y] ↔
      (p : ℤ) ^ k ∣ y := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hpk : (p : ℚ) ^ k ≠ 0 := pow_ne_zero _ hp0
  rw [latt_root, latt_base]
  constructor
  · rintro ⟨N, hN, hdN, ⟨t, h0, h1⟩, hL⟩
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk; simp
    simp only [Matrix.one_mul] at h0 h1 hL
    -- `N D = c' • (L_{-k} M')`
    obtain ⟨c', hc', M', hM', hdM', he⟩ := hL.symm
    have e00 := congrFun (congrFun he 0) 0
    have e10 := congrFun (congrFun he 1) 0
    simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] at e00 e10
    -- `c'' = c' p^{-k}` is a unit
    have hdet := congrArg Matrix.det he
    rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_mul] at hdet
    simp [Matrix.det_fin_two_of] at hdet
    have hc'' : PUnit p (c' * ((p : ℚ) ^ k)⁻¹) := by
      apply PUnit.of_sq
      have hN' : N.det = c' ^ 2 * (((p : ℚ) ^ k)⁻¹ * M'.det) / (p : ℚ) ^ k := by
        rw [← hdet]; field_simp
      have : (c' * ((p : ℚ) ^ k)⁻¹) ^ 2 = N.det * M'.det⁻¹ := by
        rw [hN']; field_simp [hdM'.1]
      rw [this]; exact hdN.mul hdM'.inv
    -- `N₁₀ / p^k` and `N₀₀` are `p`-integral, `N₀₀ = c'' M'₀₀`
    have hN10 : PInt p (N 1 0 / (p : ℚ) ^ k) := by
      have : N 1 0 / (p : ℚ) ^ k = (c' * ((p : ℚ) ^ k)⁻¹) * M' 1 0 := by
        rw [e10]; field_simp
      rw [this]; exact hc''.2.1.mul (hM' 1 0)
    -- `N₀₀` is a unit: otherwise `p ∣ det N`
    have hk1 : (p : ℚ) ^ k = (p : ℚ) ^ (k - 1) * p := by
      rw [← pow_succ]; congr 1; omega
    have hN00 : PUnit p (N 0 0) := by
      by_contra hnu
      have hne : N 0 0 ≠ 0 := by
        intro h0'
        have hd : PInt p (N.det / p) := by
          rw [Matrix.det_fin_two, h0']
          have : (0 * N 1 1 - N 0 1 * N 1 0) / p =
              -(N 0 1 * ((N 1 0 / (p : ℚ) ^ k) * (p : ℚ) ^ (k - 1))) := by
            rw [hk1]; field_simp; ring
          rw [this]
          exact ((hN 0 1).mul (hN10.mul ((PInt.natCast p).pow _))).neg
        exact not_pint_inv_p (by
          have := hd.mul hdN.2.2
          rwa [div_mul_eq_mul_div, mul_inv_cancel₀ hdN.1, one_div] at this)
      have hdiv : PInt p (N 0 0 / p) :=
        PInt.div_p_of_not_unit (hN 0 0) hne (fun hi => hnu ⟨hne, hN 0 0, hi⟩)
      have hd : PInt p (N.det / p) := by
        rw [Matrix.det_fin_two]
        have : (N 0 0 * N 1 1 - N 0 1 * N 1 0) / p =
            (N 0 0 / p) * N 1 1 - N 0 1 * ((N 1 0 / (p : ℚ) ^ k) * (p : ℚ) ^ (k - 1)) := by
          rw [hk1]; field_simp
        rw [this]
        exact (hdiv.mul (hN 1 1)).sub ((hN 0 1).mul (hN10.mul ((PInt.natCast p).pow _)))
      exact not_pint_inv_p (by
        have := hd.mul hdN.2.2
        rwa [div_mul_eq_mul_div, mul_inv_cancel₀ hdN.1, one_div] at this)
    -- `y / p^k = x · (N₁₀ / p^k) / N₀₀` is `p`-integral, hence an integer
    simp at h0 h1
    have ht : t ≠ 0 := by
      intro ht0; rw [ht0, zero_mul] at h0; exact hN00.1 h0
    have hx0 : (x : ℚ) ≠ 0 := by
      intro hx; rw [hx, mul_zero] at h0; exact hN00.1 h0
    have hyk : (y : ℚ) / (p : ℚ) ^ k = x * (N 1 0 / (p : ℚ) ^ k) * (N 0 0)⁻¹ := by
      rw [h0, h1]; field_simp
    have hpi : PInt p ((y : ℚ) / (p : ℚ) ^ k) := by
      rw [hyk]; exact ((PInt.intCast x).mul hN10).mul hN00.2.2
    obtain ⟨z, hz⟩ := int_of_pint_div hpi
    refine ⟨z, ?_⟩
    have : (y : ℚ) = (p : ℚ) ^ k * z := by field_simp at hz; linarith
    exact_mod_cast this
  · rintro ⟨z, rfl⟩
    obtain ⟨a, b, hab⟩ := hxy
    refine ⟨!![(x : ℚ), -b; (p : ℚ) ^ k * z, a], ?_, ?_, ⟨1, ?_, ?_⟩, ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> simp
      · exact PInt.intCast x
      · exact (PInt.intCast b).neg
      · exact ((PInt.natCast p).pow k).mul (PInt.intCast z)
      · exact PInt.intCast a
    · rw [Matrix.det_fin_two_of]
      have : (x : ℚ) * a - -b * ((p : ℚ) ^ k * z) = 1 := by
        have := congrArg (Int.cast : ℤ → ℚ) hab; push_cast at this; linarith
      rw [this]; exact PUnit.one
    · simp
    · simp
    · -- `N D = p^k • (L_{-k} W)`, `W = (x, -p^k b; z, a) ∈ SL₂(ℤ)`
      apply LEq.symm
      refine ⟨(p : ℚ) ^ k, hpk, !![(x : ℚ), -((p : ℚ) ^ k * b); z, a], ?_, ?_, ?_⟩
      · intro i j
        fin_cases i <;> fin_cases j <;> simp
        · exact PInt.intCast x
        · exact (((PInt.natCast p).pow k).mul (PInt.intCast b)).neg
        · exact PInt.intCast z
        · exact PInt.intCast a
      · rw [Matrix.det_fin_two_of]
        have : (x : ℚ) * a - -((p : ℚ) ^ k * b) * z = 1 := by
          have := congrArg (Int.cast : ℤ → ℚ) hab; push_cast at this; linarith
        rw [this]; exact PUnit.one
      · ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, zpow_neg, zpow_natCast] <;> field_simp <;> ring

end Ray

end MonsterCN.TreeSpec
