import MonsterCN.EdgeGen

/-!
# Determinants in the stabiliser of a centre

An element `g` of `GL₂(ℚ)` with `det g > 0` that fixes a vertex at every prime outside a finite set
`E` (the edge primes of the centre; at primes outside `S` the fixed vertex is the root) has
`det g = r² · ∏_{q ∈ E'} q` for some `E' ⊆ E` (`det_decomp`, `stab_det`). Multiplying by the
global Atkin–Lehner-type generators `W_q` (`det W_q = q`) for `q ∈ E'` and dividing by `r`
leaves an element of determinant `1` (`sl_part`), whose action is covered by the local words
(`LocalGen.local_word`, `EdgeGen.edge_word`).
-/

set_option linter.unusedSectionVars false

namespace MonsterCN.StabDet

open MonsterCN.TreeSpec

/-- A `p`-adic unit has `p`-adic valuation `0`. -/
theorem padicValRat_unit {p : ℕ} [hp : Fact p.Prime] {x : ℚ} (hx : PUnit p x) :
    padicValRat p x = 0 := by
  have hx0 := hx.1
  have hden : ¬ p ∣ x.den := hx.2.1
  have hnum : ¬ p ∣ x.num.natAbs := by
    have := hx.2.2; unfold PInt at this; rwa [Rat.den_inv_of_ne_zero hx0] at this
  rw [padicValRat_def, padicValInt.eq_zero_of_not_dvd (fun h => hnum (Int.natCast_dvd.mp h)),
    multiplicity_eq_zero_of_not_dvd hden]
  simp

/-- **Fixing a vertex forces even determinant valuation.** -/
theorem det_even_of_fix {p : ℕ} [hp : Fact p.Prime] {g σ : M2} (hσ : σ.det ≠ 0)
    (h : LEq p (g * σ) σ) : Even (padicValRat p g.det) := by
  obtain ⟨c, hc, M, hM, hdM, he⟩ := h
  have hdet : g.det * σ.det = c ^ 2 * M.det * σ.det := by
    rw [← Matrix.det_mul, he, Matrix.det_smul, Matrix.det_mul]; simp; ring
  have hgd : g.det = c ^ 2 * M.det := mul_right_cancel₀ hσ hdet
  rw [hgd, padicValRat.mul (pow_ne_zero _ hc) hdM.1, padicValRat.pow, padicValRat_unit hdM]
  exact ⟨padicValRat p c, by push_cast; ring⟩

/-- The valuation of a product of distinct primes. -/
theorem val_prod_primes (ℓ : ℕ) (hℓ : ℓ.Prime) : ∀ L : List ℕ, (∀ q ∈ L, q.Prime) → L.Nodup →
    padicValRat ℓ ((L.map fun q : ℕ => (q : ℚ)).prod) = if ℓ ∈ L then 1 else 0
  | [], _, _ => by simp
  | q :: L, hp, hnd => by
    haveI := Fact.mk hℓ
    have hq := hp q (by simp)
    have hL := fun r hr => hp r (List.mem_cons_of_mem q hr)
    have hnd' := (List.nodup_cons.mp hnd)
    have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne_zero
    have hP0 : (L.map fun q : ℕ => (q : ℚ)).prod ≠ 0 := by
      apply ne_of_gt; apply List.prod_pos; intro x hx
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
      exact_mod_cast (hL r hr).pos
    simp only [List.map_cons, List.prod_cons]
    rw [padicValRat.mul hq0 hP0, val_prod_primes ℓ hℓ L hL hnd'.2]
    by_cases hlq : ℓ = q
    · subst hlq
      rw [padicValRat.self hℓ.one_lt, if_neg hnd'.1, if_pos (List.mem_cons_self)]; simp
    · have hv : padicValRat ℓ (q : ℚ) = 0 := by
        rw [← padicValRat_of_nat]
        have : ¬ ℓ ∣ q := fun h => hlq ((Nat.prime_dvd_prime_iff_eq hℓ hq).mp h)
        simp [multiplicity_eq_zero_of_not_dvd this]
      rw [hv, zero_add]
      by_cases hm : ℓ ∈ L
      · rw [if_pos hm, if_pos (List.mem_cons_of_mem q hm)]
      · rw [if_neg hm, if_neg (by simp [hlq, hm])]

/-- **Determinant decomposition.** A positive rational with even valuation at every prime outside
`E` is `r² · ∏_{q ∈ E'} q` with `E' ⊆ E`. -/
theorem det_decomp (d : ℚ) (hd : 0 < d) (E : List ℕ) (hEp : ∀ q ∈ E, q.Prime) (hEn : E.Nodup)
    (heven : ∀ q : ℕ, q.Prime → q ∉ E → Even (padicValRat q d)) :
    ∃ E' : List ℕ, E' ⊆ E ∧ E'.Nodup ∧ ∃ r : ℚ, r ≠ 0 ∧
      d = r ^ 2 * (E'.map fun q : ℕ => (q : ℚ)).prod := by
  set E' := E.filter fun q => decide (Odd (padicValRat q d)) with hE'
  have hE'sub : E' ⊆ E := List.filter_subset_self _
  have hE'nd : E'.Nodup := hEn.filter _
  have hE'p : ∀ q ∈ E', q.Prime := fun q hq => hEp q (hE'sub hq)
  set P : ℚ := (E'.map fun q : ℕ => (q : ℚ)).prod with hP
  have hPpos : 0 < P := by
    rw [hP]; apply List.prod_pos; intro x hx
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
    exact_mod_cast (hE'p q hq).pos
  have hd0 : d ≠ 0 := hd.ne'
  -- `d / P` has even valuation everywhere
  have hsq : IsSquare (d / P) := by
    rw [Rat.isSquare_iff_even_factorization]
    refine ⟨(div_pos hd hPpos).le, fun ℓ hℓ => ?_⟩
    haveI := Fact.mk hℓ
    rw [padicValRat.div hd0 hPpos.ne', hP, val_prod_primes ℓ hℓ E' hE'p hE'nd]
    by_cases hmE : ℓ ∈ E
    · by_cases hodd : Odd (padicValRat ℓ d)
      · have : ℓ ∈ E' := by rw [hE']; simp [hmE, hodd]
        rw [if_pos this]
        obtain ⟨k, hk⟩ := hodd; exact ⟨k, by omega⟩
      · have : ℓ ∉ E' := by rw [hE']; simp [hodd]
        rw [if_neg this, sub_zero]
        exact Int.not_odd_iff_even.mp hodd
    · have : ℓ ∉ E' := fun h => hmE (hE'sub h)
      rw [if_neg this, sub_zero]
      exact heven ℓ hℓ hmE
  obtain ⟨r, hr⟩ := hsq
  have hr0 : r ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hr; exact (div_pos hd hPpos).ne' hr
  refine ⟨E', hE'sub, hE'nd, r, hr0, ?_⟩
  have : d = (d / P) * P := by field_simp
  rw [this, hr]; ring

/-- **Stabiliser determinants.** If `det g > 0` and `g` fixes a vertex at every prime outside the
list `E` of edge primes, then `det g = r² ∏_{q ∈ E'} q` with `E' ⊆ E`. -/
theorem stab_det (g : M2) (hdet : 0 < g.det) (E : List ℕ) (hEp : ∀ q ∈ E, q.Prime)
    (hEn : E.Nodup) (hfix : ∀ q : ℕ, q.Prime → q ∉ E → ∃ σ : M2, σ.det ≠ 0 ∧ LEq q (g * σ) σ) :
    ∃ E' : List ℕ, E' ⊆ E ∧ E'.Nodup ∧ ∃ r : ℚ, r ≠ 0 ∧
      g.det = r ^ 2 * (E'.map fun q : ℕ => (q : ℚ)).prod := by
  apply det_decomp g.det hdet E hEp hEn
  intro q hq hqE
  haveI := Fact.mk hq
  obtain ⟨σ, hσ, h⟩ := hfix q hq hqE
  exact det_even_of_fix hσ h

/-- **The determinant-one part.** With `det g = r² ∏ q` and `X` (the product of the inverses of
the generators `W_q`, `q ∈ E'`) of determinant `(∏ q)⁻¹`, `r⁻¹ g X` has determinant `1`. -/
theorem sl_part (g X : M2) (r P : ℚ) (hr : r ≠ 0) (hg : g.det = r ^ 2 * P)
    (hX : X.det * P = 1) : (r⁻¹ • (g * X)).det = 1 := by
  rw [Matrix.det_smul, Matrix.det_mul, hg]
  simp only [Fintype.card_fin]
  have : r⁻¹ ^ 2 * (r ^ 2 * P * X.det) = X.det * P := by field_simp
  rw [this, hX]

end MonsterCN.StabDet
