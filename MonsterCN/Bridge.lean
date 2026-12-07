import MonsterCN.Cusp
import MonsterCN.Anomaly

/-!
# From the moonshine module to the Conway–Norton table (paper II)

`Moonshine` packages, class by class, the analytic input coming from `V♮`, as hypotheses:

* `haupt` — **(B)+(S)**: `T_g` is a Hauptmodul, an eigenfunction of `Γ₀(n|h)+W` for its label
  `L(g) = n|h+W`; hence its poles are exactly the `Γ₀(n|h)+W`-orbit of `∞` (paper II, §4.1).
* `twist` — **(T)**: at the cusp `a/k`, `T_g` is a non-zero multiple of a trace on the
  `g^k`-twisted module `V(g^k)`; it has a pole there iff `V(g^k)` has a state of weight `< 1`
  (Dong–Li–Mason; van Ekeren–Möller–Scheithauer; paper II, §4.3).
* `anom_*` — **(A)**: `h(g)` is the order of the anomaly class of `⟨g⟩` in `H³(ℤ/n, U(1)) ≅ ℤ/n`,
  and the classes of `⟨g^p⟩` are obtained by restriction (`p ∣ n`, `Anomaly.omega_restrict`)
  or by the change of generator `g ↦ g^p` (`p ∤ n`).

`Moonshine.hRule` and `Moonshine.cuspRule` derive the two rules of MAR-18 from these
hypotheses, using the cusp lemma (`Cusp.pole_iff_orbit`) and the anomaly arithmetic;
`cn_from_moonshine` then gives the Conway–Norton table. No power rule is assumed.
-/

namespace MonsterCN.Bridge

open MonsterCN MonsterCN.GZ MonsterCN.Derived MonsterCN.Cusp MonsterCN.Anomaly

/-- Analytic input from `V♮`, as hypotheses. -/
structure Moonshine where
  /-- the Conway–Norton-shaped label of each class -/
  L : Nat → CNLabel
  /-- `T_g` (`g ∈ c`) has a pole at the cusp `a/k` -/
  poleAt : Nat → ℤ → ℤ → Prop
  /-- the twisted module `V(x)` (`x ∈ c`) has a state of `L₀`-weight `< 1` -/
  low : Nat → Prop
  /-- a representative of the anomaly class of `⟨g⟩` in `ℤ/o(g)` -/
  anom : Nat → ℕ
  haupt : ∀ c, c < 194 → ∀ a k : ℤ, IsCoprime a k →
    (poleAt c a k ↔ InOrbit ((L c).n / (L c).h) (L c).W ((L c).h * a) k)
  twist : ∀ c, c < 194 → ∀ k ∈ divisorsN (ordOf c), ∀ a : ℤ, IsCoprime a k →
    (poleAt c a k ↔ low (powK c k))
  anom_order : ∀ c, c < 194 → (L c).h = addOrderOf ((anom c : ZMod (ordOf c)))
  anom_restrict : ∀ c, c < 194 → ∀ p ∈ monsterPrimes, p ∣ ordOf c →
    ((anom (pw p c) : ℕ) : ZMod (ordOf c / p)) = ((anom c : ℕ) : ZMod (ordOf c / p))
  anom_generator : ∀ c, c < 194 → ∀ p ∈ monsterPrimes, ¬ p ∣ ordOf c →
    ((anom (pw p c) : ℕ) : ZMod (ordOf c)) = ((p ^ 2 * anom c : ℕ) : ZMod (ordOf c))

/-! ## Finite facts about the ATLAS data -/

theorem ord_bounds : ∀ c, c < 194 → 0 < ordOf c ∧ ordOf c < 120 := by decide +kernel

theorem ord_pw : ∀ c, c < 194 → ∀ p ∈ monsterPrimes,
    ordOf (pw p c) = ordOf c / Nat.gcd (ordOf c) p := by decide +kernel

theorem dvd_or_coprime : ∀ c, c < 194 → ∀ p ∈ monsterPrimes,
    p ∣ ordOf c ∨ Nat.Coprime p (ordOf c) := by decide +kernel

theorem powK_one (c : Nat) : powK c 1 = c := by
  have : factorList 1 = [] := by decide
  simp [powK, this, pwList]

theorem one_mem_divisorsN {n : Nat} (hn : 0 < n) : 1 ∈ divisorsN n := by
  simp only [divisorsN, List.mem_filter, List.mem_range]
  refine ⟨by omega, ?_⟩
  simp [Nat.mod_one]

/-- What `IsGZ` says about the shape of a label. -/
theorem shape_of_isGZ {l : CNLabel} (hl : IsGZ l) :
    0 < l.h ∧ l.h ∣ l.n ∧ ∀ e ∈ l.W, 0 < e ∧ e ∣ l.n / l.h ∧ Nat.Coprime e (l.n / l.h / e) := by
  obtain ⟨hh, hdiv, hsub, -, -⟩ := hl
  refine ⟨?_, Nat.dvd_of_mod_eq_zero hdiv, fun e he => ?_⟩
  · simp only [hs, List.mem_cons, List.mem_nil_iff, or_false] at hh
    omega
  · have hmem : e ∈ hallList (l.n / l.h) :=
      (List.isSublist_iff_sublist.mp hsub).subset he
    simp only [hallList, divisorsN, List.mem_filter, List.mem_range, Bool.and_eq_true,
      bne_iff_ne, ne_eq, beq_iff_eq] at hmem
    obtain ⟨⟨-, he0, hmod⟩, hg⟩ := hmem
    exact ⟨Nat.pos_of_ne_zero he0, Nat.dvd_of_mod_eq_zero hmod, hg⟩

/-! ## The two rules, derived -/

namespace Moonshine

variable (M : Moonshine)

/-- **The h-rule from the anomaly.** -/
theorem hRule : HRule M.L := by
  intro c hc p hp
  obtain ⟨hn0, hn1⟩ := ord_bounds c hc
  rw [M.anom_order _ (pw_lt c hc p hp), M.anom_order c hc, ord_pw c hc p hp]
  rcases dvd_or_coprime c hc p hp with hd | hcop
  · rw [Nat.gcd_eq_right hd, M.anom_restrict c hc p hp hd]
    exact restrict_order hn0 hn1 hp hd _
  · rw [Nat.gcd_comm, hcop, Nat.div_one, M.anom_generator c hc p hp
      (fun hd => by
        have := Nat.Coprime.eq_one_of_dvd hcop hd
        simp only [monsterPrimes, List.mem_cons, List.mem_nil_iff, or_false] at hp
        omega)]
    exact coprime_order hn0 hcop _

/-- **The cusp rule from the Hauptmodul property and twisted sectors.** -/
theorem cuspRule (hA : Adm M.L) : CuspRule M.L := by
  intro c hc k hk
  have hx : powK c k < 194 := by
    have hs := powTbl_spec
    rw [List.all_eq_true] at hs
    have hcm : c ∈ classes := by simpa [classes, numClasses] using hc
    have := hs c hcm
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at this
    obtain ⟨hmap, hall⟩ := this
    rw [← hmap, List.mem_map] at hk
    obtain ⟨kc, hkc, rfl⟩ := hk
    obtain ⟨h1, h2⟩ := hall kc hkc
    rw [← h1]; exact h2
  set x := powK c k with hxdef
  obtain ⟨hgz, hn⟩ := hA c hc
  obtain ⟨hgzx, hnx⟩ := hA x hx
  obtain ⟨hh, hhn, hW⟩ := shape_of_isGZ hgz
  obtain ⟨hhx, hhnx, hWx⟩ := shape_of_isGZ hgzx
  have hn0 : 0 < (M.L c).n := by rw [hn]; exact (ord_bounds c hc).1
  have hnx0 : 0 < (M.L x).n := by rw [hnx]; exact (ord_bounds x hx).1
  -- `T_g` at the cusp `1/k`
  have e1 : pole (M.L c) k = true ↔ M.low x := by
    have hcop : IsCoprime (1 : ℤ) (k : ℤ) := isCoprime_one_left
    rw [← M.twist c hc k hk 1 hcop, M.haupt c hc 1 k hcop]
    exact (pole_iff_orbit hn0 hh hhn hW hcop).symm
  -- `T_x` at the cusp `0/1`
  have e2 : fricke (M.L x) = true ↔ M.low x := by
    have hcop : IsCoprime (0 : ℤ) (1 : ℤ) := isCoprime_one_right
    have h1 := M.twist x hx 1 (one_mem_divisorsN (ord_bounds x hx).1) 0 hcop
    rw [powK_one, Nat.cast_one] at h1
    rw [← h1, M.haupt x hx 0 1 hcop]
    exact (pole_iff_orbit hnx0 hhx hhnx hWx hcop).symm
  exact Bool.eq_iff_iff.mpr (e1.trans e2.symm)

end Moonshine

/-- **The Conway–Norton table from the moonshine module.** Given the analytic input `M` with
genus-zero Conway–Norton-shaped labels of the right orders, `a₁, a₂`-vanishing and
`a₁`-coherence, the labels are the Conway–Norton table. -/
theorem cn_from_moonshine (M : Moonshine) (hA : Adm M.L) (hV : Van [1, 2] M.L)
    (hC : Coh [1] M.L) : ∀ c, c < 194 → M.L c = cn c :=
  cn_unique_derived hA M.hRule (M.cuspRule hA) hV hC

/-! ## Non-vacuity: the hypotheses have a model

`cnModel` satisfies every field of `Moonshine` with the Conway–Norton labels, poles placed on the
orbits of `∞`, `low x := fricke (cn x)`, and anomaly representatives `anomTbl` (found by
`data/derived/anomaly_model.py`). This shows the hypotheses are consistent; it says nothing about
whether `V♮` satisfies them — that is the content of the cited theorems. -/

/-- Anomaly representatives for the model (order `h(cn c)` in `ℤ/o(c)`). -/
def anomTbl : List Nat := [
  0, 0, 0, 0, 0, 1, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 4, 2, 4,
  0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 4, 0, 6, 6, 0, 0, 10, 0, 0, 0, 0,
  0, 0, 0, 0, 10, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 10, 10, 0, 0, 0, 7,
  0, 0, 0, 0, 0, 12, 0, 0, 12, 4, 18, 18, 12, 0, 10, 0, 0, 0, 0, 0, 14, 0, 0, 14,
  0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 13,
  0, 0, 10, 20, 20, 20, 0, 0, 0, 28, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 24, 0, 0, 26,
  26, 0, 0, 0, 42, 42, 19, 0, 0, 30, 0, 0, 0, 30, 10, 0, 0, 0, 0, 34, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 42, 42, 28, 0, 0, 44, 44, 0, 0, 31, 31, 0, 0, 0, 0, 26, 26, 0, 0,
  0, 0]

def anomOf (c : Nat) : Nat := anomTbl.getD c 0

theorem anom_order_cn : ∀ c, c < 194 → (cn c).h = ordOf c / Nat.gcd (ordOf c) (anomOf c) := by
  decide +kernel

theorem anom_restrict_cn : ∀ c, c < 194 → ∀ p ∈ monsterPrimes, p ∣ ordOf c →
    anomOf (pw p c) % (ordOf c / p) = anomOf c % (ordOf c / p) := by
  decide +kernel

theorem anom_generator_cn : ∀ c, c < 194 → ∀ p ∈ monsterPrimes, ¬ p ∣ ordOf c →
    anomOf (pw p c) % ordOf c = (p ^ 2 * anomOf c) % ordOf c := by
  decide +kernel

/-- A model of the hypotheses. -/
def cnModel : Moonshine where
  L := cn
  poleAt c a k := InOrbit ((cn c).n / (cn c).h) (cn c).W ((cn c).h * a) k
  low x := fricke (cn x) = true
  anom := anomOf
  haupt _ _ _ _ _ := Iff.rfl
  twist c hc k hk a hak := by
    obtain ⟨hh, hhn, hW⟩ := shape_of_isGZ (adm_cn c hc).1
    have hn0 : 0 < (cn c).n := by rw [(adm_cn c hc).2]; exact (ord_bounds c hc).1
    rw [pole_iff_orbit hn0 hh hhn hW hak, Int.natAbs_natCast, cuspRule_cn c hc k hk]
  anom_order c hc := by
    rw [ZMod.addOrderOf_coe _ (ord_bounds c hc).1.ne', anom_order_cn c hc]
  anom_restrict c hc p hp hd := by
    rw [ZMod.natCast_eq_natCast_iff']
    exact anom_restrict_cn c hc p hp hd
  anom_generator c hc p hp hd := by
    rw [ZMod.natCast_eq_natCast_iff']
    exact anom_generator_cn c hc p hp hd

/-- The model's labels are the Conway–Norton table (sanity check of `cn_from_moonshine`). -/
theorem cnModel_L : cnModel.L = cn := rfl

end MonsterCN.Bridge
