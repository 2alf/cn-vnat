import Mathlib.Data.List.Basic
import Mathlib.Data.Finset.Card

/-!
# Certified completeness of block lists (via invariant equivalence relations)

A finite permutation action is given by lookup lists `gs` (one per generator). Every block `B ∋ b₀`
of the generated group is the class of `b₀` for a `gs`-invariant equivalence relation (namely
`a ~ b` iff `a, b` lie in a common translate of `B`). We therefore certify completeness for **all**
`gs`-invariant equivalence relations `R`:

* an **edge** `(z, w, a, b)` asserts that the word `w` maps the base pair `(b₀, z)` to `(a, b)`;
  if `R b₀ z` then `R a b` (`edge_sound`);
* the connected component of `b₀` in the edge graph lies in the `R`-class of `b₀` (`reach_sound`);
* a **certificate** (`Cert`) lists the admissible region `A`, the admissible classes `L` and, for
  every needed starting configuration, edges reaching a forbidden point or the next listed class.

`complete`: if `check` holds, then for every `gs`-invariant equivalence relation `R` whose class of
`b₀` contains no forbidden point, that class (restricted to `{0,…,n−1}`) is a member of `L`.
-/

namespace MonsterCN.BlockCert

def ap (P : List Nat) (i : Nat) : Nat := P.getD i 0

def applyWord (gs : List (List Nat)) (w : List Nat) (x : Nat) : Nat :=
  w.foldl (fun x g => ap (gs.getD g []) x) x

/-- An edge `(z, w, a, b)`: the word `w` maps `(b₀, z)` to `(a, b)`. -/
abbrev Edge := Nat × List Nat × Nat × Nat

def edgeOK (gs : List (List Nat)) (b0 : Nat) (Z : List Nat) (e : Edge) : Bool :=
  Z.contains e.1 && applyWord gs e.2.1 b0 == e.2.2.1 && applyWord gs e.2.1 e.1 == e.2.2.2

/-- Add an endpoint of `e` whose other endpoint is already present. -/
def sweepStep (S : List Nat) (e : Edge) : List Nat :=
  if S.contains e.2.2.1 && !S.contains e.2.2.2 then e.2.2.2 :: S
  else if S.contains e.2.2.2 && !S.contains e.2.2.1 then e.2.2.1 :: S
  else S

/-- One sweep over all edges. -/
def sweep (E : List Edge) (S : List Nat) : List Nat := E.foldl sweepStep S

def comp (E : List Edge) : Nat → List Nat → List Nat
  | 0, S => S
  | f + 1, S => comp E f (sweep E S)

/-- An invariant equivalence relation. -/
structure InvEq (gs : List (List Nat)) (R : Nat → Nat → Prop) : Prop where
  refl : ∀ a, R a a
  symm : ∀ a b, R a b → R b a
  trans : ∀ a b c, R a b → R b c → R a c
  inv : ∀ P ∈ gs, ∀ a b, R a b → R (ap P a) (ap P b)

theorem word_sound {gs R} (hR : InvEq gs R) :
    ∀ (w : List Nat) (a b : Nat), (∀ g ∈ w, g < gs.length) → R a b →
      R (applyWord gs w a) (applyWord gs w b)
  | [], a, b, _, h => h
  | g :: w, a, b, hw, h => by
    simp only [applyWord, List.foldl_cons]
    have hg : g < gs.length := hw g List.mem_cons_self
    have hP : gs.getD g [] ∈ gs := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hg, List.getElem_mem]
    exact word_sound hR w _ _ (fun g' hg' => hw g' (List.mem_cons_of_mem _ hg'))
      (hR.inv _ hP a b h)

def wordOK (gs : List (List Nat)) (w : List Nat) : Bool := w.all fun g => decide (g < gs.length)

theorem edge_sound {gs R b0 Z} (hR : InvEq gs R) (hZ : ∀ z ∈ Z, R b0 z) {e : Edge}
    (he : edgeOK gs b0 Z e = true) (hw : wordOK gs e.2.1 = true) : R e.2.2.1 e.2.2.2 := by
  simp only [edgeOK, Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq] at he
  obtain ⟨⟨hz, h1⟩, h2⟩ := he
  simp only [wordOK, List.all_eq_true, decide_eq_true_eq] at hw
  rw [← h1, ← h2]
  exact word_sound hR _ _ _ hw (hZ _ hz)

theorem sweepStep_sound {R : Nat → Nat → Prop} {b0 : Nat} (hR : ∀ a b c, R a b → R b c → R a c)
    (hs : ∀ a b, R a b → R b a) {e : Edge} (he : R e.2.2.1 e.2.2.2) (S : List Nat)
    (hS : ∀ x ∈ S, R b0 x) : ∀ x ∈ sweepStep S e, R b0 x := by
  unfold sweepStep
  split_ifs with h1 h2
  · simp only [Bool.and_eq_true, List.contains_iff_mem] at h1
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hR _ _ _ (hS _ h1.1) he
    · exact hS x hx
  · simp only [Bool.and_eq_true, List.contains_iff_mem] at h2
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hR _ _ _ (hS _ h2.1) (hs _ _ he)
    · exact hS x hx
  · exact hS

theorem sweep_sound {R : Nat → Nat → Prop} {b0 : Nat} (hR : ∀ a b c, R a b → R b c → R a c)
    (hs : ∀ a b, R a b → R b a) :
    ∀ (E : List Edge), (∀ e ∈ E, R e.2.2.1 e.2.2.2) →
      ∀ S, (∀ x ∈ S, R b0 x) → ∀ x ∈ sweep E S, R b0 x
  | [], _, S, hS => by simpa [sweep] using hS
  | e :: E, hE, S, hS => by
    simp only [sweep, List.foldl_cons]
    exact sweep_sound hR hs E (fun e' he' => hE e' (List.mem_cons_of_mem _ he')) _
      (sweepStep_sound hR hs (hE e List.mem_cons_self) S hS)

theorem comp_sound {R : Nat → Nat → Prop} {b0 : Nat} (hR : ∀ a b c, R a b → R b c → R a c)
    (hs : ∀ a b, R a b → R b a) {E : List Edge} (hE : ∀ e ∈ E, R e.2.2.1 e.2.2.2) :
    ∀ f S, (∀ x ∈ S, R b0 x) → ∀ x ∈ comp E f S, R b0 x
  | 0, _, hS => hS
  | f + 1, S, hS => comp_sound hR hs hE f _ (sweep_sound hR hs E hE S hS)

/-- The points reached from `b₀` by one sweep over the (checked) edges; certificates list edges in
breadth-first order, so one sweep reaches the whole component. -/
def reach (gs : List (List Nat)) (b0 : Nat) (Z : List Nat) (E : List Edge) : Option (List Nat) :=
  if E.all (fun e => edgeOK gs b0 Z e && wordOK gs e.2.1) then some (comp E 1 [b0])
  else none

theorem reach_sound {gs R b0 Z E K} (hR : InvEq gs R) (hZ : ∀ z ∈ Z, R b0 z)
    (h : reach gs b0 Z E = some K) : ∀ x ∈ K, R b0 x := by
  unfold reach at h
  split_ifs at h with hE
  simp only [Option.some.injEq] at h
  subst h
  simp only [List.all_eq_true, Bool.and_eq_true] at hE
  refine comp_sound hR.trans hR.symm (fun e he => edge_sound hR hZ (hE e he).1 (hE e he).2) _ _ ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  subst hx
  exact hR.refl _

/-! ## Certificates -/

structure Cert where
  n : Nat
  gs : List (List Nat)
  b0 : Nat
  F : List Nat
  A : List Nat
  L : List (List Nat)
  /-- for `x ∉ A`: edges from the base pair `(b₀, x)` reaching `F` -/
  outA : List (Nat × List Edge)
  /-- for `J = L[j]`, `y ∈ A \ J`: edges from the base pairs `(b₀, z)`, `z ∈ y :: J`, reaching `F`
  (`none`) or containing `L[j']` -/
  joins : List (Nat × Nat × Option Nat × List Edge)

def hitsF (F K : List Nat) : Bool := K.any fun x => F.contains x

def subsetB (X Y : List Nat) : Bool := X.all fun x => Y.contains x

def checkHead (C : Cert) : Bool := !(C.F.contains C.b0) && C.L.contains [C.b0]

/-- every point outside `A` is excluded by a derivation -/
def outOK (C : Cert) (x : Nat) : Bool :=
  x == C.b0 || C.A.contains x ||
    (C.outA.any fun c => c.1 == x &&
      match reach C.gs C.b0 [x] c.2 with
      | some K => hitsF C.F K
      | none => false)

/-- the listed set `L[j]` and every `y ∈ A \ L[j]` have a join derivation -/
def joinOK (C : Cert) (j : Nat) : Bool :=
  let J := C.L.getD j []
  C.A.all fun y => J.contains y ||
    (C.joins.any fun c => c.1 == j && c.2.1 == y &&
      match reach C.gs C.b0 (y :: J) c.2.2.2 with
      | some K => match c.2.2.1 with
        | none => hitsF C.F K
        | some j' =>
          let J' := C.L.getD j' []
          decide (j' < C.L.length) && subsetB (y :: J) J' && subsetB J' K
      | none => false)

def check (C : Cert) : Bool :=
  checkHead C && (List.range C.n).all (outOK C) && (List.range C.L.length).all (joinOK C)

/-! ## Checking `List.range n` in pieces -/

/-- `PiecesOK f [a₀, a₁, …, a_k]`: `a₀ ≤ a₁ ≤ …` and `f` holds on every `[aᵢ, aᵢ₊₁)`. -/
def PiecesOK (f : Nat → Bool) : List Nat → Prop
  | a :: b :: rest => a ≤ b ∧ (List.range' a (b - a)).all f = true ∧ PiecesOK f (b :: rest)
  | _ => True

def lastOf : List Nat → Nat → Nat
  | [], a => a
  | b :: rest, _ => lastOf rest b

theorem pieces_all (f : Nat → Bool) :
    ∀ (cuts : List Nat) (a : Nat), PiecesOK f (a :: cuts) →
      ∀ x, a ≤ x → x < lastOf cuts a → f x = true
  | [], a, _, x, h1, h2 => by simp [lastOf] at h2; omega
  | b :: rest, a, hp, x, h1, h2 => by
    obtain ⟨hab, hpa, hpr⟩ := hp
    by_cases hx : x < b
    · simp only [List.all_eq_true, List.mem_range'_1] at hpa
      exact hpa x ⟨h1, by omega⟩
    · exact pieces_all f rest b hpr x (by omega) (by simpa [lastOf] using h2)

theorem all_range_of_pieces (f : Nat → Bool) (n : Nat) (cuts : List Nat)
    (hl : lastOf cuts 0 = n) (hp : PiecesOK f (0 :: cuts)) : (List.range n).all f = true := by
  simp only [List.all_eq_true, List.mem_range]
  intro x hx
  exact pieces_all f cuts 0 hp x (Nat.zero_le _) (by omega)

theorem range'_glue {f : Nat → Bool} {a b c : Nat} (hab : a ≤ b) (hbc : b ≤ c)
    (h1 : (List.range' a (b - a)).all f = true) (h2 : (List.range' b (c - b)).all f = true) :
    (List.range' a (c - a)).all f = true := by
  simp only [List.all_eq_true, List.mem_range'_1] at h1 h2 ⊢
  intro x hx
  by_cases hxb : x < b
  · exact h1 x ⟨hx.1, by omega⟩
  · exact h2 x ⟨by omega, by omega⟩

theorem range_of_range' {f : Nat → Bool} {n : Nat} (h : (List.range' 0 (n - 0)).all f = true) :
    (List.range n).all f = true := by
  simpa [List.range_eq_range'] using h

/-! ## Completeness -/

def outside (n : Nat) (J : List Nat) : Nat := ((Finset.range n).filter fun x => x ∉ J).card

theorem outside_lt {n : Nat} {J J' : List Nat} {y : Nat} (hsub : ∀ x ∈ J, x ∈ J') (hy : y ∈ J')
    (hyJ : y ∉ J) (hyn : y < n) : outside n J' < outside n J := by
  unfold outside
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨y, ?_, ?_⟩
    · simp [hyn, hyJ]
    · simp [hy]
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢
    exact ⟨hx.1, fun h => hx.2 (hsub x h)⟩

theorem hitsF_false {F K : List Nat} {B : Nat → Prop} (hK : ∀ y ∈ K, B y) (hF : ∀ f ∈ F, ¬ B f)
    (h : hitsF F K = true) : False := by
  simp only [hitsF, List.any_eq_true, List.contains_iff_mem] at h
  obtain ⟨x, hx, hxF⟩ := h
  exact hF x hxF (hK x hx)

theorem subsetB_iff {X Y : List Nat} : subsetB X Y = true ↔ ∀ x ∈ X, x ∈ Y := by
  simp [subsetB, List.all_eq_true]

/-- **Completeness.** If the certificate checks, the class of `b₀` under every invariant
equivalence relation avoiding `F` agrees on `{0,…,n−1}` with a member of `L`. -/
theorem complete (C : Cert) (hc : check C = true) (R : Nat → Nat → Prop) (hR : InvEq C.gs R)
    (hF : ∀ f ∈ C.F, ¬ R C.b0 f) :
    ∃ J ∈ C.L, ∀ x, x < C.n → (R C.b0 x ↔ x ∈ J) := by
  simp only [check, checkHead, outOK, joinOK, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem, List.any_eq_true,
    Bool.not_eq_true'] at hc
  obtain ⟨⟨⟨_, hL0⟩, hout⟩, hjoin⟩ := hc
  have hA : ∀ y, y < C.n → R C.b0 y → y = C.b0 ∨ y ∈ C.A := by
    intro y hy hBy
    rcases hout y hy with (h | h) | ⟨c, -, hc1, hc2⟩
    · exact Or.inl h
    · exact Or.inr h
    · exfalso
      subst hc1
      split at hc2
      · rename_i K hK
        refine hitsF_false (reach_sound hR ?_ hK) hF hc2
        intro z hz
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
        subst hz
        exact hBy
      · exact absurd hc2 (by simp)
  have key : ∀ m j, j < C.L.length → outside C.n (C.L.getD j []) = m →
      C.b0 ∈ C.L.getD j [] → (∀ x ∈ C.L.getD j [], R C.b0 x) →
      ∃ J ∈ C.L, ∀ x, x < C.n → (R C.b0 x ↔ x ∈ J) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro j hj hm hb0 hJB
      by_cases hall : ∀ x, x < C.n → R C.b0 x → x ∈ C.L.getD j []
      · refine ⟨C.L.getD j [], ?_, fun x hx => ⟨hall x hx, hJB x⟩⟩
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, List.getElem_mem]
      · push Not at hall
        obtain ⟨y, hy, hBy, hyJ⟩ := hall
        have hyA : y ∈ C.A := by
          rcases hA y hy hBy with h | h
          · exact absurd (h ▸ hb0) hyJ
          · exact h
        rcases hjoin j hj y hyA with h | ⟨c, -, -, hc3⟩
        · exact absurd h hyJ
        · split at hc3
          · rename_i K hK
            have hKB := reach_sound hR (Z := y :: C.L.getD j []) (by
              intro z hz
              rcases List.mem_cons.mp hz with rfl | hz
              · exact hBy
              · exact hJB z hz) hK
            split at hc3
            · exact (hitsF_false hKB hF hc3).elim
            · rename_i j' _
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hc3
              obtain ⟨⟨hj', hsub1⟩, hsub2⟩ := hc3
              rw [subsetB_iff] at hsub1 hsub2
              have hlt := outside_lt (n := C.n) (fun x hx => hsub1 x (List.mem_cons_of_mem _ hx))
                (hsub1 y List.mem_cons_self) hyJ hy
              exact ih _ (hm ▸ hlt) j' hj' rfl
                (hsub1 _ (List.mem_cons_of_mem _ hb0)) (fun x hx => hKB x (hsub2 x hx))
          · exact absurd hc3 (by simp)
  obtain ⟨j, hj, hJ⟩ := List.mem_iff_getElem.mp hL0
  refine key _ j hj rfl ?_ ?_
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, hJ]
  · intro x hx
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some, hJ,
      List.mem_cons, List.mem_nil_iff, or_false] at hx
    subst hx
    exact hR.refl _

end MonsterCN.BlockCert
