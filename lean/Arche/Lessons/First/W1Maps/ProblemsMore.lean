import Mathlib.Data.Set.Card
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic
import Arche.Lessons.First.W1Maps.Gluing
import Arche.Lessons.First.W1Maps.ThereAndBack

/-!
Solutions of three problems on maps: which subsets are preimages, maps that are constant on every
piece, and choice functions for sets with two elements.
-/

set_option autoImplicit false

namespace Arche.Lessons.First.W1Maps.ProblemsMore

open Function

universe u v w

/-! ### Which subsets are preimages? -/

section Preimages

variable {X : Type u} {Y : Type v}

/-- Step 1. A subset `A` is a preimage if and only if `f⁻¹(f(A)) = A`. -/
theorem preimage_iff (f : X → Y) (A : Set X) : (∃ B : Set Y, A = f ⁻¹' B) ↔ f ⁻¹' (f '' A) = A := by
  constructor
  · rintro ⟨B, rfl⟩
    refine Set.Subset.antisymm ?_ (ThereAndBack.sub_back f _)
    rintro x ⟨a, ha, e⟩
    have hB : f a ∈ B := ha
    have hx : f x ∈ B := e ▸ hB
    exact hx
  · intro h
    exact ⟨f '' A, h.symm⟩

/-- Step 2: `f(f⁻¹(C)) = C` for a set `C` of values. -/
theorem image_back (f : X → Y) {C : Set Y} (hC : C ⊆ Set.range f) : f '' (f ⁻¹' C) = C := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact hx
  · intro y hy
    obtain ⟨x, rfl⟩ := hC hy
    exact ⟨x, hy, rfl⟩

/-- Step 2: `C ↦ f⁻¹(C)` is a bijection from the subsets of `f(X)` to the preimages. -/
theorem values_to_preimages (f : X → Y) :
    Set.BijOn (fun C => f ⁻¹' C) (𝒫 (Set.range f)) {A | ∃ B : Set Y, A = f ⁻¹' B} := by
  refine ⟨fun C _ => ⟨C, rfl⟩, ?_, ?_⟩
  · intro C hC C' hC' (e : f ⁻¹' C = f ⁻¹' C')
    rw [← image_back f hC, e, image_back f hC']
  · intro A hA
    exact ⟨f '' A, Set.image_subset_range f A, (preimage_iff f A).mp hA⟩

/-- Step 2. If `f` has `k` values, exactly `2 ^ k` subsets are preimages. -/
theorem count_preimages [Finite X] (f : X → Y) {k : ℕ} (hk : (Set.range f).ncard = k) :
    {A : Set X | ∃ B : Set Y, A = f ⁻¹' B}.ncard = 2 ^ k := by
  have b := values_to_preimages f
  rw [← b.image_eq, b.injOn.ncard_image,
    Set.ncard_powerset _ (Set.finite_range f), hk]

/-- Step 3. Every subset is a preimage if and only if `f` is injective. -/
theorem all_preimages_iff (f : X → Y) :
    (∀ A : Set X, ∃ B : Set Y, A = f ⁻¹' B) ↔ Injective f :=
  (forall_congr' (preimage_iff f)).trans (ThereAndBack.back_eq_iff f)

/-- **x.set.maps.preimage-sets.solution.** Parts (a), (b) and (c). -/
theorem preimage_sets_solution (f : X → Y) :
    -- (a)
    (∀ A : Set X, (∃ B : Set Y, A = f ⁻¹' B) ↔ f ⁻¹' (f '' A) = A) ∧
    -- (b)
    (Finite X → ∀ k : ℕ, (Set.range f).ncard = k →
      {A : Set X | ∃ B : Set Y, A = f ⁻¹' B}.ncard = 2 ^ k) ∧
    -- (c)
    ((∀ A : Set X, ∃ B : Set Y, A = f ⁻¹' B) ↔ Injective f) :=
  ⟨preimage_iff f, fun _ _ hk => count_preimages f hk, all_preimages_iff f⟩

end Preimages

/-! ### Constant on every piece -/

section Pieces

variable {I : Type u} {X : Type v} {Y : Type w}

/-- `f` is constant on each piece: on `P i` it has one value `c i`. -/
def ConstOnPieces (P : I → Set X) (f : X → Y) : Prop := ∀ i, ∃ c, ∀ x ∈ P i, f x = c

/-- Two pieces are neighbours when they have a common point. -/
def Neighbours (P : I → Set X) (i j : I) : Prop := (P i ∩ P j).Nonempty

/-- A chain `i = i₀, i₁, …, iₘ = j` in which each piece is a neighbour of the next. The values
of `s` after `m` play no part. -/
def Chain (P : I → Set X) (i j : I) : Prop :=
  ∃ (m : ℕ) (s : ℕ → I), s 0 = i ∧ s m = j ∧ ∀ t < m, Neighbours P (s t) (s (t + 1))

/-- Step 1. Neighbours have the same value. -/
theorem neighbours_same {P : I → Set X} {f : X → Y} {c : I → Y}
    (hc : ∀ i, ∀ x ∈ P i, f x = c i) {i j : I} (h : Neighbours P i j) : c i = c j := by
  obtain ⟨x, hi, hj⟩ := h
  exact (hc i x hi).symm.trans (hc j x hj)

/-- Step 2: the value is handed on along a chain. -/
theorem chain_same {P : I → Set X} {c : I → Y}
    (step : ∀ i j, Neighbours P i j → c i = c j) {i j : I} (h : Chain P i j) : c i = c j := by
  obtain ⟨m, s, rfl, rfl, hs⟩ := h
  induction m with
  | zero => rfl
  | succ m ih =>
    exact (ih fun t ht => hs t (by omega)).trans (step _ _ (hs m (by omega)))

/-- A point lies in some piece. -/
theorem in_piece {P : I → Set X} (hP : ⋃ i, P i = Set.univ) (x : X) : ∃ i, x ∈ P i :=
  Set.mem_iUnion.1 (hP ▸ Set.mem_univ x)

/-- Step 2. If any two pieces are joined by a chain, then `f` is constant. -/
theorem constant_of_chains {P : I → Set X} (hP : ⋃ i, P i = Set.univ) {f : X → Y}
    (hf : ConstOnPieces P f) (joined : ∀ i j, Chain P i j) (x y : X) : f x = f y := by
  choose c hc using hf
  obtain ⟨i, hi⟩ := in_piece hP x
  obtain ⟨j, hj⟩ := in_piece hP y
  calc f x = c i := hc i x hi
    _ = c j := chain_same (fun _ _ => neighbours_same hc) (joined i j)
    _ = f y := (hc j y hj).symm

/-- Step 1 for two pieces: the claim in (a). -/
theorem two_pieces {P : Fin 2 → Set X} (hP : ⋃ i, P i = Set.univ) {f : X → Y}
    (hf : ConstOnPieces P f) (h : (P 0 ∩ P 1).Nonempty) (x y : X) : f x = f y := by
  choose c hc using hf
  have e : c 0 = c 1 := neighbours_same hc h
  have value : ∀ x, f x = c 0 := by
    intro x
    obtain ⟨i, hi⟩ := in_piece hP x
    match i, hi with
    | 0, hi => exact hc 0 x hi
    | 1, hi => exact (hc 1 x hi).trans e.symm
  exact (value x).trans (value y).symm

/-- Step 3: a chain that reaches one of two neighbours can be continued to the other. -/
theorem Chain.continue {P : I → Set X} {k i j : I} (h : Chain P k i) (n : Neighbours P i j) :
    Chain P k j := by
  obtain ⟨m, s, h0, hm, hs⟩ := h
  refine ⟨m + 1, fun t => if t ≤ m then s t else j, by simpa using h0, by simp, ?_⟩
  intro t ht
  by_cases e : t = m
  · subst e
    simpa [hm] using n
  · have h1 : t ≤ m := by omega
    have h2 : t + 1 ≤ m := by omega
    simpa only [h1, h2, ite_true] using hs t (by omega)

open Classical in
/-- Step 3: `c i = 1` if a chain leads from `P k` to `P i`, and `c i = 0` if not. -/
noncomputable def reached (P : I → Set X) (k i : I) : Fin 2 := if Chain P k i then 1 else 0

theorem reached_neighbours {P : I → Set X} (k : I) {i j : I} (n : Neighbours P i j) :
    reached P k i = reached P k j := by
  have n' : Neighbours P j i := by
    obtain ⟨x, hi, hj⟩ := n
    exact ⟨x, hj, hi⟩
  by_cases h : Chain P k i
  · exact (ite_eq_left h).trans (ite_eq_left (h.continue n)).symm
  · exact (ite_eq_right h).trans (ite_eq_right fun h' => h (h'.continue n')).symm

/-- Step 3. If no chain leads from `P k` to `P l`, the constant maps with the values `c i` are
glued to a map that is constant on each piece and not constant. -/
theorem exists_not_constant {P : I → Set X} (hP : ⋃ i, P i = Set.univ)
    (ne : ∀ i, (P i).Nonempty) {k l : I} (h : ¬ Chain P k l) :
    ∃ f : X → Fin 2, ConstOnPieces P f ∧ ¬ ∀ x y, f x = f y := by
  -- the constant maps agree on all overlaps
  have agree : ∀ (i j : I) (x : X) (_ : x ∈ P i) (_ : x ∈ P j), reached P k i = reached P k j :=
    fun i j x hi hj => reached_neighbours k ⟨x, hi, hj⟩
  obtain ⟨f, hf⟩ := (Gluing.gluing P hP fun i _ => reached P k i).1.mpr agree
  have value : ∀ i, ∀ x ∈ P i, f x = reached P k i := fun i x hx => congrFun (hf i) ⟨x, hx⟩
  refine ⟨f, fun i => ⟨_, value i⟩, fun const => ?_⟩
  obtain ⟨x, hx⟩ := ne k
  obtain ⟨y, hy⟩ := ne l
  have start : Chain P k k := ⟨0, fun _ => k, rfl, rfl, fun t ht => absurd ht (Nat.not_lt_zero t)⟩
  have h1 : f x = 1 := (value k x hx).trans (ite_eq_left start)
  have h0 : f y = 0 := (value l y hy).trans (ite_eq_right h)
  have : (1 : Fin 2) = 0 := h1.symm.trans ((const x y).trans h0)
  exact absurd this (by decide)

/-- The set `{1, 2}`. -/
abbrev OneTwo : Type := {n : ℕ // n = 1 ∨ n = 2}

/-- The pieces `{1}` and `{2}`. -/
def single : Fin 2 → Set OneTwo := ![{x | x.1 = 1}, {x | x.1 = 2}]

/-- The example in (a): the identity map of `{1, 2}` with the pieces `{1}` and `{2}`. -/
theorem identity_example :
    ⋃ i, single i = Set.univ ∧ (∀ i, (single i).Nonempty) ∧ single 0 ∩ single 1 = ∅ ∧
      ConstOnPieces single (id : OneTwo → OneTwo) ∧ ¬ ∀ x y : OneTwo, id x = id y := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Set.eq_univ_iff_forall]
    rintro ⟨n, h | h⟩
    · exact Set.mem_iUnion.2 ⟨0, h⟩
    · exact Set.mem_iUnion.2 ⟨1, h⟩
  · intro i
    match i with
    | 0 => exact ⟨⟨1, Or.inl rfl⟩, rfl⟩
    | 1 => exact ⟨⟨2, Or.inr rfl⟩, rfl⟩
  · apply Set.eq_empty_of_forall_notMem
    rintro x ⟨(h1 : x.1 = 1), (h2 : x.1 = 2)⟩
    omega
  · intro i
    match i with
    | 0 => exact ⟨⟨1, Or.inl rfl⟩, fun x (h : x.1 = 1) => Subtype.ext h⟩
    | 1 => exact ⟨⟨2, Or.inr rfl⟩, fun x (h : x.1 = 2) => Subtype.ext h⟩
  · intro h
    have e : (1 : ℕ) = 2 := congrArg Subtype.val (h ⟨1, Or.inl rfl⟩ ⟨2, Or.inr rfl⟩)
    omega

/-- **x.set.maps.constant-on-pieces.solution.** Parts (a), (b) and (c); `f` is constant when any
two of its values are equal. -/
theorem constant_on_pieces_solution :
    -- (a) two pieces with a common point
    (∀ (X : Type v) (Y : Type w) (P : Fin 2 → Set X) (f : X → Y), ⋃ i, P i = Set.univ →
      (∀ i, (P i).Nonempty) → (∀ i, ∃ c, ∀ x ∈ P i, f x = c) →
      P 0 ∩ P 1 ≠ ∅ → ∀ x y, f x = f y) ∧
    -- (a) the example
    (∃ (X Y : Type) (P : Fin 2 → Set X) (f : X → Y), ⋃ i, P i = Set.univ ∧
      (∀ i, (P i).Nonempty) ∧ (∀ i, ∃ c, ∀ x ∈ P i, f x = c) ∧
      P 0 ∩ P 1 = ∅ ∧ ¬ ∀ x y, f x = f y) ∧
    ∀ (I : Type u) (X : Type v) (P : I → Set X), ⋃ i, P i = Set.univ →
      (∀ i, (P i).Nonempty) →
      -- (b)
      (∀ (Y : Type w) (f : X → Y), (∀ i, ∃ c, ∀ x ∈ P i, f x = c) →
        (∀ i j, ∃ (m : ℕ) (s : ℕ → I), s 0 = i ∧ s m = j ∧
          ∀ t < m, (P (s t) ∩ P (s (t + 1))).Nonempty) → ∀ x y, f x = f y) ∧
      -- (c)
      ((∃ k l, ¬ ∃ (m : ℕ) (s : ℕ → I), s 0 = k ∧ s m = l ∧
          ∀ t < m, (P (s t) ∩ P (s (t + 1))).Nonempty) →
        ∃ f : X → Fin 2, (∀ i, ∃ c, ∀ x ∈ P i, f x = c) ∧ ¬ ∀ x y, f x = f y) := by
  refine ⟨fun X Y P f hP _ hf h => two_pieces hP hf (Set.ne_empty_iff_nonempty.mp h), ?_,
    fun I X P hP ne => ⟨fun Y f hf joined => constant_of_chains hP hf joined, ?_⟩⟩
  · obtain ⟨cover, ne, disj, const, not⟩ := identity_example
    exact ⟨OneTwo, OneTwo, single, id, cover, ne, const, disj, not⟩
  · rintro ⟨k, l, h⟩
    exact exists_not_constant hP ne h

end Pieces

/-! ### Labels for infinitely many pairs of socks

Lean needs its choice axiom to turn a total single-valued relation into a function. So the rules
are first given as graphs, as in ZF, where a map is a total single-valued relation. Those proofs do
not use `Classical.choice`. The law of the excluded middle, which ZF has and which Lean derives from
its choice axiom, is the explicit argument `em` where it is used. -/

section Socks

variable {I : Type u}

/-- A set with exactly two elements. -/
def TwoElements (T : Type v) : Prop := ∃ a b : T, a ≠ b ∧ ∀ x, x = a ∨ x = b

/-- The graph of a choice function: exactly one element of each `X i`. -/
def ChoiceGraph (X : I → Type v) (x : ∀ i, X i → Prop) : Prop := ∀ i, ∃! a, x i a

/-- The graph of a bijection to `{0, 1}`. -/
def BijectionGraph {T : Type v} (b : T → Fin 2 → Prop) : Prop :=
  (∀ a, ∃! t, b a t) ∧ ∀ t, ∃! a, b a t

/-- Step 1, the rule: the chosen element goes to `0` and the other one to `1`. -/
def label {X : I → Type v} (x : ∀ i, X i → Prop) (i : I) (a : X i) (t : Fin 2) : Prop :=
  (x i a ∧ t = 0) ∨ (¬ x i a ∧ t = 1)

/-- In a set with two elements, `a` is the chosen one or there is exactly one other. -/
theorem chosen_and_other {T : Type v} (two : TwoElements T) {x : T → Prop} (hx : ∃! a, x a) :
    ∃ a b : T, x a ∧ ¬ x b ∧ ∀ c, c = a ∨ c = b := by
  obtain ⟨a, b, ne, only⟩ := two
  obtain ⟨c, hc, uniq⟩ := hx
  rcases only c with rfl | rfl
  · exact ⟨c, b, hc, fun hb => ne (uniq b hb).symm, only⟩
  · exact ⟨c, a, hc, fun ha => ne (uniq a ha), fun d => (only d).symm⟩

/-- Step 1. A choice function gives bijections. -/
theorem labels_of_choice {X : I → Type v} (two : ∀ i, TwoElements (X i)) {x : ∀ i, X i → Prop}
    (hx : ChoiceGraph X x) (i : I) : BijectionGraph (label x i) := by
  obtain ⟨a, b, ha, hb, only⟩ := chosen_and_other (two i) (hx i)
  constructor
  · intro c
    rcases only c with rfl | rfl
    · exact ⟨0, Or.inl ⟨ha, rfl⟩, fun t ht => ht.elim And.right fun h => (h.1 ha).elim⟩
    · exact ⟨1, Or.inr ⟨hb, rfl⟩, fun t ht => ht.elim (fun h => (hb h.1).elim) And.right⟩
  · intro t
    match t with
    | 0 =>
      refine ⟨a, Or.inl ⟨ha, rfl⟩, fun c hc => ?_⟩
      rcases hc with ⟨h, _⟩ | ⟨_, h⟩
      · exact (hx i).unique h ha
      · exact absurd h (by decide)
    | 1 =>
      refine ⟨b, Or.inr ⟨hb, rfl⟩, fun c hc => ?_⟩
      rcases hc with ⟨_, h⟩ | ⟨h, _⟩
      · exact absurd h (by decide)
      · rcases only c with rfl | rfl
        · exact (h ha).elim
        · rfl

/-- Step 2. Bijections give a choice function: the only element with the label `0`. -/
theorem choice_of_labels {X : I → Type v} {b : ∀ i, X i → Fin 2 → Prop}
    (hb : ∀ i, BijectionGraph (b i)) : ChoiceGraph X fun i a => b i a 0 :=
  fun i => (hb i).2 0

/-- A non-empty set of natural numbers has a least element, and only one. -/
theorem least_number (em : ∀ p : Prop, p ∨ ¬ p) (A : ℕ → Prop) (ne : ∃ n, A n) :
    ∃! n, A n ∧ ∀ m, A m → n ≤ m := by
  have search : ∀ n, (∃ l, A l ∧ ∀ m, A m → l ≤ m) ∨ ∀ m, A m → n ≤ m := by
    intro n
    induction n with
    | zero => exact Or.inr fun m _ => Nat.zero_le m
    | succ n ih =>
      rcases ih with h | h
      · exact Or.inl h
      · rcases em (A n) with hn | hn
        · exact Or.inl ⟨n, hn, h⟩
        · exact Or.inr fun m hm => Nat.lt_of_le_of_ne (h m hm) fun e => hn (e ▸ hm)
  obtain ⟨n, hn⟩ := ne
  obtain ⟨l, hl, le⟩ : ∃ l, A l ∧ ∀ m, A m → l ≤ m :=
    (search (n + 1)).elim id fun h => (Nat.not_succ_le_self n (h n hn)).elim
  exact ⟨l, ⟨hl, le⟩, fun k hk => Nat.le_antisymm (hk.2 l hl) (le k hk.1)⟩

/-- Step 3, the rule: `x` is the least element of the fibre over `y`. -/
def leastPreimage {A : Set ℕ} {Y : Type v} (f : A → Y) (y : Y) (x : A) : Prop :=
  f x = y ∧ ∀ x' : A, f x' = y → x.1 ≤ x'.1

/-- Step 3. The rule gives exactly one element for every `y`, and it lies over `y`. -/
theorem leastPreimage_unique (em : ∀ p : Prop, p ∨ ¬ p) {A : Set ℕ} {Y : Type v} {f : A → Y}
    (hf : ∀ y, ∃ x, f x = y) (y : Y) : ∃! x, leastPreimage f y x := by
  -- the fibre is a non-empty set of natural numbers
  have ne : ∃ n, ∃ h : n ∈ A, f ⟨n, h⟩ = y := (hf y).elim fun x hx => ⟨x.1, x.2, hx⟩
  obtain ⟨n, ⟨⟨hn, e⟩, le⟩, uniq⟩ := least_number em (fun n => ∃ h : n ∈ A, f ⟨n, h⟩ = y) ne
  exact ⟨⟨n, hn⟩, ⟨e, fun x' hx' => le x'.1 ⟨x'.2, hx'⟩⟩, fun x hx =>
    Subtype.ext (uniq x.1 ⟨⟨x.2, hx.1⟩, fun m ⟨hm, e'⟩ => hx.2 ⟨m, hm⟩ e'⟩)⟩

/-- Step 4. A set of two elements of a linearly ordered set has exactly one smaller element. -/
theorem smaller_unique {L : Type v} [LinearOrder L] {A : Set L} (two : TwoElements A) :
    ∃! a : A, ∀ c : A, a.1 ≤ c.1 := by
  obtain ⟨a, b, _, only⟩ := two
  have least : ∃ l : A, ∀ c : A, l.1 ≤ c.1 := by
    rcases le_total a.1 b.1 with h | h
    · refine ⟨a, fun c => ?_⟩
      rcases only c with rfl | rfl
      exacts [le_refl _, h]
    · refine ⟨b, fun c => ?_⟩
      rcases only c with rfl | rfl
      exacts [h, le_refl _]
  obtain ⟨l, hl⟩ := least
  exact ⟨l, hl, fun k hk => Subtype.ext (le_antisymm (hk l) (hl k))⟩

/-- The rules of all four steps, as graphs and without `Classical.choice`. In (c) the real line is
replaced by any linearly ordered set `L`. -/
theorem pairs_of_socks_by_rule (em : ∀ p : Prop, p ∨ ¬ p) :
    -- (a)
    (∀ (I : Type u) (X : I → Type v), (∀ i, TwoElements (X i)) →
      ((∃ x : ∀ i, X i → Prop, ∀ i, ∃! a, x i a) ↔
        ∃ b : ∀ i, X i → Fin 2 → Prop, ∀ i, (∀ a, ∃! t, b i a t) ∧ ∀ t, ∃! a, b i a t)) ∧
    -- (b)
    (∀ (A : Set ℕ) (Y : Type v) (f : A → Y), (∀ y, ∃ x, f x = y) →
      ∃ h : Y → A → Prop, (∀ y, ∃! x, h y x) ∧ ∀ y x, h y x → f x = y) ∧
    -- (c)
    ∀ (L : Type v) [LinearOrder L] (I : Type u) (X : I → Set L), (∀ i, TwoElements (X i)) →
      ∃ x : ∀ i, X i → Prop, ∀ i, ∃! a, x i a :=
  ⟨fun _ _ two => ⟨fun ⟨_, hx⟩ => ⟨_, labels_of_choice two hx⟩,
      fun ⟨_, hb⟩ => ⟨_, choice_of_labels hb⟩⟩,
    fun _ _ f hf => ⟨leastPreimage f, leastPreimage_unique em hf, fun _ _ h => h.1⟩,
    fun _ _ _ X two => ⟨fun i a => ∀ c : X i, a.1 ≤ c.1, fun i => smaller_unique (two i)⟩⟩

/-- A total single-valued relation is the graph of a function. Only here does Lean's choice axiom
take the value, and there is only one to take. -/
theorem function_of_graph {X : I → Type v} {x : ∀ i, X i → Prop} (hx : ChoiceGraph X x) :
    ∃ g : ∀ i, X i, ∀ i, x i (g i) :=
  ⟨fun i => (hx i).choose, fun i => (hx i).choose_spec.1⟩

/-- **x.set.maps.pairs-of-socks.solution.** Parts (a), (b) and (c), with functions, and with the
rule that defines each of them. -/
theorem pairs_of_socks_solution :
    -- (a) with the two rules
    (∀ (I : Type u) (X : I → Type v), (∀ i, ∃ a b : X i, a ≠ b ∧ ∀ c, c = a ∨ c = b) →
      (Nonempty (∀ i, X i) ↔ ∃ b : ∀ i, X i → Fin 2, ∀ i, Bijective (b i)) ∧
      (∀ x : ∀ i, X i, ∃ b : ∀ i, X i → Fin 2, ∀ i, Bijective (b i) ∧ b i (x i) = 0 ∧
        ∀ a, a ≠ x i → b i a = 1) ∧
      ∀ b : ∀ i, X i → Fin 2, (∀ i, Bijective (b i)) →
        ∃ x : ∀ i, X i, ∀ i a, b i a = 0 ↔ a = x i) ∧
    -- (b) with the least preimage
    (∀ (A : Set ℕ) (Y : Type v) (f : A → Y), Surjective f →
      ∃ h : Y → A, f ∘ h = id ∧ ∀ y x, f x = y → (h y : ℕ) ≤ x) ∧
    -- (c) with the smaller number
    ∀ (I : Type u) (X : I → Set ℝ), (∀ i, ∃ a b : X i, a ≠ b ∧ ∀ c, c = a ∨ c = b) →
      ∃ x : ∀ i, X i, ∀ i, ∀ c ∈ X i, (x i : ℝ) ≤ c := by
  refine ⟨fun I X two => ?_, fun A Y f hf => ?_, fun I X two => ?_⟩
  · have one : ∀ x : ∀ i, X i, ∃ b : ∀ i, X i → Fin 2, ∀ i, Bijective (b i) ∧ b i (x i) = 0 ∧
        ∀ a, a ≠ x i → b i a = 1 := by
      intro x
      have hb := labels_of_choice two (x := fun i a => a = x i) fun i => ⟨x i, rfl, fun _ h => h⟩
      have hg : ∀ i, ∃ g : X i → Fin 2, ∀ a, label (fun i a => a = x i) i a (g a) := fun i =>
        function_of_graph (hb i).1
      let b : ∀ i, X i → Fin 2 := fun i => (hg i).choose
      have rule : ∀ i a, label (fun i a => a = x i) i a (b i a) := fun i => (hg i).choose_spec
      refine ⟨b, fun i => ⟨⟨fun a a' e => ?_, fun t => ?_⟩, ?_, fun a ha => ?_⟩⟩
      · exact ((hb i).2 (b i a')).unique (e ▸ rule i a) (rule i a')
      · obtain ⟨a, ha, _⟩ := (hb i).2 t
        exact ⟨a, ((hb i).1 a).unique (rule i a) ha⟩
      · exact (rule i (x i)).elim And.right fun h => (h.1 rfl).elim
      · exact (rule i a).elim (fun h => (ha h.1).elim) And.right
    have two' : ∀ b : ∀ i, X i → Fin 2, (∀ i, Bijective (b i)) →
        ∃ x : ∀ i, X i, ∀ i a, b i a = 0 ↔ a = x i := by
      intro b hb
      have hx := choice_of_labels (b := fun i a t => b i a = t) fun i =>
        ⟨fun a => ⟨b i a, rfl, fun _ h => h.symm⟩, (hb i).existsUnique⟩
      obtain ⟨x, h0⟩ := function_of_graph hx
      exact ⟨x, fun i a => ⟨fun h => (hx i).unique h (h0 i), fun h => h ▸ h0 i⟩⟩
    refine ⟨⟨fun ⟨x⟩ => ?_, fun ⟨b, hb⟩ => ?_⟩, one, two'⟩
    · obtain ⟨b, hb⟩ := one x
      exact ⟨b, fun i => (hb i).1⟩
    · obtain ⟨x, _⟩ := two' b hb
      exact ⟨x⟩
  · obtain ⟨h, rule⟩ := function_of_graph (leastPreimage_unique Classical.em hf)
    exact ⟨h, funext fun y => (rule y).1, fun y => (rule y).2⟩
  · obtain ⟨x, rule⟩ := function_of_graph fun i => smaller_unique (two i)
    exact ⟨x, fun i c hc => rule i ⟨c, hc⟩⟩

end Socks

end Arche.Lessons.First.W1Maps.ProblemsMore
