import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.List
import Mathlib.Tactic.FinCases

set_option autoImplicit false

namespace Arche.Developments.NothingEqual.Claim1

/-!
Certificate for the claim `m1` of `dev.alg.laws.free-unique.nothing-equal-without-reason`, stated in
the opening.

A word is a list of letters. "The order does not matter" and "repetitions do not matter" are made
precise as in the reading: two words become equal if they have the same value in every algebra with
the laws in question, whatever is put in for the letters.
-/

universe u

section laws
variable {X : Type u}

/-- Two words have the same value in all monoids only if they are the same word. -/
theorem eq_iff_monoids (v w : List X) :
    v = w ↔ ∀ (M : Type u) [Monoid M] (a : X → M), (v.map a).prod = (w.map a).prod := by
  refine ⟨fun h M _ a => by rw [h], fun h => ?_⟩
  have key : ∀ l : List X, (l.map FreeMonoid.of).prod = FreeMonoid.ofList l := by
    intro l
    induction l with
    | nil => rfl
    | cons x l ih => rw [List.map_cons, List.prod_cons, ih]; rfl
  have := h (FreeMonoid X) FreeMonoid.of
  rw [key, key] at this
  exact congrArg FreeMonoid.toList this

/-- Two words have the same value in all commutative monoids exactly if they differ only in the
order of the letters. -/
theorem perm_iff_commMonoids (v w : List X) :
    v.Perm w ↔ ∀ (M : Type u) [CommMonoid M] (a : X → M), (v.map a).prod = (w.map a).prod := by
  refine ⟨fun h M _ a => (h.map a).prod_eq, fun h => ?_⟩
  have key : ∀ l : List X,
      (l.map fun x => Multiplicative.ofAdd ({x} : Multiset X)).prod = .ofAdd (l : Multiset X) := by
    intro l
    induction l with
    | nil => rfl
    | cons x l ih => rw [List.map_cons, List.prod_cons, ih]; rfl
  have := h (Multiplicative (Multiset X)) fun x => .ofAdd {x}
  rw [key, key] at this
  exact Multiset.coe_eq_coe.1 (Multiplicative.ofAdd.injective this)

/-- The value of the nonempty word with the first letter `x` and the other letters `l`, in a set
with a multiplication. No neutral element is needed. -/
def value {M : Type u} [Mul M] (a : X → M) (x : X) (l : List X) : M :=
  l.foldl (fun m y => m * a y) (a x)

theorem value_append {M : Type u} [Mul M] (a : X → M) (x y : X) (l : List X) :
    value a x (l ++ [y]) = value a x l * a y := by
  simp [value]

/-- In a semilattice a factor that occurs already may be left out. -/
theorem value_absorb {M : Type u} [CommSemigroup M] (idem : ∀ m : M, m * m = m) (a : X → M)
    (x z : X) (l : List X) (hz : z ∈ x :: l) : value a x l * a z = value a x l := by
  induction l using List.reverseRecOn with
  | nil =>
    obtain rfl := List.mem_singleton.1 hz
    exact idem _
  | append_singleton l y ih =>
    rw [value_append]
    have : z ∈ x :: l ∨ z = y := by simpa [or_assoc] using hz
    rcases this with h | rfl
    · rw [mul_right_comm, ih h]
    · rw [mul_assoc, idem]

/-- What is left out factor by factor may be left out as a whole. -/
theorem mul_value {M : Type u} [CommSemigroup M] (a : X → M) (V : M) (y : X) (m : List X)
    (h : ∀ z ∈ y :: m, V * a z = V) : V * value a y m = V := by
  induction m using List.reverseRecOn with
  | nil => exact h y (by simp)
  | append_singleton m z ih =>
    rw [value_append, ← mul_assoc, ih fun t ht => h t (by
      rcases List.mem_cons.1 ht with rfl | ht <;> simp [*]), h z (by simp)]

/-- Two nonempty words have the same value in all semilattices exactly if the same letters occur in
them. -/
theorem letters_iff_semilattices [DecidableEq X] (x y : X) (l m : List X) :
    (x :: l).toFinset = (y :: m).toFinset ↔
      ∀ (M : Type u) [CommSemigroup M], (∀ m : M, m * m = m) →
        ∀ a : X → M, value a x l = value a y m := by
  constructor
  · intro h M _ idem a
    have e : ∀ z, z ∈ x :: l ↔ z ∈ y :: m := fun z => by
      rw [← List.mem_toFinset, h, List.mem_toFinset]
    rw [← mul_value a (value a x l) y m fun z hz => value_absorb idem a x z l ((e z).2 hz),
      mul_comm, mul_value a (value a y m) x l fun z hz => value_absorb idem a y z m ((e z).1 hz)]
  · intro h
    let _ : CommSemigroup (Set X) :=
      { mul := fun S T => S ∪ T, mul_assoc := Set.union_assoc, mul_comm := Set.union_comm }
    have key : ∀ (x : X) (l : List X), value (fun z => ({z} : Set X)) x l = {z | z ∈ x :: l} := by
      intro x l
      induction l using List.reverseRecOn with
      | nil => ext; simp [value]
      | append_singleton l y ih =>
        rw [value_append, ih]
        ext z
        change (z ∈ x :: l ∨ z = y) ↔ z ∈ x :: (l ++ [y])
        simp [or_assoc]
    have := h (Set X) (fun S => Set.union_self S) fun z => {z}
    rw [key, key] at this
    ext z
    rw [List.mem_toFinset, List.mem_toFinset]
    exact Set.ext_iff.1 this z

end laws

/-- How often `a = 0` and how often `b = 1` occurs in a word. -/
def counts (w : List (Fin 2)) : ℕ × ℕ := (w.count 0, w.count 1)

theorem counts_eq_iff (v w : List (Fin 2)) : counts v = counts w ↔ v.Perm w := by
  rw [List.perm_iff_count, Fin.forall_fin_two]
  exact Prod.mk_inj

/-- The nonempty words with at most three letters, as a finite list of possibilities. -/
def short : Finset (List (Fin 2)) :=
  (Finset.univ.image fun x : Fin 2 => [x]) ∪
  (Finset.univ.image fun p : Fin 2 × Fin 2 => [p.1, p.2]) ∪
  Finset.univ.image fun p : Fin 2 × Fin 2 × Fin 2 => [p.1, p.2.1, p.2.2]

theorem short_eq : {w : List (Fin 2) | w ≠ [] ∧ w.length ≤ 3} = ↑short := by
  ext w
  match w with
  | [] => simp [short]
  | [x] => simp [short]
  | [x, y] => simp [short]
  | [x, y, z] => simp [short]
  | x :: y :: z :: t :: l => simp [short]

theorem nonempty_letters (S : Finset (Fin 2)) (h : S.Nonempty) :
    S = {0} ∨ S = {1} ∨ S = {0, 1} := by
  revert h; revert S; decide

/-- The claim `m1`, with the letters `a = 0` and `b = 1`. -/
theorem certificate :
    -- what is made equal: nothing in all monoids, the order in all commutative monoids, the order
    -- and the repetitions in all semilattices
    ((∀ v w : List (Fin 2), v = w ↔
        ∀ (M : Type) [Monoid M] (a : Fin 2 → M), (v.map a).prod = (w.map a).prod) ∧
      (∀ v w : List (Fin 2), counts v = counts w ↔
        ∀ (M : Type) [CommMonoid M] (a : Fin 2 → M), (v.map a).prod = (w.map a).prod) ∧
      (∀ v w : List (Fin 2), counts v = counts w ↔ v.Perm w) ∧
      ∀ (x y : Fin 2) (l m : List (Fin 2)), (x :: l).toFinset = (y :: m).toFinset ↔
        ∀ (M : Type) [CommSemigroup M], (∀ m : M, m * m = m) →
          ∀ a : Fin 2 → M, value a x l = value a y m) ∧
    -- there are 14 nonempty words with at most three letters, and infinitely many words
    {w : List (Fin 2) | w ≠ [] ∧ w.length ≤ 3}.ncard = 14 ∧
    {w : List (Fin 2) | w ≠ []}.Infinite ∧
    -- up to the order 9 are left, the pairs `(i, j)` with `1 ≤ i + j ≤ 3`
    (counts '' {w | w ≠ [] ∧ w.length ≤ 3} = {p | 1 ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ 3} ∧
      (counts '' {w | w ≠ [] ∧ w.length ≤ 3}).ncard = 9) ∧
    -- if repetitions are ignored too, three are left: only `a`, only `b`, and both
    (List.toFinset '' {w : List (Fin 2) | w ≠ [] ∧ w.length ≤ 3} = {{0}, {1}, {0, 1}} ∧
      (List.toFinset '' {w : List (Fin 2) | w ≠ [] ∧ w.length ≤ 3}).ncard = 3) ∧
    -- and the same three are left of all nonempty words
    List.toFinset '' {w : List (Fin 2) | w ≠ []} = {{0}, {1}, {0, 1}} := by
  have three : ∀ S ∈ ({{0}, {1}, {0, 1}} : Set (Finset (Fin 2))),
      ∃ w : List (Fin 2), (w ≠ [] ∧ w.length ≤ 3) ∧ w.toFinset = S := by
    rintro S (rfl | rfl | rfl)
    · exact ⟨[0], by simp, rfl⟩
    · exact ⟨[1], by simp, rfl⟩
    · exact ⟨[0, 1], by simp, rfl⟩
  have back : ∀ w : List (Fin 2), w ≠ [] →
      w.toFinset ∈ ({{0}, {1}, {0, 1}} : Set (Finset (Fin 2))) := fun w hw =>
    nonempty_letters _ (List.toFinset_nonempty_iff w |>.2 hw)
  refine ⟨⟨eq_iff_monoids, fun v w => (counts_eq_iff v w).trans (perm_iff_commMonoids v w),
    counts_eq_iff, letters_iff_semilattices⟩, ?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · rw [short_eq, Set.ncard_coe_finset]; decide
  · refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => List.replicate (n + 1) 0) ?_ ?_
    · intro m n h
      simpa using congrArg List.length h
    · intro n; simp [List.replicate_succ]
  · ext ⟨i, j⟩
    constructor
    · rintro ⟨w, ⟨h0, h3⟩, h⟩
      have len : w.length = w.count 0 + w.count 1 := by
        clear h h0 h3
        induction w with
        | nil => rfl
        | cons x w ih => fin_cases x <;> simp [ih] <;> omega
      obtain ⟨rfl, rfl⟩ := Prod.mk_inj.1 h
      have := List.length_pos_iff.2 h0
      exact ⟨by dsimp only; omega, by dsimp only; omega⟩
    · rintro ⟨h1, h3⟩
      dsimp only at h1 h3
      refine ⟨List.replicate i 0 ++ List.replicate j 1, ⟨?_, by simpa using h3⟩, ?_⟩
      · intro h
        have := congrArg List.length h
        simp at this
        omega
      · simp [counts, List.count_replicate]
  · rw [short_eq, ← Finset.coe_image, Set.ncard_coe_finset]; decide
  · ext S
    exact ⟨fun ⟨w, hw, h⟩ => h ▸ back w hw.1, three S⟩
  · rw [short_eq, ← Finset.coe_image, Set.ncard_coe_finset]; decide
  · ext S
    exact ⟨fun ⟨w, hw, h⟩ => h ▸ back w hw, fun h => (three S h).imp fun w hw => ⟨hw.1.1, hw.2⟩⟩

end Arche.Developments.NothingEqual.Claim1
