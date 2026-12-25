import Arche.Lessons.First.W1Numbers.Rationals

set_option autoImplicit false

namespace Arche.Developments.MinusTimesMinus.Claim4

open Arche.Lessons.First.W1Numbers.Integers (CommRingLaws OrderLaws)
open Arche.Lessons.First.W1Numbers.Rationals

/-!
Certificate for the claim `m4` of `dev.set.numbers.pairs.minus-times-minus`, stated in the section
"It does not matter what they are".

`Q` is the set of classes of pairs of integers, with the sum, the product and the order of the
certificate of `set.numbers.rationals-work`; `x < y` means `x ≤ y` and `x ≠ y`. The proof there is
the one of the page: the values at `1`, at the natural numbers, at their negatives and at the
fractions are forced, and no denominator becomes `0`.
-/

universe u

/-- In an ordered field a sum `1 + 1 + ... + 1` is positive: `1 > 0`, and sums of positive elements
are positive. -/
theorem ones_pos {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (n : ℕ) :
    0 < ((n + 1 : ℕ) : K) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    exact add_pos ih one_pos

/-- The claim `m4`. -/
theorem certificate :
    -- the rational numbers are an ordered field
    (CommRingLaws Q ∧ (0 : Q) ≠ 1 ∧ (∀ x : Q, x ≠ 0 → ∃ y, x * y = 1) ∧ OrderLaws Q ∧
      ∀ x y : Q, x < y ↔ x ≤ y ∧ x ≠ y) ∧
    ∀ (K : Type u) [Field K] [LinearOrder K] [IsStrictOrderedRing K],
      -- `1 + 1 + ... + 1` is never `0` in `K`
      (∀ n : ℕ, n ≠ 0 → (n : K) ≠ 0) ∧
      -- there is exactly one map with the three conditions
      (∃! j : Q → K, j 1 = 1 ∧ (∀ x y, j (x + y) = j x + j y) ∧
        ∀ x y, j (x * y) = j x * j y) ∧
      -- and every such map is injective and strictly increasing
      ∀ j : Q → K, j 1 = 1 → (∀ x y, j (x + y) = j x + j y) → (∀ x y, j (x * y) = j x * j y) →
        Function.Injective j ∧ (∀ x y : Q, x < y → j x < j y) ∧
        ∀ x y : Q, x ≤ y ↔ j x ≤ j y := by
  refine ⟨⟨ring_laws, zero_ne_one', exists_inv, order_laws, fun _ _ => Iff.rfl⟩, ?_⟩
  intro K _ _ _
  refine ⟨fun n hn => ?_, ⟨emb K, ⟨emb_one, emb_add, emb_mul⟩,
    fun j h => emb_unique j h.1 h.2.1 h.2.2⟩, ?_⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    exact (ones_pos k).ne'
  · intro j one add mul
    rw [emb_unique j one add mul]
    refine ⟨emb_injective, fun _ _ => emb_lt, fun x y => ⟨fun h => ?_, fun h => ?_⟩⟩
    · by_cases e : x = y
      · rw [e]
      · exact (emb_lt ⟨h, e⟩).le
    · by_contra n
      have l : y ≤ x := (order_laws.total x y).resolve_left n
      have ne : y ≠ x := fun e => n (e ▸ l)
      exact absurd h (not_le.2 (emb_lt ⟨l, ne⟩))

end Arche.Developments.MinusTimesMinus.Claim4
