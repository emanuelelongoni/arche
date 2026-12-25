import Arche.Lessons.First.W9Counting.Dividing

set_option autoImplicit false

namespace Arche.Developments.HowManyChoices.Claim2

/-!
Certificate for the claim `m2` of `dev.comb.tally.multinomial.how-many-choices`, stated in the section
"Forgetting the order".

`Arrangement k X` is the type of the arrangements of `k` elements of `X`: injective maps `Fin k → X`. The
set of letters of an arrangement is its range.
-/

open Finset Function Arche.Lessons.First.W9Counting.Words Arche.Lessons.First.W9Counting.Dividing

/-- The arrangements whose set of letters is `A` are the arrangements of the elements of `A`. -/
theorem card_fibre {X : Type*} [Finite X] (k : ℕ) (A : Set X) (hA : Nat.card A = k) :
    Nat.card {a : Arrangement k X // Set.range a.1 = A} = k.factorial := by
  rw [← card_full_arrangements hA]
  symm
  refine Nat.card_eq_of_bijective (fun a => ⟨⟨fun i => (a.1 i : X),
    Subtype.val_injective.comp a.2⟩, ?_⟩) ⟨fun a b h => ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact (a.1 i).2
    · intro hx
      obtain ⟨i, hi⟩ := (bijective_of_arrangement hA a).2 ⟨x, hx⟩
      exact ⟨i, congrArg Subtype.val hi⟩
  · ext i
    exact congrFun (congrArg (fun a => a.1.1) h) i
  · rintro ⟨a, rfl⟩
    exact ⟨⟨fun i => ⟨a.1 i, i, rfl⟩, fun i j h => a.2 (congrArg Subtype.val h)⟩, rfl⟩

/-- The claim `m2`. The divisibility is proved as in the reading: the product counts the arrangements
of `k` elements of a set with `m + k - 1` elements, and the map that forgets the order has fibres with
`k!` elements. -/
theorem certificate :
    -- `m (m + 1) ⋯ (m + k - 1)` is divisible by `k!`
    (∀ k m : ℕ, 1 ≤ m → k.factorial ∣ ∏ i ∈ range k, (m + i)) ∧
    -- each set `A` with `k` elements is the set of letters of exactly `k!` arrangements
    (∀ (X : Type*) [Finite X] (k : ℕ) (A : Set X), Nat.card A = k →
      Nat.card {a : {w : Fin k → X // Injective w} // Set.range a.1 = A} = k.factorial) := by
  refine ⟨fun k m hm => ?_, fun X _ k A hA => card_fibre k A hA⟩
  obtain ⟨m, rfl⟩ : ∃ l, m = l + 1 := ⟨m - 1, by omega⟩
  have h : Nat.card (Arrangement k (Fin (m + k))) = ∏ i ∈ range k, (m + 1 + i) := by
    rw [Nat.card_congr (Equiv.subtypeInjectiveEquivEmbedding _ _), Nat.card_eq_fintype_card,
      Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin,
      Nat.add_descFactorial_eq_ascFactorial, Nat.ascFactorial_eq_prod_range]
  rw [← h, without_repetition]
  exact Dvd.intro _ rfl

end Arche.Developments.HowManyChoices.Claim2
