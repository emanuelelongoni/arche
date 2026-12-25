import Arche.Lessons.First.W9Counting.Table

set_option autoImplicit false

namespace Arche.Developments.TwoWays.Claim1

open Finset Arche.Lessons.First.W9Counting.Table

/-!
Certificate for the claim `m1` of `dev.comb.tally.double-count.two-ways`, stated in the opening and in
the section "One table, two sums".

A table has a finite set `X` of rows, a finite set `Y` of columns and a set `R ⊆ X × Y` of marks.
`row Y R x` is the number of marks in the row `x`, `col X R y` the number of marks in the column `y`,
and `average` is the sum divided by the number of summands.
-/

/-- The claim `m1`. -/
theorem certificate {α β : Type*} [DecidableEq α] [DecidableEq β] :
    -- the averages are `M / m` and `M / n`, and their quotient is `n / m`
    (∀ (X : Finset α) (Y : Finset β) (R : Finset (α × β)), R ⊆ X ×ˢ Y →
      1 ≤ #X → 1 ≤ #Y → 1 ≤ #R →
      average X (row Y R) = (#R : ℚ) / #X ∧ average Y (col X R) = (#R : ℚ) / #Y ∧
      average X (row Y R) / average Y (col X R) = (#Y : ℚ) / #X) ∧
    -- with 100 rows and 100 columns the averages are equal, so they are not 7 and 4
    (∀ (X : Finset α) (Y : Finset β) (R : Finset (α × β)), R ⊆ X ×ˢ Y →
      #X = 100 → #Y = 100 →
      average X (row Y R) = average Y (col X R) ∧
      ¬ (average X (row Y R) = 7 ∧ average Y (col X R) = 4)) ∧
    -- with 100 rows and 175 columns there is a table with the averages 7 and 4
    (∃ (X Y : Finset ℕ) (R : Finset (ℕ × ℕ)), R ⊆ X ×ˢ Y ∧ #X = 100 ∧ #Y = 175 ∧
      average X (row Y R) = 7 ∧ average Y (col X R) = 4) := by
  obtain ⟨h1, h2, -⟩ := ball (α := α) (β := β)
  refine ⟨fun X Y R hR hX hY hM => ?_, fun X Y R hR hX hY => ?_, (ball (α := ℕ) (β := ℕ)).2.2⟩
  · obtain ⟨a, b, c⟩ := h2 X Y R hR hX hY
    exact ⟨a, b, c (card_pos.1 hM)⟩
  · have e := (h1 X Y R hR hX hY).1
    refine ⟨e, fun ⟨a, b⟩ => ?_⟩
    rw [a, b] at e
    norm_num at e

end Arche.Developments.TwoWays.Claim1
