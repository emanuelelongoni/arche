import Arche.Lessons.First.W9Counting.Overlaps

set_option autoImplicit false

namespace Arche.Developments.WhatOverlaps.Claim1

open Finset Arche.Lessons.First.W9Counting.Overlaps

/-!
Certificate for the claim `m1` of `dev.comb.tally.exactly.what-overlaps`, stated in the section
"What do the pairs know?".
-/

/-- The claim `m1`. The formulas are equations between integers, so that `-` is the true difference. -/
theorem certificate :
    -- two finite sets
    (∀ {α : Type*} [DecidableEq α] (A B : Finset α), (#(A ∪ B) : ℤ) = #A + #B - #(A ∩ B)) ∧
    -- three finite sets
    (∀ {α : Type*} [DecidableEq α] (A B C : Finset α), (#(A ∪ B ∪ C) : ℤ) =
      #A + #B + #C - #(A ∩ B) - #(A ∩ C) - #(B ∩ C) + #(A ∩ B ∩ C)) ∧
    -- the three sides of a triangle
    (∀ A B C : Finset ℕ, A = {1, 2} → B = {1, 3} → C = {2, 3} →
      #A = 2 ∧ #B = 2 ∧ #C = 2 ∧ #(A ∩ B) = 1 ∧ #(A ∩ C) = 1 ∧ #(B ∩ C) = 1 ∧
      #(A ∪ B ∪ C) = 3) ∧
    -- the three rays of a star
    (∀ A B C : Finset ℕ, A = {1, 2} → B = {1, 3} → C = {1, 4} →
      #A = 2 ∧ #B = 2 ∧ #C = 2 ∧ #(A ∩ B) = 1 ∧ #(A ∩ C) = 1 ∧ #(B ∩ C) = 1 ∧
      #(A ∪ B ∪ C) = 4) := by
  refine ⟨fun A B => ?_, fun A B C => ?_, ?_, ?_⟩
  · have := card_union_add_card_inter A B
    omega
  · have h := three_sets ![A, B, C]
    simp only [union, sizes, overlaps, triple, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at h
    push_cast at h
    linarith
  · rintro _ _ _ rfl rfl rfl
    decide
  · rintro _ _ _ rfl rfl rfl
    decide

end Arche.Developments.WhatOverlaps.Claim1
