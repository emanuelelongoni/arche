import Mathlib
import Arche.Drills.Uniform

set_option autoImplicit false

namespace Arche.Drills.Items.Uniform

/-!
Certificate for the first drill of `library/drills/grp.order.uniform-fibres.yaml`. That all non-empty
fibres have the same size is `Arche.Drills.Uniform.SameSize`, the same as for the family `uniform`.
-/

open Arche.Drills.Uniform (SameSize)

/-- Squaring on a finite set of integers. -/
def sq (A : Finset ℤ) (x : A) : ℤ := (x : ℤ) ^ 2

/-- The number of elements of `A` with square `y`. -/
def times (A : Finset ℤ) (y : ℤ) : ℕ := (A.filter fun x => x ^ 2 = y).card

theorem fibre_ncard (A : Finset ℤ) (y : ℤ) : (sq A ⁻¹' {y}).ncard = times A y := by
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective, times, ← Set.ncard_coe_finset]
  congr 1
  ext x
  simp [sq, and_comm]

theorem sameSize_iff (A : Finset ℤ) :
    SameSize (sq A) ↔ ∀ a ∈ A, ∀ b ∈ A, times A (a ^ 2) = times A (b ^ 2) := by
  simp only [SameSize, fibre_ncard, Set.forall_mem_range, sq, Subtype.forall]

/-- Drill `grp.order.uniform-fibres/squares-of-a-few`. For squaring all non-empty fibres have the same
size on `{-2, -1, 1, 2}` and on `{0, 1, 2, 3}`, and not on `{-2, -1, 0, 1, 2}` nor on `{-1, 1, 2}`.
The values and how often each is reached are the ones in the explanation. -/
theorem squares_of_a_few :
    (¬ SameSize (sq {-2, -1, 0, 1, 2}) ∧ SameSize (sq {-2, -1, 1, 2}) ∧
      SameSize (sq {0, 1, 2, 3}) ∧ ¬ SameSize (sq {-1, 1, 2})) ∧
    (∀ (A : Finset ℤ) (y : ℤ), (sq A ⁻¹' {y}).ncard = times A y) ∧
    (Set.range (sq {-2, -1, 1, 2}) = {1, 4} ∧
      times {-2, -1, 1, 2} 1 = 2 ∧ times {-2, -1, 1, 2} 4 = 2) ∧
    (∀ y ∈ Set.range (sq {0, 1, 2, 3}), times {0, 1, 2, 3} y = 1) ∧
    (times {-2, -1, 0, 1, 2} 0 = 1 ∧ times {-2, -1, 0, 1, 2} 1 = 2 ∧
      times {-2, -1, 0, 1, 2} 4 = 2) ∧
    (times {-1, 1, 2} 1 = 2 ∧ times {-1, 1, 2} 4 = 1) := by
  refine ⟨?_, fibre_ncard, ⟨?_, by decide, by decide⟩, ?_, by decide, by decide⟩
  · simp only [sameSize_iff]; decide
  · ext y
    simp only [Set.mem_range, sq, Subtype.exists, Finset.mem_insert, Finset.mem_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, rfl | rfl | rfl | rfl, rfl⟩ <;> decide
    · rintro (rfl | rfl)
      · exact ⟨1, by decide, by decide⟩
      · exact ⟨2, by decide, by decide⟩
  · rw [Set.forall_mem_range, Subtype.forall]
    simp only [sq]; decide

end Arche.Drills.Items.Uniform
