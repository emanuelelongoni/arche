import Arche.Lessons.First.W7Extensions.FourNumbers

set_option autoImplicit false

namespace Arche.Developments.RoomToDivide.Claim1

/-!
Certificate for the claim `m1` of `dev.fld.extensions.finite-domain.room-to-divide`, stated in the
opening. That inverses exist comes, as in the reading, from the theorem on rings of finite dimension
without zero divisors, and not from a formula.
-/

open Arche.Lessons.First.W7Extensions

/-- The set `L` of all real numbers `w + x√2 + y√3 + z√6` with rational `w, x, y, z`. -/
def L : Set ℝ := {r | ∃ w x y z : ℚ, r = w + x * √2 + y * √3 + z * √6}

/-- `L` is closed under inverses of its elements other than 0. -/
theorem inverse_mem {r : ℝ} (hr : r ∈ L) (h0 : r ≠ 0) : 1 / r ∈ L := by
  obtain ⟨w, x, y, z, rfl⟩ := hr
  obtain ⟨w', x', y', z', h⟩ := FourNumbers.known_before w x y z h0
  exact ⟨w', x', y', z', by rw [one_div]; exact inv_eq_of_mul_eq_one_right h⟩

/-- The claim `m1`. -/
theorem certificate :
    -- the three calculations with roots
    1 / (1 + √2) = √2 - 1 ∧
    (1 + √2 + √3) * (1 + √2 - √3) = 2 * √2 ∧
    1 / (1 + √2 + √3) = (2 + √2 - √6) / 4 ∧
    -- sums and products of numbers in `L` are in `L`
    (∀ r ∈ L, ∀ s ∈ L, r + s ∈ L) ∧
    (∀ r ∈ L, ∀ s ∈ L, r * s ∈ L) ∧
    -- and so is the inverse of each of them except 0
    (∀ r ∈ L, r ≠ 0 → 1 / r ∈ L) ∧
    -- in particular for the number in the opening, which is not 0
    3 - √2 + 5 * √3 - 7 * √6 ≠ 0 ∧
    1 / (3 - √2 + 5 * √3 - 7 * √6) ∈ L := by
  have sq2 := FourNumbers.sq2
  have sq3 := FourNumbers.sq3
  have special : (3 - √2 + 5 * √3 - 7 * √6 : ℝ) = FourNumbers.num 3 (-1) 5 (-7) := by
    simp only [FourNumbers.num]
    push_cast
    ring
  have ne : (3 - √2 + 5 * √3 - 7 * √6 : ℝ) ≠ 0 := by
    rw [special]
    intro h
    exact absurd (FourNumbers.compare h).1 (by norm_num)
  refine ⟨?_, ?_, FourNumbers.four_numbers.2.2.2.2.2.2.2.2.1, ?_, ?_, fun r => inverse_mem, ne,
    inverse_mem ⟨3, -1, 5, -7, special⟩ ne⟩
  · rw [one_div]
    exact inv_eq_of_mul_eq_one_right (by linear_combination sq2)
  · linear_combination sq2 - sq3
  · exact fun r hr s hs => FourNumbers.ring.add_mem hr hs
  · exact fun r hr s hs => FourNumbers.ring.mul_mem hr hs

end Arche.Developments.RoomToDivide.Claim1
