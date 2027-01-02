import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevLinFormsDiagonalTableOfSquares1.QuarterSquares

theorem product (x y : ℤ) :
    ⌊((x : ℝ) + y)^2 / 4⌋ - ⌊((x : ℝ) - y)^2 / 4⌋ = x*y := by
  have shift : ((x : ℝ) + y)^2 / 4 = ((x : ℝ) - y)^2 / 4 + ↑(x*y) := by
    rw [Int.cast_mul]
    ring
  rw [shift, Int.floor_add_intCast, add_sub_cancel_left]

end Arche.Lessons.Astra.ClaimsDevLinFormsDiagonalTableOfSquares1.QuarterSquares
