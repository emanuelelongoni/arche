import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Module.Prod
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Arche.Developments.TwoSquares.Claim1

/-!
Certificate for the claim `m1` of `dev.lin.det.sign.two-squares`: the numbers in the opening and in
the sections "Two squares on one line" and "Stretch and slide".
-/

/-- The signed area `ad - bc` of the vectors `(a, b)` and `(c, d)` of the real plane. -/
def D (v w : ℝ × ℝ) : ℝ := v.1 * w.2 - v.2 * w.1

/-- The claim `m1`. -/
theorem certificate :
    -- the two unit squares, and the sum of their upright sides
    (|D (1, 0) (0, 1)| = 1 ∧ |D (1, 0) (0, -1)| = 1 ∧
      |D (1, 0) ((0, 1) + (0, -1))| = 0) ∧
    -- the two slides of the example
    ((1, 2) - (1 / 3 : ℝ) • ((3, 1) : ℝ × ℝ) = (0, 5 / 3) ∧
      (3, 1) - (3 / 5 : ℝ) • ((0, 5 / 3) : ℝ × ℝ) = (3, 0)) ∧
    -- the area
    (D (3, 1) (1, 2) = 5 ∧ (5 : ℝ) = 3 * (5 / 3)) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> norm_num [D]

end Arche.Developments.TwoSquares.Claim1
