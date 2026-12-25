import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Arche.Developments.SameFactor.Claim1

/-!
Certificate for the claim `m1` of `dev.lin.det.maps.same-factor`, stated in the opening: the table
of three parallelograms and the factor 7.
-/

/-- The area with a sign of the parallelogram with the sides `v` and `w`: `ad - bc` for
`v = (a, b)` and `w = (c, d)`. -/
def D (v w : ℝ × ℝ) : ℝ := v.1 * w.2 - v.2 * w.1

/-- The map that sends `(x, y)` to `(3x + 2y, x + 3y)`. -/
def T (v : ℝ × ℝ) : ℝ × ℝ := (3 * v.1 + 2 * v.2, v.1 + 3 * v.2)

/-- The claim `m1`. -/
theorem certificate :
    -- the sides after `T`, as in the table
    (T (1, 0) = (3, 1) ∧ T (0, 1) = (2, 3) ∧ T (1, 1) = (5, 4) ∧ T (0, 2) = (4, 6) ∧
      T (2, 1) = (8, 5) ∧ T (1, -1) = (1, -2)) ∧
    -- the areas before
    (D (1, 0) (0, 1) = 1 ∧ D (1, 1) (0, 2) = 2 ∧ D (2, 1) (1, -1) = -3) ∧
    -- the areas after
    (D (T (1, 0)) (T (0, 1)) = 7 ∧ D (T (1, 1)) (T (0, 2)) = 14 ∧
      D (T (2, 1)) (T (1, -1)) = -21) ∧
    -- the factor 7 for every parallelogram
    (∀ v w : ℝ × ℝ, D (T v) (T w) = 7 * D v w) := by
  refine ⟨?_, ?_, ?_, fun v w => ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [T, Prod.mk.injEq] <;> norm_num
  · refine ⟨?_, ?_, ?_⟩ <;> simp only [D] <;> norm_num
  · refine ⟨?_, ?_, ?_⟩ <;> simp only [D, T] <;> norm_num
  · simp only [D, T]
    ring

end Arche.Developments.SameFactor.Claim1
