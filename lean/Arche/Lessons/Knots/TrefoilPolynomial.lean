import Mathlib
import Arche.Lessons.Knots.TwoTrefoils

namespace Arche.Lessons.Knots.TrefoilPolynomial
open Arche.Lessons.Knots.Bracket Jones TwoTrefoils

def unknot : Data := (writhe Diagram.circle, .leaf 0)

theorem trivialValue {K : Type} [Field K] (x : K) : X x unknot = 1 := by
  simp [unknot,X,writhe,Diagram.circle]

/-- top.knots.trefoil.proof-by-polynomial. Either handedness has
a value at two distinct from the constant polynomial of the circle. -/
theorem knotted (s : Bool) : ¬ Moves (trefoil s) unknot := by
  have hx : (2 : ℚ) ≠ 0 := by decide
  have differs : X (2 : ℚ) (trefoil s) ≠ 1 := by
    cases s
    · rw [negative hx]
      norm_num [poly]
    · rw [positive hx]
      norm_num [poly]
  intro h
  exact differs ((Jones.invariant hx h).trans (trivialValue _))

end Arche.Lessons.Knots.TrefoilPolynomial
