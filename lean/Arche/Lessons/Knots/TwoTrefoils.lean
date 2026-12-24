import Mathlib
import Arche.Lessons.Knots.Jones

namespace Arche.Lessons.Knots.TwoTrefoils
open Arche.Lessons.Knots.Bracket Bracket.Resolution Jones Diagram

/- Closed two-strand braid. With no cuts there are two through strands.
The first transverse cut connects them. Each later cut traps a loop. -/
def braid : ℕ → ℕ → Resolution
  | 0, k => leaf (if k = 0 then 1 else k-1)
  | n+1, k => fork (braid n k) (braid n (k+1))

def trefoil (s : Bool) : Data :=
  (writhe (twist s), if s then braid 3 0 else Jones.flip (braid 3 0))

variable {K : Type} [Field K] {x : K}

/-- top.knots.two-trefoils.proof s1. Group the eight leaves by cut count. -/
theorem eight (hx : x ≠ 0) : eval x (braid 3 0) =
    x^3 * δ x + 3*x + 3*x⁻¹ * δ x + (x⁻¹)^3 * δ x ^ 2 := by
  simp [braid,eval]
  field_simp
  ring

/-- top.knots.two-trefoils.proof s1. Substitute the loop polynomial. -/
theorem bracketValue (hx : x ≠ 0) :
    eval x (braid 3 0) = (x⁻¹)^7 - (x⁻¹)^3 - x^5 := by
  rw [eight hx]
  have square : δ x ^ 2 = x^4 + 2 + (x⁻¹)^4 := by
    unfold δ
    field_simp
    ring
  rw [square]
  unfold δ
  field_simp
  ring

def poly (x : K) := x^4 + x^12 - x^16

/-- top.knots.two-trefoils.proof s2. Normalize at writhe three. -/
theorem positive (hx : x ≠ 0) : X x (trefoil true) = poly x⁻¹ := by
  have w : writhe (twist true) = 3 := by decide
  simp only [trefoil,w,ite_true,X,bracketValue hx,poly]
  norm_num
  field_simp
  ring

/-- top.knots.two-trefoils.proof s2. Apply the mirror substitution. -/
theorem negative (hx : x ≠ 0) : X x (trefoil false) = poly x := by
  have m : trefoil false = (-(trefoil true).1, Jones.flip (trefoil true).2) := by
    change (writhe (twist false), Jones.flip (braid 3 0)) =
      (-(writhe (twist true)), Jones.flip (braid 3 0))
    rw [show writhe (twist false) = -(writhe (twist true)) by decide]
  rw [m,mirror]
  simpa using positive (inv_ne_zero hx)

/-- top.knots.two-trefoils.proof s2. One rational evaluation distinguishes
the two polynomial functions and hence the resolved move classes. -/
theorem distinct : ¬ Moves (trefoil true) (trefoil false) := by
  intro h
  have hx : (2 : ℚ) ≠ 0 := by decide
  have e := Jones.invariant hx h
  rw [positive hx,negative hx] at e
  norm_num [poly] at e

end Arche.Lessons.Knots.TwoTrefoils
