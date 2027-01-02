import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic

/-!
# Cancellation and the solution of linear equations in a group

The four statements hold in an arbitrary group, finite or infinite. The proofs use only the group
axioms: multiply by `a⁻¹` on the side where `a` stands and reassociate.
-/

namespace Arche.Lessons.GroupProofs.Foundations.CancellationLaws

variable {G : Type*} [Group G]

/-- `grp.foundations.cancellation-left.proof`: multiply `a x = a y` by `a⁻¹` on the left and
reassociate. -/
theorem cancel_left (a x y : G) (h : a * x = a * y) : x = y := by
  have h' : a⁻¹ * (a * x) = a⁻¹ * (a * y) := congrArg (fun z => a⁻¹ * z) h
  rwa [← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul, one_mul] at h'

/-- `grp.foundations.cancellation-right.proof`: multiply `x a = y a` by `a⁻¹` on the right and
reassociate. -/
theorem cancel_right (a x y : G) (h : x * a = y * a) : x = y := by
  have h' : x * a * a⁻¹ = y * a * a⁻¹ := congrArg (fun z => z * a⁻¹) h
  rwa [mul_assoc, mul_assoc, mul_inv_cancel, mul_one, mul_one] at h'

/-- `grp.foundations.cancellation-solve-left.proof`: `a⁻¹ b` solves `a x = b` by substitution, and
multiplication by `a⁻¹` on the left forces every solution to be `a⁻¹ b`. -/
theorem solve_left (a b : G) : a * (a⁻¹ * b) = b ∧ ∀ x : G, a * x = b → x = a⁻¹ * b := by
  constructor
  · rw [← mul_assoc, mul_inv_cancel, one_mul]
  · intro x hx
    have h' : a⁻¹ * (a * x) = a⁻¹ * b := congrArg (fun z => a⁻¹ * z) hx
    rwa [← mul_assoc, inv_mul_cancel, one_mul] at h'

/-- `grp.foundations.cancellation-solve-right.proof`: `b a⁻¹` solves `y a = b` by substitution, and
multiplication by `a⁻¹` on the right forces every solution to be `b a⁻¹`. -/
theorem solve_right (a b : G) : b * a⁻¹ * a = b ∧ ∀ y : G, y * a = b → y = b * a⁻¹ := by
  constructor
  · rw [mul_assoc, inv_mul_cancel, mul_one]
  · intro y hy
    have h' : y * a * a⁻¹ = b * a⁻¹ := congrArg (fun z => z * a⁻¹) hy
    rwa [mul_assoc, mul_inv_cancel, mul_one] at h'

end Arche.Lessons.GroupProofs.Foundations.CancellationLaws
