import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.DoValuesDecide.Claim2

/-!
Certificate for the claim `m2` of `dev.ring.free.values.do-values-decide`, stated in the opening and in the problem "Two questions, or any number", part (b).
The product over the empty set is `1`.
-/

open Polynomial

/-- The claim `m2`. -/
theorem certificate :
    (∀ (p : ℤ[X]) (A : Finset ℤ), p + ∏ a ∈ A, (X - C a) ≠ p ∧
      ∀ a ∈ A, (p + ∏ a ∈ A, (X - C a)).eval a = p.eval a) ∧
    (X : (ZMod 3)[X]) ≠ X ^ 3 ∧
    ∀ a : ZMod 3, (X : (ZMod 3)[X]).eval a = (X ^ 3 : (ZMod 3)[X]).eval a := by
  refine ⟨fun p A => ⟨fun h => ?_, fun a ha => ?_⟩, fun h => ?_, fun a => ?_⟩
  · exact (monic_prod_X_sub_C (fun a : ℤ => a) A).ne_zero (add_eq_left.1 h)
  · rw [eval_add, eval_prod, Finset.prod_eq_zero ha (by simp), add_zero]
  · have := congrArg (fun p : (ZMod 3)[X] => p.coeff 1) h
    simp [coeff_X_pow] at this
  · rw [eval_pow, eval_X]
    revert a
    decide

end Arche.Developments.DoValuesDecide.Claim2
