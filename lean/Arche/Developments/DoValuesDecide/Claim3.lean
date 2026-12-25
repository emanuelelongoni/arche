import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.DoValuesDecide.Claim3

/-!
Certificate for the claim `m3` of `dev.ring.free.values.do-values-decide`, stated in the section "A root splits off a factor", in the margin.
`ZMod 8` is the ring of remainders on division by `8`.
-/

open Polynomial

/-- The claim `m3`. -/
theorem certificate :
    (∀ a : ZMod 8, (X ^ 2 - 1 : (ZMod 8)[X]).eval a = 0 ↔ a = 1 ∨ a = 3 ∨ a = 5 ∨ a = 7) ∧
    (X ^ 2 - 1 : (ZMod 8)[X]) = (X - 1) * (X - 7) ∧
    (X ^ 2 - 1 : (ZMod 8)[X]) = (X - 3) * (X - 5) := by
  have h8 : (8 : (ZMod 8)[X]) = 0 := by
    rw [← map_ofNat C 8, show (OfNat.ofNat 8 : ZMod 8) = 0 by decide, C_0]
  refine ⟨fun a => ?_, by linear_combination (X - 1) * h8, by linear_combination (X - 2) * h8⟩
  simp only [eval_sub, eval_pow, eval_X, eval_one]
  revert a
  decide

end Arche.Developments.DoValuesDecide.Claim3
