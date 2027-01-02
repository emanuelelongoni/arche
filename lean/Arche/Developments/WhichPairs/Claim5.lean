import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Tactic
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Data.ZMod.Basic

set_option autoImplicit false

namespace Arche.Developments.WhichPairs.Claim5

open Polynomial

/-!
Certificate for the claim `m5` of `dev.ring.factoring.quartic.which-pairs`, stated in
the section "Over any field".
-/

/-- The claim `m5`. The factorisations of `X ^ 4 + 1` with remainders modulo `3`, `5` and `7`, and the
square that is behind each of them: `-2 = 1 ^ 2` modulo `3`, `-1 = 2 ^ 2` modulo `5` and
`2 = 3 ^ 2` modulo `7`. -/
theorem certificate :
    ((X ^ 4 + 1 : (ZMod 3)[X]) = (X ^ 2 + X - 1) * (X ^ 2 - X - 1) ∧ (-2 : ZMod 3) = 1 ^ 2) ∧
    ((X ^ 4 + 1 : (ZMod 5)[X]) = (X ^ 2 - 2) * (X ^ 2 + 2) ∧ (-1 : ZMod 5) = 2 ^ 2) ∧
    ((X ^ 4 + 1 : (ZMod 7)[X]) = (X ^ 2 - 3 * X + 1) * (X ^ 2 + 3 * X + 1) ∧
      (2 : ZMod 7) = 3 ^ 2) := by
  have h3 : (3 : (ZMod 3)[X]) = 0 := CharP.cast_eq_zero (ZMod 3)[X] 3
  have h5 : (5 : (ZMod 5)[X]) = 0 := CharP.cast_eq_zero (ZMod 5)[X] 5
  have h7 : (7 : (ZMod 7)[X]) = 0 := CharP.cast_eq_zero (ZMod 7)[X] 7
  refine ⟨⟨?_, by decide⟩, ⟨?_, by decide⟩, ?_, by decide⟩
  · linear_combination X ^ 2 * h3
  · linear_combination h5
  · linear_combination X ^ 2 * h7

end Arche.Developments.WhichPairs.Claim5
