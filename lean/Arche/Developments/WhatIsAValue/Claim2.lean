import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.WhatIsAValue.Claim2

/-!
Certificate for the claim `m2` of `dev.ring.points.first.what-is-a-value`, stated in the table and the picture of "A point is a way to read off values".
-/

open Polynomial

/-- The claim `m2`. -/
theorem certificate :
    ((X ^ 2 + 1 : ℝ[X]).eval 2 = 5 ∧ aeval Complex.I (X ^ 2 + 1 : ℝ[X]) = 0) ∧
    (∀ x : ZMod 2, x ^ 2 + 1 = 0 ↔ x = 1) ∧
    (∀ x : ZMod 5, x ^ 2 + 1 = 0 ↔ x = 2 ∨ x = 3) ∧
    (∀ x : ZMod 13, x ^ 2 + 1 = 0 ↔ x = 5 ∨ x = 8) ∧
    (∀ x : ZMod 3, x ^ 2 + 1 ≠ 0) ∧ (∀ x : ZMod 7, x ^ 2 + 1 ≠ 0) ∧ ∀ x : ZMod 11, x ^ 2 + 1 ≠ 0 := by
  refine ⟨⟨?_, by simp⟩, by decide, by decide, by decide, by decide, by decide, by decide⟩
  simp only [eval_add, eval_pow, eval_X, eval_one]
  norm_num

end Arche.Developments.WhatIsAValue.Claim2
