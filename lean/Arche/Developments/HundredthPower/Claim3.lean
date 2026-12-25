import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.LinearAlgebra.Matrix.Notation

set_option autoImplicit false

namespace Arche.Developments.HundredthPower.Claim3

open Polynomial

/-!
Certificate for the claim `m3` of `dev.lin.annihilate.nilpotent.hundredth-power`, stated in the
section "An equation that has no solution". The field with three elements is `ZMod 3`.
-/

/-- Over the field with three elements `A = (0 1 0; 0 0 2; 0 0 0)` and `B = (0 0 0; 1 0 0; 0 1 0)`
satisfy `AB - BA = I`. On the polynomials over any field `K`, with `A` the derivative and `B` the
multiplication by `x`, both linear, `AB - BA` is the identity. -/
theorem certificate :
    ((!![0, 1, 0; 0, 0, 2; 0, 0, 0] : Matrix (Fin 3) (Fin 3) (ZMod 3)) *
        !![0, 0, 0; 1, 0, 0; 0, 1, 0] -
      !![0, 0, 0; 1, 0, 0; 0, 1, 0] * !![0, 1, 0; 0, 0, 2; 0, 0, 0] = 1) ∧
    ∀ (K : Type*) [Field K],
      (derivative : K[X] →ₗ[K] K[X]) ∘ₗ LinearMap.mulLeft K (X : K[X]) -
        LinearMap.mulLeft K (X : K[X]) ∘ₗ derivative = LinearMap.id := by
  refine ⟨by decide, fun K _ => LinearMap.ext fun f => ?_⟩
  simp [derivative_mul]

end Arche.Developments.HundredthPower.Claim3
