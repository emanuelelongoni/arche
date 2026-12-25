import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

set_option autoImplicit false

namespace Arche.Developments.SameFactor.Claim5

open Polynomial

/-!
Certificate for the claim `m5` of `dev.lin.det.maps.same-factor`, stated in the last pause of the
section "One vector at a time".
-/

/-- The claim `m5`. -/
theorem certificate :
    -- no matrices with at least one row
    (∀ n : ℕ, 1 ≤ n → ¬ ∃ S T : Matrix (Fin n) (Fin n) ℝ, S * T - T * S = 1) ∧
    -- on the real polynomials: `S` is the derivative, `T` the multiplication by `X`
    (∃ S T : ℝ[X] →ₗ[ℝ] ℝ[X], (∀ p, S p = derivative p) ∧ (∀ p, T p = X * p) ∧
      ∀ p, S (T p) - T (S p) = p) := by
  constructor
  · rintro n hn ⟨S, T, h⟩
    have ht := congrArg Matrix.trace h
    rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self, Matrix.trace_one, Fintype.card_fin] at ht
    have : n = 0 := by exact_mod_cast ht.symm
    omega
  · refine ⟨derivative, LinearMap.mulLeft ℝ X, fun _ => rfl, fun _ => rfl, fun p => ?_⟩
    simp

end Arche.Developments.SameFactor.Claim5
