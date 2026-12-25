import Arche.Lessons.First.W5Linearise.Squares

set_option autoImplicit false

/-!
Certificate for the claim `m4` of `dev.ana.linearise.symmetric.four-corners`, stated in the margin note
on `f(A) = A²` and in the last part of the problem "The diagonal knows everything".

The square matrices with any norm are a real normed space `E` with a linear bijection `e` onto the
matrices: every norm arises in this way, and nothing is assumed about products.
-/

namespace Arche.Developments.FourCorners.Claim4

open Matrix Arche.Lessons.First.W5Linearise

/-- The claim `m4`. -/
theorem certificate :
    -- the derivatives, for every norm on the matrices
    (∀ (n : ℕ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      (e : E ≃ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ),
      ∃ (Df : E → E →L[ℝ] E) (B : E → E →L[ℝ] E →L[ℝ] E),
        (∀ A, HasFDerivAt (fun X => e.symm (e X * e X)) (Df A) A) ∧
        (∀ A K, e (Df A K) = e A * e K + e K * e A) ∧
        (∀ A, HasFDerivAt Df (B A) A) ∧
        ∀ A H K, e (B A H K) = e H * e K + e K * e H) ∧
    -- the sum over the four corners, without any limit
    (∀ (n : ℕ) (A H K : Matrix (Fin n) (Fin n) ℝ),
      (A + H + K) ^ 2 - (A + H) ^ 2 - (A + K) ^ 2 + A ^ 2 = H * K + K * H) := by
  refine ⟨fun n E _ _ e => ?_, fun n A H K => ?_⟩
  · have : FiniteDimensional ℝ E := Module.Finite.equiv e.symm
    refine ⟨Squares.D e, fun _ => Squares.P e + (Squares.P e).flip, Squares.hasFDerivAt_f e,
      Squares.D_apply e, fun A => ?_, fun A H K => ?_⟩
    · exact (Squares.P e + (Squares.P e).flip).hasFDerivAt
    · change e (Squares.P e H K + Squares.P e K H) = _
      rw [map_add, Squares.P_apply, Squares.P_apply]
  · noncomm_ring

end Arche.Developments.FourCorners.Claim4
