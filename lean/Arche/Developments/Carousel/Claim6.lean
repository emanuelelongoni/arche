import Arche.Lessons.First.W5Operators.FalseExponential

set_option autoImplicit false

/-!
Certificate for the claim `m6` of `dev.ana.operators.exponential.carousel`, stated in the section
"First the one, then the other".

`NormedSpace.exp` is Mathlib's exponential, the sum of the series `∑ Aᵏ/k!`. The two products are
calculated in the certificate of `ana.operators.false-exponential.witness`.
-/

namespace Arche.Developments.Carousel.Claim6

open scoped Nat
open Arche.Lessons.First.W5Operators
open Arche.Lessons.First.W5Operators.FalseExponential

/-- A matrix commutes with its exponential. -/
theorem mul_exp (C : Mat) : C * NormedSpace.exp C = NormedSpace.exp C * C := by
  refine EquivLike.injective toMap ?_
  rw [map_mul, map_mul, exp_toMap]
  exact Exponential.mul_exp_comm _ _ (Commute.refl _)

/-- The claim `m6`. -/
theorem certificate :
    A = !![0, 1; 0, 0] ∧ B = !![0, 0; 1, 0] ∧
    -- the exponential is the sum of the series
    (∀ C : Mat, NormedSpace.exp C = ∑' k : ℕ, ((k ! : ℝ)⁻¹) • C ^ k) ∧
    -- the squares are `0`, so the series stop
    A ^ 2 = 0 ∧ B ^ 2 = 0 ∧ NormedSpace.exp A = 1 + A ∧ NormedSpace.exp B = 1 + B ∧
    -- the two products
    NormedSpace.exp A * NormedSpace.exp B = !![2, 1; 1, 1] ∧
    NormedSpace.exp B * NormedSpace.exp A = !![1, 1; 1, 2] ∧
    NormedSpace.exp A * NormedSpace.exp B ≠ NormedSpace.exp B * NormedSpace.exp A ∧
    -- `e^(A+B)` is neither of them
    NormedSpace.exp (A + B) ≠ NormedSpace.exp A * NormedSpace.exp B ∧
    NormedSpace.exp (A + B) ≠ NormedSpace.exp B * NormedSpace.exp A ∧
    -- so the statement of the block is false
    ¬ ∀ C D : Mat, NormedSpace.exp (C + D) = NormedSpace.exp C * NormedSpace.exp D := by
  refine ⟨rfl, rfl, exp_series, A_sq, B_sq, exp_A, exp_B, exp_A_mul_exp_B, exp_B_mul_exp_A,
    fun h => ?_, fun h => ?_, fun h => ?_, witness⟩
  · rw [exp_A_mul_exp_B, exp_B_mul_exp_A] at h
    have := congrFun (congrFun h 0) 0
    norm_num at this
  -- `A + B` exchanges the two coordinates and commutes with `e^(A+B)`, but with neither product
  · have c := mul_exp (A + B)
    rw [h, exp_A_mul_exp_B] at c
    have := congrFun (congrFun c 0) 1
    norm_num [A, B, Matrix.mul_apply, Fin.sum_univ_two] at this
  · have c := mul_exp (A + B)
    rw [h, exp_B_mul_exp_A] at c
    have := congrFun (congrFun c 0) 1
    norm_num [A, B, Matrix.mul_apply, Fin.sum_univ_two] at this

end Arche.Developments.Carousel.Claim6
