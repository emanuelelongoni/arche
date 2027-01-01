import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevLinSpectralNormalRowAndColumn1.Turn

open Matrix Real

theorem certificate (a b c d θ : ℝ) :
    let T : Matrix (Fin 2) (Fin 2) ℝ := !![a, b; c, d]
    let R : Matrix (Fin 2) (Fin 2) ℝ := !![cos θ, -sin θ; sin θ, cos θ]
    (Rᵀ * T * R) 0 1 - (Rᵀ * T * R) 1 0 = b - c := by
  dsimp only
  simp [Matrix.mul_apply, Fin.sum_univ_two]
  linear_combination (b-c) * Real.sin_sq_add_cos_sq θ

end Arche.Lessons.Astra.ClaimsDevLinSpectralNormalRowAndColumn1.Turn
