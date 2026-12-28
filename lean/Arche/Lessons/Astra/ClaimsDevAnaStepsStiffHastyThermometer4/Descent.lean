import Arche.Lessons.Astra.ClaimsDevAnaStepsStiffHastyThermometer1.Gradient
namespace Arche.Lessons.Astra.ClaimsDevAnaStepsStiffHastyThermometer4.Descent
open Set
noncomputable section
open scoped Gradient RealInnerProductSpace
open Arche.Lessons.Astra.ClaimsDevAnaStepsStiffHastyThermometer1.Gradient

/-- The supporting plane at the arrival point bounds the drop for any implicit step. -/
theorem certificate {n : ℕ} (U : Space n → ℝ) (hd : Differentiable ℝ U)
    (hc : ConvexOn ℝ univ U) (x z : Space n) (h : ℝ) (hh : 0 < h)
    (step : x = z - h • ∇ U x) :
    U x + h * ‖∇ U x‖ ^ 2 ≤ U z ∧ U x ≤ U z := by
  have displacement : z - x = h • ∇ U x := by
    exact sub_eq_iff_eq_add.mpr (by rw [add_comm]; exact (eq_sub_iff_add_eq.mp step).symm)
  have bound := tangent hd hc x z
  rw [displacement, real_inner_smul_right, real_inner_self_eq_norm_sq] at bound
  exact ⟨bound, (le_add_of_nonneg_right (mul_nonneg hh.le (sq_nonneg _))).trans bound⟩

end
end Arche.Lessons.Astra.ClaimsDevAnaStepsStiffHastyThermometer4.Descent
