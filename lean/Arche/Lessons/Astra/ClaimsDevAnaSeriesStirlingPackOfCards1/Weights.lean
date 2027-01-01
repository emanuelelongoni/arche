import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaSeriesStirlingPackOfCards1.Weights

def exactFor (c : ℝ) (f : ℝ → ℝ) : Prop :=
  c * f 0 + (1 - c) * f 1 = ∫ x in (0:ℝ)..1, f x

theorem weights (c : ℝ) :
    (∀ u v : ℝ, v ≠ 0 → (exactFor c (fun x => u + v*x) ↔ c = 1/2)) ∧
    (exactFor c (fun x => x^2) ↔ c = 2/3) ∧
    (exactFor c Real.sqrt ↔ c = 1/3) := by
  unfold exactFor
  refine ⟨?_, ?_, ?_⟩
  · intro u v hv
    rw [intervalIntegral.integral_add intervalIntegrable_const
      ((show Continuous (fun x : ℝ => v*x) by fun_prop).intervalIntegrable _ _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
    simp only [smul_eq_mul]
    constructor
    · intro h
      apply mul_right_cancel₀ hv
      linear_combination -h
    · rintro rfl
      ring
  · rw [integral_pow]
    norm_num
    constructor <;> intro h <;> linarith
  · simp only [Real.sqrt_eq_rpow]
    rw [integral_rpow (Or.inl (by norm_num : (-1:ℝ) < 1/2)), Real.one_rpow,
      Real.zero_rpow (by norm_num)]
    constructor <;> intro h <;> linarith

end Arche.Lessons.Astra.ClaimsDevAnaSeriesStirlingPackOfCards1.Weights
