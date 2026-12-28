import Mathlib

set_option autoImplicit false
namespace Arche.Lessons.Astra.ClaimsDevAnaGridHeatFortyStepsSaved1.Steps
noncomputable section

/-- A step count must be positive for the time increment to be defined. -/
theorem least :
    IsLeast {n : ℕ | 0 < n ∧ (1/10 : ℝ)/n ≤ (1/100 : ℝ)^2/2} 2000 := by
  refine ⟨by norm_num, ?_⟩
  rintro n ⟨hn,h⟩
  rw [div_le_iff₀ (by positivity : 0 < (n : ℝ))] at h
  have : (2000 : ℝ) ≤ n := by linarith
  exact_mod_cast this

end
end Arche.Lessons.Astra.ClaimsDevAnaGridHeatFortyStepsSaved1.Steps
