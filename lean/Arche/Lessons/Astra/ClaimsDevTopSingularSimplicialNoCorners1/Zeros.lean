import Mathlib
open Filter Topology
namespace Arche.Lessons.Astra.ClaimsDevTopSingularSimplicialNoCorners1.Zeros
open Real
noncomputable def f (x : ℝ) := x * sin (1/x)
theorem certificate : f 0 = 0 ∧ ContinuousOn f (Set.Icc 0 1) ∧
    Set.Infinite {x ∈ Set.Icc (0:ℝ) 1 | f x = 0} := by
  have h0 : f 0 = 0 := by simp [f]
  refine ⟨h0,?_,?_⟩
  · intro x _
    apply ContinuousAt.continuousWithinAt
    by_cases h : x = 0
    · subst x
      rw [ContinuousAt,h0,tendsto_zero_iff_abs_tendsto_zero]
      refine squeeze_zero (fun t => abs_nonneg _) (fun t => ?_)
        (show Tendsto (fun x : ℝ => |x|) (𝓝 0) (𝓝 0) by simpa using
          (continuous_id.abs.tendsto (0:ℝ)))
      change |t * sin (1/t)| ≤ |t|
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)
    unfold f
    fun_prop
  · let a (n : ℕ) := 1 / ((↑(n+1 : ℕ) : ℝ) * π)
    have hi : Function.Injective a := by
      intro m n e
      simp [a,one_div,pi_ne_zero] at e
      exact e
    apply (Set.infinite_range_of_injective hi).mono
    rintro _ ⟨n,rfl⟩
    have h : 1 ≤ (↑(n+1 : ℕ) : ℝ) * π :=
      one_le_mul_of_one_le_of_one_le (by norm_cast;omega) (by linarith [pi_gt_three])
    refine ⟨⟨by unfold a; positivity,div_le_self (by norm_num) h⟩,?_⟩
    simp only [f,a,one_div,inv_inv,sin_nat_mul_pi,mul_zero]
end Arche.Lessons.Astra.ClaimsDevTopSingularSimplicialNoCorners1.Zeros
