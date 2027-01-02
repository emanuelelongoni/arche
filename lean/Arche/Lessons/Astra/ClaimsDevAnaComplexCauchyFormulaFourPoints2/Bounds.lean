import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaComplexCauchyFormulaFourPoints2.Bounds

theorem bound_the_derivatives {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (h : ∀ z : ℂ, ‖z‖ = 2 → ‖f z‖ ≤ 6) :
    ‖deriv f 0‖ ≤ 3 ∧ ‖iteratedDeriv 2 f 0‖ ≤ 3 := by
  have hc : ∀ z ∈ Metric.sphere (0:ℂ) 2, ‖f z‖ ≤ 6 := by simpa [Metric.mem_sphere] using h
  have e := fun k => Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k
    (by norm_num : (0:ℝ) < 2) (hf.diffContOnCl) hc
  constructor
  · simpa [show (6:ℝ) / 2 = 3 by norm_num] using e 1
  · convert e 2 using 1
    norm_num [Nat.factorial]

end Arche.Lessons.Astra.ClaimsDevAnaComplexCauchyFormulaFourPoints2.Bounds
