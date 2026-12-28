import Arche.Lessons.Astra.ClaimsTwoEnds1.Jacobi
import Arche.Lessons.Astra.ClaimsTwoEnds1.Compliance

set_option autoImplicit false
namespace Arche.Lessons.Astra.ClaimsTwoEnds1.Trace
noncomputable section

open Set Filter Topology MeasureTheory Jacobi
open Compliance (u g)
variable {p w f : ℝ → ℝ} {s : ℝ} {L : ℕ → ℝ} {v dv : ℕ → ℝ → ℝ}

def G (p : ℝ → ℝ) (s x : ℝ) := min (u p x) (u p s) - u p x * (u p s / u p 1)

lemma rope (r : Rope p w) : Compliance.Rope p := ⟨r.cp,r.pp⟩

#check LipschitzOnWith.min
#check LipschitzOnWith.const_mul
#check LipschitzOnWith.mul_const
#check LipschitzOnWith.sub
#check lipschitzOnWith_const
#check AbsolutelyContinuousOnInterval.integral_deriv_eq_sub
#check AbsolutelyContinuousOnInterval.mono
#check intervalIntegral.integral_finsetSum
#check intervalIntegral.integral_finset_sum
#check intervalIntegral.tendsto_integral_filter_of_dominated_convergence
#check Metric.tendstoUniformlyOn_iff
#check summable_of_sum_range_le
#check Tones.shape
#check every_shape
#check residual_orth
#check energy_residual
#check Fin.sum_univ_eq_sum_range
#check TendstoUniformlyOn.tendsto_at

end
end Arche.Lessons.Astra.ClaimsTwoEnds1.Trace
