import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevProbStatisticsRaoBlackwellLargestTicket1.Score
open Finset Topology
theorem information {X : Type*} [Fintype X] (p : ℝ → X → ℝ) (S : X → ℝ) (t : ℝ)
    (hp : ∀ i, 0 < p t i) (hd : ∀ i, DifferentiableAt ℝ (fun u => p u i) t)
    (hn : ∀ᶠ u in 𝓝 t, ∑ i, p u i = 1)
    (hm : ∀ᶠ u in 𝓝 t, ∑ i, S i * p u i = u) :
    1 ≤ (∑ i, (S i-t)^2 * p t i) * ∑ i, (deriv (fun u => p u i) t)^2 / p t i := by
  let d := fun i => deriv (fun u => p u i) t
  have zero : ∑ i, d i = 0 := by
    have h : HasDerivAt (fun u => ∑ i, p u i) (∑ i, d i) t :=
      HasDerivAt.fun_sum fun i _ => (hd i).hasDerivAt
    exact (h.congr_of_eventuallyEq (show (fun _ => (1:ℝ)) =ᶠ[𝓝 t] _ from hn.mono fun _ h => h.symm)).unique (hasDerivAt_const t (1:ℝ))
  have one : ∑ i, S i * d i = 1 := by
    have h : HasDerivAt (fun u => ∑ i, S i * p u i) (∑ i, S i * d i) t :=
      HasDerivAt.fun_sum fun i _ => (hd i).hasDerivAt.const_mul _
    exact (h.congr_of_eventuallyEq (show (fun u => u) =ᶠ[𝓝 t] _ from hm.mono fun _ h => h.symm)).unique (hasDerivAt_id' t)
  let f := fun i => (S i-t) * Real.sqrt (p t i)
  let g := fun i => d i / Real.sqrt (p t i)
  have prod (i) : f i * g i = S i*d i - t*d i := by
    have h := Real.sqrt_pos.mpr (hp i)
    unfold f g
    field_simp
  have b := sum_mul_sq_le_sq_mul_sq univ f g
  simp_rw [prod,sum_sub_distrib,← mul_sum,one,zero,mul_zero,sub_zero,one_pow] at b
  simpa only [f,g,mul_pow,div_pow,Real.sq_sqrt (hp _).le,d] using b

end Arche.Lessons.Astra.ClaimsDevProbStatisticsRaoBlackwellLargestTicket1.Score

