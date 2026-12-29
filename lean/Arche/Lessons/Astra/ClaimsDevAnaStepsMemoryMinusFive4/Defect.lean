import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaStepsMemoryMinusFive4.Defect

open Filter Topology Real

/-- After expanding the quadratic at the fourth Taylor polynomial of exp, only
the constant term of the divided polynomial survives. -/
theorem defect : Tendsto (fun h : ℝ =>
    (Real.exp h ^ 2 + (4 - 4*h)*Real.exp h - (5+2*h)) / h^4) (𝓝[≠] 0) (𝓝 (1/6)) := by
  let P (h : ℝ) := 1 + h + h^2/2 + h^3/6 + h^4/24
  let Q (h : ℝ) := 1/6 + h/12 + 5*h^2/72 + h^3/72 + h^4/576
  have rem : Tendsto (fun h => (exp h - P h)/h^4) (𝓝 (0:ℝ)) (𝓝 0) := by
    simpa [P,Finset.sum_range_succ,Nat.factorial] using
      (Real.exp_sub_sum_range_succ_isLittleO_pow 4).tendsto_div_nhds_zero
  have c : Continuous (fun h => exp h + P h + (4-4*h)) := by unfold P; fun_prop
  have q : Continuous Q := by unfold Q; fun_prop
  have r := (rem.mul (c.tendsto 0)).add (q.tendsto 0)
  rw [zero_mul,zero_add,show Q 0 = 1/6 by norm_num [Q]] at r
  refine (tendsto_nhdsWithin_of_tendsto_nhds r).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hn : h ≠ 0 := hh
  dsimp only [P,Q]
  field_simp
  ring

end Arche.Lessons.Astra.ClaimsDevAnaStepsMemoryMinusFive4.Defect
