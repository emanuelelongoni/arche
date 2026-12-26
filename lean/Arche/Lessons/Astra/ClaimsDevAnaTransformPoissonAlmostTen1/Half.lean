import Mathlib


namespace Arche.Lessons.Astra.ClaimsDevAnaTransformPoissonAlmostTen1.Half

open Filter Real

theorem certificate :
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc (-(N:ℤ)) N, |sinc (π*(1/2-n))|) atTop atTop := by
  let F := fun n : ℤ => |sinc (π*(1/2-n))|
  have bound (i : ℕ) : 1 / ((i:ℝ)+1) ≤ π * F (-i) := by
    have h : 0 < (1/2:ℝ) + i := by positivity
    have e : π * (1/2 + (i:ℝ)) = π/2 - ((-(i:ℤ)):ℝ) * π := by push_cast; ring
    simp only [F, Int.cast_neg,Int.cast_natCast,sub_neg_eq_add]
    rw [sinc_of_ne_zero (mul_pos pi_pos h).ne',abs_div,abs_of_pos (mul_pos pi_pos h),
      show |sin (π*(1/2+i))| = 1 by rw [e,sin_pi_div_two_sub,abs_cos_int_mul_pi],
      ← mul_div_assoc, mul_one, mul_comm π, ← div_div, div_self pi_ne_zero]
    exact one_div_le_one_div_of_le h (by linarith)
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [tendsto_atTop.1 tendsto_sum_range_one_div_nat_succ_atTop (π*b)] with N hN
  apply le_of_mul_le_mul_left _ pi_pos
  refine hN.trans ((Finset.sum_le_sum (fun i _ => bound i)).trans ?_)
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ pi_pos.le
  let e : ℕ ↪ ℤ := ⟨fun i => -i, by intro i j h; simpa using h⟩
  change (∑ i ∈ Finset.range N, F (e i)) ≤ ∑ n ∈ Finset.Icc (-(N:ℤ)) N, F n
  rw [← Finset.sum_map]
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun n _ _ => abs_nonneg _)
  intro x hx
  obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx
  rw [Finset.mem_range] at hi
  rw [Finset.mem_Icc]
  change -(N:ℤ) ≤ -(i:ℤ) ∧ -(i:ℤ) ≤ N
  omega

end Arche.Lessons.Astra.ClaimsDevAnaTransformPoissonAlmostTen1.Half
