import Mathlib

open Real

namespace Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged1.Moments

noncomputable section

/-- Labels 0, 1, 2 mean down, rest, up. A word describes a walk by successive
partial sums starting at zero. -/
def step (s : Fin 3) : ℤ := (s.val : ℤ) - 1

def weight (d h : ℝ) (s : Fin 3) : ℝ := if step s = 0 then d else -h

/-- For each fixed tail the up and down steps cancel one another's sine terms. -/
private theorem one_more (d h c u : ℝ) (k : ℤ) :
    (∑ s : Fin 3, weight d h s * c * cos (((step s + k : ℤ) : ℝ) * u)) =
      c * cos (k * u) * (d - 2 * h * cos u) := by
  rw [Fin.sum_univ_three]
  norm_num [weight, step, add_mul, cos_add]
  ring

/-- Expand the real part before averaging, since the interval is a half-period. -/
private theorem expansion (d h u : ℝ) (m : ℕ) :
    (d - 2 * h * cos u) ^ m =
      ∑ w : Fin m → Fin 3, (∏ i, weight d h (w i)) * cos ((∑ i, step (w i) : ℤ) * u) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih, Finset.sum_mul,
      ← (Fin.consEquiv (fun _ : Fin (m + 1) => Fin 3)).sum_comp,
      Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← one_more]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.sum_univ_succ,
      Fin.cons_zero, Fin.cons_succ]

/-- Each cosine of nonzero integer frequency has zero integral over this half-period. -/
private theorem cos_mode {k : ℤ} (hk : k ≠ 0) :
    (∫ u in (0 : ℝ)..π, cos (k * u)) = 0 := by
  rw [intervalIntegral.integral_comp_mul_left cos (Int.cast_ne_zero.mpr hk), integral_cos,
    sin_int_mul_pi, mul_zero, sin_zero, sub_zero, smul_zero]

/-- The final displacement is the sum of the steps. Selecting displacement zero
counts precisely the closed walks, including the empty walk when `m = 0`. -/
theorem closed_walks (d h : ℝ) (m : ℕ) :
    (∑ w : Fin m → Fin 3 with ∑ i, step (w i) = 0, ∏ i, weight d h (w i)) =
      (∫ u in (0 : ℝ)..π, (d - 2 * h * cos u) ^ m) / π := by
  rw [eq_div_iff pi_ne_zero, Finset.sum_filter, Finset.sum_mul]
  simp_rw [expansion]
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun w _ => ?_
    rw [intervalIntegral.integral_const_mul]
    by_cases hw : ∑ i, step (w i) = 0
    · simp [hw]
    · rw [ite_eq_right hw, zero_mul, cos_mode hw, mul_zero]
  · intro w _
    exact Continuous.intervalIntegrable (by fun_prop) _ _

end

end Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged1.Moments
