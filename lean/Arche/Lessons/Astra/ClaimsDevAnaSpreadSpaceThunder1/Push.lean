import Mathlib

open MeasureTheory Set Real

namespace Arche.Lessons.Astra.ClaimsDevAnaSpreadSpaceThunder1.Push

noncomputable def u (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ x in Icc (3 - t) (3 + t), (Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)) x

/-- The integral is half the length of the overlap, including at either arrival time. -/
theorem line (t : ℝ) :
    (0 ≤ t → t ≤ 2 → u t = 0) ∧
    (2 ≤ t → t ≤ 4 → u t = (t - 2) / 2) ∧
    (4 ≤ t → u t = 1) := by
  have overlap (ht : 0 ≤ t) : u t = 1 / 2 * max (1 - max (3 - t) (-1)) 0 := by
    unfold u
    rw [setIntegral_indicator measurableSet_Icc, Icc_inter_Icc, setIntegral_const,
      smul_eq_mul, mul_one, volume_real_Icc,
      inf_eq_right.mpr (by linarith : 1 ≤ 3 + t)]
  refine ⟨?_, ?_, ?_⟩
  · intro h k
    rw [overlap h, max_eq_left (show -1 ≤ 3 - t by linarith),
      max_eq_right (by linarith), mul_zero]
  · intro h k
    rw [overlap (by linarith), max_eq_left (show -1 ≤ 3 - t by linarith),
      max_eq_left (by linarith)]
    ring
  · intro h
    rw [overlap (by linarith), max_eq_right (show 3 - t ≤ -1 by linarith)]
    norm_num

/-- The total over the expanding spherical shell. -/
theorem shell (t : ℝ) (ht : 2 < t) :
    (∫ r in Icc (t - 1) (t + 1), 4 * π * r ^ 2 * (1 - (t - r) ^ 2) / (4 * r)) =
      4 * π * t / 3 := by
  let F (r : ℝ) := π * ((1 - t ^ 2) * r ^ 2 / 2 + 2 * t * r ^ 3 / 3 - r ^ 4 / 4)
  have hl : t - 1 ≤ t + 1 := by linarith
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hl]
  refine (intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) ?_ ?_).trans ?_
  · intro r hr
    rw [uIcc_of_le hl] at hr
    have h : 0 < r := by linarith [hr.1]
    have D := hasDerivAt_id' r
    convert (((((D.pow 2).const_mul (1 - t ^ 2)).div_const 2).add
      (((D.pow 3).const_mul (2 * t)).div_const 3)).sub
      ((D.pow 4).div_const 4)).const_mul π using 1
    field_simp
    ring
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hl]
    refine ContinuousOn.div (f := fun r : ℝ => 4 * π * r ^ 2 * (1 - (t - r) ^ 2))
      (g := fun r : ℝ => 4 * r) (by fun_prop) (by fun_prop) ?_
    intro r hr
    have : 0 < r := by linarith [hr.1]
    positivity
  · unfold F
    ring

end Arche.Lessons.Astra.ClaimsDevAnaSpreadSpaceThunder1.Push
