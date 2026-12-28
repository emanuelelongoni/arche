import Arche.Lessons.Astra.ClaimsDevProbStatisticsSteinParadoxCatBridgeBook2.Shared

namespace Arche.Lessons.Astra.ClaimsDevProbStatisticsSteinParadoxCatBridgeBook2.Coordinate

open MeasureTheory Arche.Lessons.Statistics.SteinParadox Shared

theorem worse (hu : U 3 < 0.18) (hh : 3 * H 3 = 1 - U 3) :
    (∫ x, (x 0 - 3)^2 ∂μ 3) < ∫ x, (delta 1 x 0 - 3)^2 ∂μ 3 := by
  have hi : MemLp (fun x => h x 0) 2 (μ 3) := h_memLp one_pos (by decide) (axis 3) 0
  have hi2 := hi.integrable_sq
  have lo : 2*0.27 * H 3 - 0.27^2 ≤ ∫ x, (h x 0)^2 ∂μ 3 := by
    have le : (∫ x, 2*0.27*h x 0 - 0.27^2 ∂μ 3) ≤ ∫ x, (h x 0)^2 ∂μ 3 := by
      apply integral_mono _ hi2 (fun x => by dsimp; nlinarith [sq_nonneg (h x 0 - 0.27)])
      exact ((hi.integrable (by norm_num)).const_mul _).sub (integrable_const _)
    rw [integral_sub ((hi.integrable (by norm_num)).const_mul _) (integrable_const _),
      integral_const_mul,integral_const,probReal_univ,one_smul] at le
    exact le
  have md : Integrable (fun x => (x 0 - 3)^2) (μ 3) := (dev_memLp (axis 3) 1 0).integrable_sq
  have mc : Integrable (fun x => (x 0 - 3) * h x 0) (μ 3) ∧
      (∫ x, (x 0 - 3) * h x 0 ∂μ 3) = ∫ x, dh x 0 ∂μ 3 := by
    simpa [axis,μ] using mixed (σ := 1) one_pos (by decide) (axis 3) 0
  have mix : (∫ x, (x 0 - 3) * h x 0 ∂μ 3) =
      U 3 - 2 * ∫ x, (h x 0)^2 ∂μ 3 := by
    have eq (x : V) : dh x 0 = 1 / nsq x - 2 * (h x 0)^2 := by
      rw [dh,h,div_pow,mul_div_assoc]
    rw [mc.2]
    simp_rw [eq]
    rw [integral_sub (finite one_pos (by decide) (axis 3)) (hi2.const_mul _),integral_const_mul]
    rfl
  have sub (x : V) : (delta 1 x 0 - 3)^2 =
      ((x 0 - 3)^2 - 2 * ((x 0 - 3) * h x 0)) + (h x 0)^2 := by
    have he : delta 1 x 0 - 3 = (x 0 - 3) - h x 0 := by
      simpa [axis,show (3:ℝ) - 2 = 1 by norm_num] using delta_sub (θ := axis 3) (σ := 1) x 0
    rw [he]; ring
  have mid : Integrable (fun x => (x 0 - 3)^2 - 2 * ((x 0 - 3) * h x 0)) (μ 3) :=
    md.sub (mc.1.const_mul _)
  simp_rw [sub]
  rw [integral_add mid hi2, integral_sub md (mc.1.const_mul _), integral_const_mul, mix]
  linarith

end Arche.Lessons.Astra.ClaimsDevProbStatisticsSteinParadoxCatBridgeBook2.Coordinate
