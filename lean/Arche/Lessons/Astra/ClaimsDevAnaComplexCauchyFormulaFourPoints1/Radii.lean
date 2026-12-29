import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaComplexCauchyFormulaFourPoints1.Radii

open Metric Complex
open scoped ENNReal NNReal

noncomputable def f (z : ℂ) : ℂ := 1 / (1 + z^2)

private lemma radiusAt (a : ℂ) (R : ℝ) (hr : 0 < R)
    (hi : dist I a = R) (hn : dist (-I) a = R) :
    ∃ p : FormalMultilinearSeries ℂ ℂ ℂ,
      HasFPowerSeriesOnBall f p a (ENNReal.ofReal R) ∧ p.radius = ENNReal.ofReal R := by
  have nz (z : ℂ) (hz : dist z a < R) : 1 + z^2 ≠ 0 := by
    intro h
    have e : z^2 = I^2 := by rw [I_sq]; linear_combination h
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with rfl | rfl
    · exact hz.ne hi
    · exact hz.ne hn
  have hd : DifferentiableOn ℂ f (ball a R) := by
    intro z hz
    unfold f
    exact (differentiableWithinAt_const (1 : ℂ)).div
      (differentiableWithinAt_const (1 : ℂ) |>.add (differentiableWithinAt_id.pow 2)) (nz z hz)
  obtain ⟨p,r,hp⟩ := hd.analyticAt (ball_mem_nhds a hr)
  have extend (s : ℝ≥0) (hs : 0 < s) (hlt : (s:ℝ≥0∞) < ENNReal.ofReal R) :
      HasFPowerSeriesOnBall f p a s := by
    rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff hr] at hlt
    exact hp.exchange_radius ((hd.mono (closedBall_subset_ball hlt)).hasFPowerSeriesOnBall hs)
  have full : HasFPowerSeriesOnBall f p a (ENNReal.ofReal R) := by
    refine ⟨ENNReal.le_of_forall_pos_nnreal_lt (fun s hs hlt => (extend s hs hlt).r_le),
      ENNReal.ofReal_pos.mpr hr, ?_⟩
    intro y hy
    obtain ⟨s,hys,hs⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp (mem_eball.mp hy)
    exact (extend s (ENNReal.coe_pos.mp (bot_le.trans_lt hys)) hs).hasSum hys
  refine ⟨p,full,le_antisymm ?_ full.r_le⟩
  -- A larger convergence disc would extend (1+z²) times the sum continuously
  -- to the pole i, where this product would have to be both one and zero.
  by_contra! h
  have hc : ContinuousOn (fun z : ℂ => p.sum (z-a)) (closedBall a R) := by
    apply (p.hasFPowerSeriesOnBall (lt_trans full.r_pos h)).continuousOn.comp
      (continuous_id.sub continuous_const).continuousOn
    intro z hz
    change z - a ∈ eball (0 : ℂ) p.radius
    rw [mem_eball, edist_dist, dist_zero_right, ← dist_eq_norm]
    exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (mem_closedBall.mp hz)) h
  have eq : Set.EqOn (fun z : ℂ => (1+z^2)*p.sum (z-a)) (fun _ => 1) (ball a R) := by
    intro z hz
    have hy : z-a ∈ eball (0 : ℂ) (ENNReal.ofReal R) := by
      rwa [mem_eball, edist_dist, dist_zero_right, ← dist_eq_norm,
        ENNReal.ofReal_lt_ofReal_iff hr]
    change (1+z^2)*p.sum (z-a) = 1
    rw [← full.sum hy, add_sub_cancel, f, mul_one_div, div_self (nz z hz)]
  have he := eq.of_subset_closure ((continuous_const.add
    (continuous_id.pow 2)).continuousOn.mul hc) continuousOn_const ball_subset_closedBall
    (closure_ball a hr.ne').ge (mem_closedBall.mpr hi.le)
  simp [I_sq] at he

theorem certificate :
    (∃ p : FormalMultilinearSeries ℂ ℂ ℂ, HasFPowerSeriesOnBall f p 0 1 ∧ p.radius = 1) ∧
    (∃ p : FormalMultilinearSeries ℂ ℂ ℂ, HasFPowerSeriesOnBall f p 1 (ENNReal.ofReal √2) ∧
      p.radius = ENNReal.ofReal √2) := by
  constructor
  · simpa using radiusAt 0 1 one_pos (by simp) (by simp)
  · apply radiusAt 1 √2 (by positivity)
    all_goals rw [dist_eq_norm, Complex.norm_def, normSq_apply]; norm_num

end Arche.Lessons.Astra.ClaimsDevAnaComplexCauchyFormulaFourPoints1.Radii
