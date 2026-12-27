import Mathlib

open MeasureTheory Filter Metric Real
open scoped Topology

namespace Arche.Lessons.Astra.ClaimsDevAnaSpreadSettleFourPlates1.Average

/-- Inclusion of discs bounds the two averages by the ratio of their areas. -/
theorem certificate (u : EuclideanSpace ℝ (Fin 2) → ℝ) (hc : Continuous u)
    (hn : ∀ x, 0 ≤ u x)
    (hav : ∀ x R, 0 < R → u x = ⨍ z in ball x R, u z) :
    ∀ x y, u x = u y := by
  have area (x) (R : ℝ) (hR : 0 < R) :
      (∫ z in ball x R, u z) = R ^ 2 * π * u x := by
    rw [← measure_smul_setAverage u measure_ball_lt_top.ne, ← hav x R hR,
      smul_eq_mul, measureReal_def, EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal hR.le, ENNReal.toReal_ofReal pi_pos.le]
  have bound (x y) : u x ≤ u y := by
    have lim : Tendsto (fun R : ℝ => (1 + dist x y / R) ^ 2 * u y) atTop (𝓝 (u y)) := by
      have h : Tendsto (fun R : ℝ => dist x y / R) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      simpa using (((h.const_add 1).pow 2).mul_const (u y))
    refine ge_of_tendsto lim ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    have sub : ball x R ⊆ ball y (R + dist x y) := by
      intro z hz
      exact mem_ball.mpr ((dist_triangle z x y).trans_lt
        (add_lt_add_of_lt_of_le (mem_ball.mp hz) le_rfl))
    have hi : IntegrableOn u (ball y (R + dist x y)) :=
      (hc.continuousOn.integrableOn_compact (isCompact_closedBall y _)).mono_set
        ball_subset_closedBall
    have c := setIntegral_mono_set hi (Eventually.of_forall hn) (Eventually.of_forall fun _ h => sub h)
    rw [area x R hR, area y _ (by positivity)] at c
    change u x ≤ (1 + dist x y / R) ^ 2 * u y
    apply le_of_mul_le_mul_left _ (show 0 < R ^ 2 * π by positivity)
    exact c.trans_eq (by field_simp; ring)
  exact fun x y => le_antisymm (bound x y) (bound y x)

end Arche.Lessons.Astra.ClaimsDevAnaSpreadSettleFourPlates1.Average
