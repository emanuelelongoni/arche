import Mathlib
import Arche.Lessons.Hyperbolic.Area
import Arche.Lessons.Hyperbolic.Circles

noncomputable section
namespace Arche.Lessons.Hyperbolic.Thin
open Real UpperHalfPlane MeasureTheory Set

open Area

lemma triangle_bound {T : Set ℍ} {α β γ : ℝ} (h : Triangle T α β γ) :
    volume T ≤ ENNReal.ofReal π := by
  rw [defect h]
  apply ENNReal.ofReal_le_ofReal
  cases h with
  | ideal g ha hb hs => linarith
  | @finite g a b w v arcs =>
    have hδ : θ v b ≤ θ v a :=
      antitone_arccos (div_le_div_of_nonneg_right (by linarith [arcs.width]) v.im_pos.le)
    have hA : θ w a ≤ π := arccos_le_pi _
    have hC : 0 ≤ θ w b := arccos_nonneg _
    linarith

/-- x.geo.hyperbolic.thin.solution. A metric disc has nonnegative radius. -/
theorem thin {T : Set ℍ} {α β γ : ℝ} (h : Triangle T α β γ)
    (w : ℍ) {r : ℝ} (hr : 0 ≤ r) (sub : Metric.closedBall w r ⊆ T) :
    cosh r ≤ 3/2 := by
  have cmp := (measure_mono sub).trans (triangle_bound h)
  rw [Circles.disc w hr] at cmp
  have area := (ENNReal.ofReal_le_ofReal_iff pi_pos.le).mp cmp
  have unit : 2*(cosh r-1) ≤ 1 := by
    apply le_of_mul_le_mul_left _ pi_pos
    linarith
  linarith

/-- x.geo.hyperbolic.thin.solution. Without the radius convention the literal implication fails. -/
theorem negative (w : ℍ) (T : Set ℍ) :
    ∃ r : ℝ, Metric.closedBall w r ⊆ T ∧ 3/2 < cosh r := by
  have p := arcosh_pos (show (1:ℝ) < 2 by norm_num)
  refine ⟨-arcosh 2,?_,?_⟩
  · rw [Metric.closedBall_eq_empty.mpr (neg_neg_of_pos p)]
    exact empty_subset _
  · rw [cosh_neg,cosh_arcosh (by norm_num : (1:ℝ) ≤ 2)]
    norm_num

end Arche.Lessons.Hyperbolic.Thin
