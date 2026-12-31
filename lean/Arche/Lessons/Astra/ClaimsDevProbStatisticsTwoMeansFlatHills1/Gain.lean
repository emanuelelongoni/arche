import Mathlib

/-! A direct bound on the integral of the gain in dimension three. -/

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevProbStatisticsTwoMeansFlatHills1.Gain

open MeasureTheory ProbabilityTheory Set Metric Filter
open scoped Topology ENNReal
open Arche.Lessons.Astra.ClaimsDevProbStatisticsTwoMeansFlatHills1

abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- The observation is t + z with three independent standard normal errors. -/
def risk (rule : Space → Space) (t : Space) : ℝ :=
  ∫ z, ‖rule (t + z) - t‖ ^ 2 ∂stdGaussian Space

def gain (rule : Space → Space) (t : Space) := 3 - risk rule t

def NeverWorse (rule : Space → Space) : Prop :=
  ∀ t, Integrable (fun z => ‖rule (t + z) - t‖ ^ 2) (stdGaussian Space) ∧ risk rule t ≤ 3

/-- The nonnegative risk already bounds the gain by 3. Multiplication by the
volume of a unit ball gives 4π, which is enough here. -/
theorem bound {rule : Space → Space} (hr : Measurable rule) (hw : NeverWorse rule)
    (S : Set Space) (hvol : volume S = ENNReal.ofReal (Real.pi * 4 / 3)) :
    IntegrableOn (gain rule) S ∧ (∫ t in S, gain rule t) ≤ 4 * Real.pi ∧
      (∫ t in S, gain rule t) ≤ 16 * Real.pi := by
  have hm : StronglyMeasurable (risk rule) := by
    have hh : Measurable (fun p : Space × Space => ‖rule (p.1 + p.2) - p.1‖ ^ 2) := by fun_prop
    exact hh.stronglyMeasurable.integral_prod_right' (ν := stdGaussian Space)
  have hg : StronglyMeasurable (gain rule) := stronglyMeasurable_const.sub hm
  have upper (t : Space) : gain rule t ≤ 3 :=
    sub_le_self _ (integral_nonneg (fun _ => sq_nonneg _))
  have hc : IntegrableOn (fun _ => (3 : ℝ)) S :=
    integrableOn_const (by rw [hvol]; exact ENNReal.ofReal_ne_top)
  have hi : IntegrableOn (gain rule) S := by
    apply Integrable.mono' hc hg.aestronglyMeasurable
    exact .of_forall fun t => by
      rw [Real.norm_of_nonneg (show 0 ≤ gain rule t from sub_nonneg.mpr (hw t).2)]
      exact upper t
  have h : (∫ t in S, gain rule t) ≤ 4 * Real.pi := by
    refine (integral_mono hi hc upper).trans_eq ?_
    rw [setIntegral_const, smul_eq_mul, Measure.real, hvol, ENNReal.toReal_ofReal (by positivity)]
    ring
  exact ⟨hi,h,by linarith [Real.pi_pos]⟩

/-- mathematics.yaml, m4. Both conventions for the unit ball are covered. -/
theorem certificate (rule : Space → Space) (hr : Measurable rule) (hw : NeverWorse rule)
    (a : Space) :
    (IntegrableOn (gain rule) (ball a 1) ∧
      (∫ t in ball a 1, gain rule t) ≤ 4 * Real.pi ∧
      (∫ t in ball a 1, gain rule t) ≤ 16 * Real.pi) ∧
    (IntegrableOn (gain rule) (closedBall a 1) ∧
      (∫ t in closedBall a 1, gain rule t) ≤ 4 * Real.pi ∧
      (∫ t in closedBall a 1, gain rule t) ≤ 16 * Real.pi) :=
  ⟨bound hr hw _ (by simp [EuclideanSpace.volume_ball_fin_three]),
    bound hr hw _ (by simp [EuclideanSpace.volume_closedBall_fin_three])⟩

end Arche.Lessons.Astra.ClaimsDevProbStatisticsTwoMeansFlatHills1.Gain
