import Arche.Lessons.Astra.ClaimsDevAnaSphereOneFactorHalfAGlobe2.Shared

/-! Height means by true area of the two northern caps. -/

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaSphereOneFactorHalfAGlobe2.Height

open MeasureTheory Set Metric Filter
open scoped RealInnerProductSpace Topology ENNReal

set_option maxHeartbeats 600000

open Arche.Lessons.Astra.ClaimsDevAnaSphereOneFactorHalfAGlobe2.Shared


lemma mean {c : ℝ} (hc : -1 ≤ c) (hd : c < 1) : avg north c Z = (1+c)/2 := by
  have hz : Z = height north := funext fun x => (height_axis 2 x).symm
  have hn := Real.pi_ne_zero
  have he := (sub_pos.mpr hd).ne'
  rw [avg, hz, area north hc hd.le, slice north hc hd.le (fun t => t) continuous_id',
    integral_id]
  field_simp
  ring

theorem average_height : avg north 0 Z = 1/2 ∧ avg north (1/2) Z = 3/4 := by
  rw [mean (by norm_num) (by norm_num), mean (by norm_num) (by norm_num)]
  norm_num

end Arche.Lessons.Astra.ClaimsDevAnaSphereOneFactorHalfAGlobe2.Height
