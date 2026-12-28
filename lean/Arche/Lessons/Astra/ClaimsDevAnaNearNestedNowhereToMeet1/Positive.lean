import Arche.Lessons.Astra.ClaimsDevAnaNearNestedNowhereToMeet1.Shared

namespace Arche.Lessons.Astra.ClaimsDevAnaNearNestedNowhereToMeet1.Positive
open Arche.Lessons.Astra.ClaimsDevAnaNearNestedNowhereToMeet1.Shared MeasureTheory

theorem area_pos (s t : ℝ) (hs : s ∈ spanI) (ht : t ∈ spanI) (hst : s < t) :
    0 < ∫ x in spanI, |ramp s t x - step x| := by
  have hi : IntegrableOn step spanI := by
    have ho : IntegrableOn (fun _ : ℝ => (1:ℝ)) spanI :=
      continuous_const.integrableOn_Icc
    convert ho.indicator (measurableSet_Iic (a := (0 : ℝ))).compl using 1
    funext x
    simp [step, Set.indicator]
    split_ifs <;> first | rfl | linarith
  have hr : IntegrableOn (ramp s t) spanI := (cont s t).integrableOn_Icc
  refine (setIntegral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall fun x => abs_nonneg _) (hr.sub hi).abs).mpr ?_
  have hp : 0 < volume (Set.Ioo s t) := by
    rw [Real.volume_Ioo, ENNReal.ofReal_pos]
    exact sub_pos.mpr hst
  refine hp.trans_le (measure_mono ?_)
  intro x hx
  refine ⟨?_, hs.1.trans hx.1.le, hx.2.le.trans ht.2⟩
  have h0 : 0 < (x-s)/(t-s) := div_pos (sub_pos.mpr hx.1) (sub_pos.mpr hst)
  have h1 : (x-s)/(t-s) < 1 := (div_lt_one (sub_pos.mpr hst)).mpr (by linarith [hx.2])
  change |ramp s t x - step x| ≠ 0
  rw [abs_ne_zero, sub_ne_zero, ramp, max_eq_right h0.le, min_eq_right h1.le, step]
  split
  · exact h0.ne'
  · exact h1.ne

end Arche.Lessons.Astra.ClaimsDevAnaNearNestedNowhereToMeet1.Positive
