import Arche.Lessons.LebesgueMeasure.Monotone

open Set MeasureTheory Filter Topology
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaLebesgueAbsolutelyContinuousClimbWithoutSlope2.Steep

def Climb (f : ℝ → ℝ) :=
  ContinuousOn f (Icc 0 1) ∧ MonotoneOn f (Icc 0 1) ∧ f 0 = 0 ∧ f 1 = 3

def length (C : ℝ) (f : ℝ → ℝ) :=
  volume.real ({x | C ≤ deriv f x} ∩ Icc 0 1)

lemma upper {f : ℝ → ℝ} (hf : Climb f) {C : ℝ} (hc : 0 < C) : length C f ≤ 3/C := by
  obtain ⟨c,m,h0,h1⟩ := hf
  obtain ⟨_,i,b⟩ := Arche.Lessons.LebesgueMeasure.Monotone.monotone zero_le_one c m
  rw [intervalIntegral.integral_of_le zero_le_one, h0, h1, sub_zero,
    ← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at b
  have nn : 0 ≤ᵐ[volume.restrict (Ioo (0:ℝ) 1)] deriv f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    change 0 ≤ deriv f x
    rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]
    exact m.derivWithin_nonneg
  have est := (mul_meas_ge_le_integral_of_nonneg nn
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp i) C).trans b
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc,measureReal_def,
    Measure.restrict_apply (measurableSet_le measurable_const (measurable_deriv f))] at est
  rw [le_div_iff₀ hc,mul_comm]
  exact est

lemma sharp (C : ℝ) (hc : 3 ≤ C) :
    IsGreatest (length C '' {f | Climb f}) (3/C) := by
  have pos : 0 < C := by linarith
  have limit : 3/C ≤ 1 := (div_le_iff₀ pos).mpr (by linarith)
  let f : ℝ → ℝ := fun x => min (C*x) 3
  have good : Climb f := by
    refine ⟨by unfold f; fun_prop, fun x _ y _ h => min_le_min (mul_le_mul_of_nonneg_left h pos.le) le_rfl,
      by norm_num [f], by simp [f,min_eq_right hc]⟩
  refine ⟨⟨f,good,le_antisymm (upper good pos) ?_⟩, ?_⟩
  · have sub : Ioo 0 (3/C) ⊆ {x | C ≤ deriv f x} ∩ Icc 0 1 := by
      intro x hx
      refine ⟨?_, hx.1.le, hx.2.le.trans limit⟩
      have eq : f =ᶠ[𝓝 x] fun y => C*y := by
        filter_upwards [gt_mem_nhds hx.2] with y hy
        exact min_eq_left (by linarith [(lt_div_iff₀ pos).mp hy])
      have d : HasDerivAt f C x := by
        apply HasDerivAt.congr_of_eventuallyEq _ eq
        simpa using (hasDerivAt_id' x).const_mul C
      exact d.deriv.ge
    have h := measureReal_mono (μ := volume) sub (measure_ne_top_of_subset inter_subset_right isCompact_Icc.measure_lt_top.ne)
    rw [Real.volume_real_Ioo_of_le (by positivity),sub_zero] at h
    exact h
  · rintro _ ⟨g,hg,rfl⟩
    exact upper hg pos

theorem certificate :
    (∀ C : ℝ, 3 ≤ C → IsGreatest (length C '' {f | Climb f}) (3/C)) ∧
    IsGreatest (length 6 '' {f | Climb f}) (50/100) ∧
    IsGreatest (length 100 '' {f | Climb f}) (3/100) := by
  refine ⟨sharp, ?_, sharp 100 (by norm_num)⟩
  rw [show (50:ℝ)/100 = 3/6 by norm_num]
  exact sharp 6 (by norm_num)

end Arche.Lessons.Astra.ClaimsDevAnaLebesgueAbsolutelyContinuousClimbWithoutSlope2.Steep
