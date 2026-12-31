import Arche.Lessons.LebesgueMeasure.Staircase

open MeasureTheory Filter Topology Set Real
open Arche.Lessons.LebesgueMeasure.Staircase
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaLebesgueAbsolutelyContinuousClimbWithoutSlope2.Integrals

def recovered (f : ℝ → ℝ) : Prop :=
  (∀ᵐ x ∂volume.restrict (Icc (0:ℝ) 1), DifferentiableAt ℝ f x) ∧
  IntervalIntegrable (deriv f) volume 0 1 ∧
  ∀ x ∈ Icc (0:ℝ) 1, f x = f 0 + ∫ t in (0:ℝ)..x, deriv f t

def corner (x : ℝ) := |x - 1/2|
def jump (x : ℝ) := if x < 1/2 then (0:ℝ) else 1

private lemma root : recovered sqrt := by
  have d (x : ℝ) (h : 0 < x) : HasDerivAt sqrt (deriv sqrt x) x :=
    (hasDerivAt_sqrt h.ne').differentiableAt.hasDerivAt
  have i : IntervalIntegrable (deriv sqrt) volume 0 1 := by
    apply intervalIntegral.intervalIntegrable_deriv_of_nonneg continuous_sqrt.continuousOn
    · simp only [min_eq_left zero_le_one, max_eq_right zero_le_one]
      exact fun x hx => d x hx.1
    · simp only [min_eq_left zero_le_one, max_eq_right zero_le_one]
      intro x hx
      rw [(hasDerivAt_sqrt hx.1.ne').deriv]
      positivity
  refine ⟨?_,i,?_⟩
  · rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm, ae_restrict_iff' measurableSet_Ioo]
    exact ae_of_all _ fun x hx => (d x hx.1).differentiableAt
  intro x hx
  have ix : IntervalIntegrable (deriv sqrt) volume 0 x :=
    i.mono_set (by rw [uIcc_of_le hx.1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right hx.2)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1 continuous_sqrt.continuousOn
    (fun t ht => d t ht.1) ix]
  ring

private lemma kink : recovered corner := by
  have lip : LipschitzWith 1 corner := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa [corner,Real.dist_eq] using abs_abs_sub_abs_le_abs_sub (x-1/2) (y-1/2)
  have ac (x : ℝ) : AbsolutelyContinuousOnInterval corner 0 x :=
    lip.lipschitzOnWith.absolutelyContinuousOnInterval
  refine ⟨?_,(ac 1).intervalIntegrable_deriv,fun x _ => ?_⟩
  · rw [ae_restrict_iff' measurableSet_Icc]
    simpa only [uIcc_of_le zero_le_one] using (ac 1).ae_differentiableAt
  rw [(ac x).integral_deriv_eq_sub]
  ring

private lemma jump_fails : ¬ recovered jump := by
  rintro ⟨_,i,e⟩
  have c : ContinuousOn jump (Icc 0 1) := by
    have h := intervalIntegral.continuousOn_primitive_interval' i left_mem_uIcc
    rw [uIcc_of_le zero_le_one] at h
    exact (continuousOn_const.add h).congr e
  obtain ⟨x,_,hx⟩ := intermediate_value_Icc zero_le_one c
    (show (1/2 : ℝ) ∈ Icc (jump 0) (jump 1) by norm_num [jump])
  unfold jump at hx
  split at hx <;> norm_num at hx

theorem certificate :
    recovered sqrt ∧ (∀ x > (0:ℝ), deriv sqrt x = 1/(2*sqrt x)) ∧
    Tendsto (deriv sqrt) (𝓝[>] 0) atTop ∧
    (∀ᵐ x, HasDerivAt stair 0 x) ∧ ¬ recovered stair ∧ recovered corner ∧ ¬ recovered jump := by
  obtain ⟨_,_,_,s0,s1,_,ae,integral⟩ := witness
  refine ⟨root,fun x hx => (hasDerivAt_sqrt hx.ne').deriv,?_,ae,?_,kink,jump_fails⟩
  · have t : Tendsto (fun x : ℝ => 2*sqrt x) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
      · simpa using (continuous_sqrt.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto.const_mul 2
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact mul_pos two_pos (sqrt_pos.mpr hx)
    refine (tendsto_inv_nhdsGT_zero.comp t).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    simpa [one_div] using (hasDerivAt_sqrt (show 0 < x from hx).ne').deriv.symm
  · intro h
    have e := h.2.2 1 (right_mem_Icc.mpr zero_le_one)
    rw [s0,s1,integral] at e
    norm_num at e

end Arche.Lessons.Astra.ClaimsDevAnaLebesgueAbsolutelyContinuousClimbWithoutSlope2.Integrals
