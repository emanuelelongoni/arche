import Arche.Lessons.Astra.ClaimsDevAnaDerivSignUnderYourFeet1.Line
import Arche.Lessons.Astra.ClaimsDevAnaDerivSignUnderYourFeet1.Hull

namespace Arche.Lessons.Astra.ClaimsDevAnaDerivSignUnderYourFeet1.Velocity
open Set MeasureTheory Line

theorem missed (T : ℝ) (hT : 0 < T) :
    ∃ v : ℝ → Plane, Continuous v ∧
      ∀ t ∈ Icc 0 T, v t ≠ T⁻¹ • (∫ s in (0:ℝ)..T, v s) := by
  let v : ℝ → Plane := fun t => WithLp.toLp 2 ![t,t^2]
  have cv : Continuous v := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  refine ⟨v,cv,fun t _ eq => ?_⟩
  have data (i : Fin 2) : v t i = T⁻¹ * ∫ s in (0:ℝ)..T, v s i := by
    have h := congrArg (EuclideanSpace.proj i) eq
    rw [map_smul, ← ContinuousLinearMap.intervalIntegral_comp_comm _
      (cv.intervalIntegrable 0 T)] at h
    exact h
  have a : t = T⁻¹ * ∫ s in (0:ℝ)..T, s := data 0
  have b : t^2 = T⁻¹ * ∫ s in (0:ℝ)..T, s^2 := data 1
  rw [integral_id] at a
  rw [integral_pow] at b
  norm_num at a b
  field_simp at a b
  nlinarith [sq_pos_of_pos hT]

theorem certificate (T : ℝ) (hT : 0 < T) (v : ℝ → Plane) (hv : ContinuousOn v (Icc 0 T)) :
    let a := T⁻¹ • (∫ s in (0:ℝ)..T, v s)
    ((∃ p d : Plane, ∀ t ∈ Icc 0 T, ∃ r : ℝ, v t = p + r • d) →
      ∃ t ∈ Icc 0 T, v t = a) ∧
    a ∈ convexHull ℝ (v '' Icc 0 T) ∧
    (∀ M : ℝ, (∀ t ∈ Icc 0 T, ‖v t‖ ≤ M) → ‖a‖ * T ≤ M * T) ∧
    (∃ w : ℝ → Plane, Continuous w ∧
      ∀ t ∈ Icc 0 T, w t ≠ T⁻¹ • (∫ s in (0:ℝ)..T, w s)) := by
  refine ⟨Line.line hT v hv, ?_, ?_, missed T hT⟩
  · have comp := Hull.compact _ (isCompact_Icc.image_of_continuousOn hv)
    have av := (convex_convexHull ℝ (v '' Icc 0 T)).set_average_mem
      (μ := volume) (t := Ioc 0 T) (f := v) comp.isClosed
      (by simp [Real.volume_Ioc, hT]) measure_Ioc_lt_top.ne
      ((ae_restrict_mem measurableSet_Ioc).mono fun t ht =>
        subset_convexHull ℝ _ (mem_image_of_mem v (Ioc_subset_Icc_self ht)))
      (hv.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    rw [setAverage_eq, Real.volume_real_Ioc, sub_zero, max_eq_left hT.le] at av
    rw [intervalIntegral.integral_of_le hT.le]
    exact av
  · intro M hM
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := v) (a := 0) (b := T) (C := M) (by
        rw [uIoc_of_le hT.le]; exact fun t ht => hM t (Ioc_subset_Icc_self ht))
    rw [sub_zero, abs_of_pos hT] at h
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hT), mul_comm _ T,
      ← mul_assoc, mul_inv_cancel₀ hT.ne', one_mul]
    exact h

end Arche.Lessons.Astra.ClaimsDevAnaDerivSignUnderYourFeet1.Velocity
