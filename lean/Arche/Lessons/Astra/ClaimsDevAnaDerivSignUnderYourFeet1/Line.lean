import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaDerivSignUnderYourFeet1.Line
open Set MeasureTheory
open scoped RealInnerProductSpace

abbrev Plane := EuclideanSpace ℝ (Fin 2)

theorem line {T : ℝ} (hT : 0 < T) (v : ℝ → Plane)
    (hv : ContinuousOn v (Icc 0 T))
    (hl : ∃ p d : Plane, ∀ t ∈ Icc 0 T, ∃ r : ℝ, v t = p + r • d) :
    ∃ t ∈ Icc 0 T, v t = T⁻¹ • (∫ s in (0:ℝ)..T, v s) := by
  obtain ⟨p,d,h⟩ := hl
  let f := fun t => ⟪v t - p, d⟫ / ⟪d, d⟫
  have hf : ContinuousOn f (uIcc 0 T) := by
    rw [uIcc_of_le hT.le]
    exact ((hv.sub continuousOn_const).inner continuousOn_const).div_const _
  have eq : EqOn v (fun t => p + f t • d) (uIcc 0 T) := by
    rw [uIcc_of_le hT.le]
    intro t ht
    obtain ⟨r,hr⟩ := h t ht
    by_cases hd : d = 0
    · simp [hr,hd]
    · have ne : ⟪d,d⟫ ≠ 0 := inner_self_ne_zero.mpr hd
      simp only [f,hr,add_sub_cancel_left,real_inner_smul_left, mul_div_cancel_right₀ _ ne]
  obtain ⟨t,ht,he⟩ := exists_eq_interval_average hT.ne hf
  have ht' := uIoo_subset_uIcc_self ht
  refine ⟨t, by simpa [uIcc_of_le hT.le] using ht', ?_⟩
  rw [interval_average_eq, sub_zero] at he
  have hc : ContinuousOn (fun t => f t • d) (uIcc 0 T) := hf.smul continuousOn_const
  rw [intervalIntegral.integral_congr eq, intervalIntegral.integral_add
    intervalIntegrable_const (hc.intervalIntegrable), intervalIntegral.integral_const,
    intervalIntegral.integral_smul_const, sub_zero, smul_add, inv_smul_smul₀ hT.ne',
    eq ht']
  simp only [he, smul_assoc]

end Arche.Lessons.Astra.ClaimsDevAnaDerivSignUnderYourFeet1.Line
