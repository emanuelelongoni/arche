import Mathlib
noncomputable section
namespace Arche.Lessons.Astra.ProbFamilies4.Waiting
open MeasureTheory ProbabilityTheory Set Real

def base : Measure ℝ := volume.restrict (Ioi 0)

def Law : Prop :=
  SigmaFinite base ∧ base univ > 0 ∧ Measurable (id : ℝ → ℝ) ∧
  (∀ η : ℝ, Integrable (fun x => exp (η*x)) base ↔ η < 0) ∧
  (∀ η : ℝ, η < 0 → log (∫ x, exp (η*x) ∂base) = -log (-η)) ∧
  (∀ r : ℝ, 0 < r →
    expMeasure r = base.withDensity (fun x => ENNReal.ofReal (exp ((-r)*x - (-log (-(-r)) )))) ∧
    ∀ x : ℝ, 0 < x → exponentialPDF r x = ENNReal.ofReal (r * exp (-r*x)))

theorem waiting : Law := by
  refine ⟨by unfold base; infer_instance,by simp [base],measurable_id,?_,?_,?_⟩
  · intro η
    refine ⟨fun h => ?_, fun h => integrableOn_exp_mul_Ioi h 0⟩
    by_contra! hη
    have hc : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Ioi 0) := by
      apply h.mono' (by fun_prop)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [norm_one]
      exact one_le_exp (mul_nonneg hη (mem_Ioi.mp hx).le)
    simp [integrableOn_const_iff] at hc
  · intro η h
    rw [base,integral_exp_mul_Ioi h]
    rw [log_div (by exact neg_ne_zero.mpr (exp_pos _).ne') h.ne]
    simp
  · intro r hr
    constructor
    · change volume.withDensity (exponentialPDF r) = _
      rw [base,← withDensity_indicator measurableSet_Ioi]
      apply withDensity_congr_ae
      filter_upwards [volume.ae_ne (0:ℝ)] with x hx
      rcases hx.lt_or_gt with h|h
      · rw [indicator_of_notMem (notMem_Ioi.mpr h.le),exponentialPDF_of_neg h]
      rw [indicator_of_mem (mem_Ioi.mpr h),exponentialPDF_of_nonneg h.le]
      simp only [neg_neg,sub_neg_eq_add,exp_add,exp_log hr,neg_mul]
      rw [mul_comm r (exp _)]
    · intro x hx
      rw [exponentialPDF_of_nonneg hx.le,neg_mul]

end Arche.Lessons.Astra.ProbFamilies4.Waiting

