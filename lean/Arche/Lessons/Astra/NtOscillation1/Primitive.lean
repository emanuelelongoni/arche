import Arche.Lessons.Astra.NtOscillation1.Shared

namespace Arche.Lessons.Astra.NtOscillation1.Primitive
noncomputable section
open MeasureTheory Set Filter Topology Complex
open Shared Landau

def accum (r : ℝ → ℝ) (u : ℝ) := ∫ t in (0:ℝ)..u, r t

/-- Fubini on 0 ≤ t ≤ u. Absolute convergence of the original transform
also controls the whole triangular integral, with factor 1 / Re(s). -/
theorem transform {r : ℝ → ℝ} (hr : Measurable r) {z : ℂ} (hz : 0 < (shift z).re)
    (hi : Conv (tilt r) z) :
    Conv (tilt (accum r)) z ∧ laplace (tilt (accum r)) z = laplace (tilt r) z / shift z := by
  let s := shift z
  let m := volume.restrict (Ici (0:ℝ))
  have pos : ∀ᵐ u ∂m, 0 ≤ u := ae_restrict_mem measurableSet_Ici
  let f (t u : ℝ) := if t ≤ u then (r t : ℂ) * exp (-s * u) else 0
  have neg : (-s).re < 0 := by rw [neg_re]; exact neg_neg_of_pos hz
  have e (t : ℝ) : f t = (Ici t).indicator (fun u => (r t : ℂ) * exp (-s * u)) := by
    funext u
    simp [f, Set.indicator]
  have fi (t : ℝ) : Integrable (f t) m := by
    rw [e]
    apply Integrable.mono_measure _ Measure.restrict_le_self
    rw [integrable_indicator_iff measurableSet_Ici, IntegrableOn,
      Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
    exact (integrableOn_exp_mul_complex_Ioi neg t).const_mul _
  have ei (t : ℝ) (ht : 0 ≤ t) :
      (∫ u, ‖f t u‖ ∂m) = ‖kernel (tilt r) z t‖ / s.re := by
    have eq : (fun u => ‖f t u‖) = (Ici t).indicator
        (fun u => |r t| * Real.exp (-s.re * u)) := by
      funext u
      simp [f, Set.indicator, apply_ite norm, norm_exp]
    rw [eq, integral_indicator measurableSet_Ici]
    unfold m
    rw [Measure.restrict_restrict_of_subset (Ici_subset_Ici.mpr ht), integral_Ici_eq_integral_Ioi,
      integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos hz), Shared.ker, norm_mul, norm_exp]
    rw [neg_div_neg_eq, mul_re, neg_re, ofReal_re, ofReal_im, mul_zero, sub_zero, norm_real,
      Real.norm_eq_abs, mul_div_assoc]
  have big : Integrable (Function.uncurry f) (m.prod m) := by
    have hf : Measurable (Function.uncurry f) := by
      change Measurable (fun p : ℝ × ℝ =>
        if p.1 ≤ p.2 then (r p.1 : ℂ) * exp (-s * p.2) else 0)
      apply Measurable.ite (measurableSet_le measurable_fst measurable_snd) _ measurable_const
      exact (Complex.measurable_ofReal.comp (hr.comp measurable_fst)).mul (by fun_prop)
    apply (integrable_prod_iff hf.aestronglyMeasurable).mpr
    exact ⟨Eventually.of_forall fi, (hi.norm.div_const s.re).congr
      (pos.mono fun t ht => (ei t ht).symm)⟩
  have upper : (fun t => ∫ u, f t u ∂m) =ᵐ[m] (fun t => kernel (tilt r) z t / s) := by
    filter_upwards [pos] with t ht
    rw [e, integral_indicator measurableSet_Ici]
    unfold m
    rw [Measure.restrict_restrict_of_subset (Ici_subset_Ici.mpr ht), integral_Ici_eq_integral_Ioi,
      integral_const_mul, integral_exp_mul_complex_Ioi neg, Shared.ker, neg_div_neg_eq, mul_div_assoc]
  have lower : (fun u => ∫ t, f t u ∂m) =ᵐ[m] kernel (tilt (accum r)) z := by
    filter_upwards [pos] with u hu
    have eq : (fun t => f t u) = (Iic u).indicator (fun t => (r t : ℂ) * exp (-s * u)) := by
      funext t
      simp [f, Set.indicator]
    rw [eq, integral_indicator measurableSet_Iic]
    unfold m
    rw [Measure.restrict_restrict measurableSet_Iic, inter_comm, Ici_inter_Iic, integral_mul_const,
      integral_complex_ofReal, Shared.ker, accum, intervalIntegral.integral_of_le hu, integral_Icc_eq_integral_Ioc]
  refine ⟨big.integral_prod_right.congr lower, ?_⟩
  change (∫ u, kernel (tilt (accum r)) z u ∂m) = (∫ u, kernel (tilt r) z u ∂m) / s
  rw [← integral_congr_ae lower, ← integral_integral_swap big, integral_congr_ae upper, integral_div]
end
end Arche.Lessons.Astra.NtOscillation1.Primitive
