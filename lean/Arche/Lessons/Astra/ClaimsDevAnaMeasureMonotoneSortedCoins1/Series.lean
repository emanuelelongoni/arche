import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsDevAnaMeasureMonotoneSortedCoins1.Series

open MeasureTheory Set Real
noncomputable section

lemma basel : HasSum (fun n : ℕ => 1 / ((n : ℝ) + 1)^2) (π^2 / 6) := by
  simpa only [Nat.cast_add,Nat.cast_one] using (hasSum_nat_add_iff (f := fun n : ℕ => (1 : ℝ) / (n : ℝ)^2) 1
    (g := π^2 / 6)).mpr (by simpa using hasSum_zeta_two)

/-- Divide the logarithm series by x on the open interval. -/
lemma expansion {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasSum (fun n : ℕ => x^n / ((n : ℝ)+1)) (log (1/(1-x))/x) := by
  rw [one_div,log_inv]
  have h := Real.hasSum_pow_div_log_of_abs_lt_one (x := x)
    (by rw [abs_of_pos hx.1]; exact hx.2)
  refine (h.div_const x).congr_fun fun n => ?_
  rw [pow_succ]
  have := hx.1
  field_simp

lemma term (n : ℕ) :
    (∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (x^n / ((n : ℝ)+1))) =
      ENNReal.ofReal (1 / ((n : ℝ)+1)^2) := by
  have int : IntegrableOn (fun x : ℝ => x^n / ((n : ℝ)+1)) (Ioo 0 1) :=
    (show Continuous (fun x : ℝ => x^n / ((n : ℝ)+1)) by fun_prop).integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  have nn : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] (fun x => x^n / ((n : ℝ)+1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have := hx.1
    exact div_nonneg (pow_nonneg this.le _) (by positivity)
  rw [← ofReal_integral_eq_lintegral_ofReal int nn, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_div, integral_pow]
  simp [sq, div_eq_mul_inv]

/-- Tonelli applies before finiteness of the integral is known. -/
lemma sum_integral :
    (∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (log (1/(1-x))/x)) =
      ENNReal.ofReal (∑' n : ℕ, 1 / ((n : ℝ)+1)^2) := by
  let g (n : ℕ) (x : ℝ) := ENNReal.ofReal (x^n / ((n : ℝ)+1))
  have eq : (fun x : ℝ => ENNReal.ofReal (log (1/(1-x))/x)) =ᵐ[volume.restrict (Ioo 0 1)]
      (fun x => ∑' n, g n x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have := hx.1
    dsimp [g]
    rw [← (expansion hx).tsum_eq, ENNReal.ofReal_tsum_of_nonneg
      (fun n => by positivity) (expansion hx).summable]
  rw [lintegral_congr_ae eq, lintegral_tsum (f := g) (fun n => by unfold g; fun_prop),
    ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) basel.summable]
  exact tsum_congr term

/-- m7, A sum in an area. Both the series identity and its evaluation. -/
theorem certificate :
    (∫ x in Ioo (0 : ℝ) 1, log (1/(1-x))/x) = (∑' n : ℕ, 1 / ((n : ℝ)+1)^2) ∧
    (∑' n : ℕ, 1 / ((n : ℝ)+1)^2) = π^2 / 6 ∧
    (∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (log (1/(1-x))/x)) = ENNReal.ofReal (π^2/6) := by
  refine ⟨?_,basel.tsum_eq,by rw [sum_integral,basel.tsum_eq]⟩
  have nn : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] (fun x => log (1/(1-x))/x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have := hx.1
    change 0 ≤ log (1/(1-x))/x
    rw [← (expansion hx).tsum_eq]
    exact tsum_nonneg fun n => by positivity
  rw [integral_eq_lintegral_of_nonneg_ae nn (by apply Measurable.aestronglyMeasurable; fun_prop), sum_integral,
    ENNReal.toReal_ofReal (tsum_nonneg fun n => by positivity)]

end
end Arche.Lessons.Astra.ClaimsDevAnaMeasureMonotoneSortedCoins1.Series
