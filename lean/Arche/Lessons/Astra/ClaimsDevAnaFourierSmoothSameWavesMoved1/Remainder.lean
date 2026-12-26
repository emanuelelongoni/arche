import Arche.Lessons.FourierPointwise.Shared

open Arche.Lessons.FourierPointwise.Shared
open MeasureTheory Filter Topology
open scoped Real
namespace Arche.Lessons.Astra.ClaimsDevAnaFourierSmoothSameWavesMoved1.Remainder

theorem decay (a b : ℝ) (hab : a ≤ b) (f : ℝ → ℂ) :
    Tendsto (fun n : ℤ => ∫ x in a..b, f x * wave (-n) x) atTop (𝓝 0) := by
  have t : Tendsto (fun n : ℤ => (n : ℝ)) atTop (cocompact ℝ) :=
    tendsto_intCast_atTop_atTop.mono_right atTop_le_cocompact
  refine ((Real.zero_at_infty_fourier ((Set.Ioc a b).indicator f)).comp t).congr' ?_
  filter_upwards with n
  rw [Function.comp_apply, Real.fourier_real_eq_integral_exp_smul,
    intervalIntegral.integral_of_le hab, ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ Set.Ioc a b
  · simp only [Set.indicator_of_mem hx, smul_eq_mul, wave]
    rw [mul_comm _ (f x)]
    push_cast
    ring_nf
  · simp [hx]

theorem bound (a b : ℝ) (hab : a ≤ b) (f : ℝ → ℂ) (_hf : ContinuousOn f (Set.Icc a b))
    (n : ℤ) : ‖∫ x in a..b, f x * wave (-n) x‖ ≤ ∫ x in a..b, ‖f x‖ := by
  apply (intervalIntegral.norm_integral_le_integral_norm hab).trans_eq
  simp only [norm_mul, wave_norm, mul_one]

end Arche.Lessons.Astra.ClaimsDevAnaFourierSmoothSameWavesMoved1.Remainder
