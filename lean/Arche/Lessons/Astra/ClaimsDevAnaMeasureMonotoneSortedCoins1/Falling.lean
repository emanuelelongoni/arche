import Mathlib.MeasureTheory.Integral.Lebesgue.Sub
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

namespace Arche.Lessons.Astra.ClaimsDevAnaMeasureMonotoneSortedCoins1.Falling
open Filter MeasureTheory Set
open scoped ENNReal Topology

theorem null_support {X : Type*} [MeasurableSpace X] (μ : Measure X) (h : X → ℝ≥0∞)
    (meas : Measurable h) (zero : ∫⁻ x, h x ∂μ = 0) :
    μ {x | 0 < h x} = 0 := by
  apply measure_mono_null _ (ae_iff.mp ((lintegral_eq_zero_iff meas).mp zero))
  exact fun _ hx => (ne_of_gt hx)

/-- The first term is numbered zero. The example uses 1/(n+1) accordingly. -/
theorem falling :
    (∀ {X : Type*} [MeasurableSpace X] (μ : Measure X) (F : ℕ → X → ℝ≥0∞) (f : X → ℝ≥0∞),
      (∀ n, Measurable (F n)) → Antitone F →
      (∀ x, Tendsto (fun n => F n x) atTop (𝓝 (f x))) →
      (∫⁻ x, F 0 x ∂μ) ≠ ∞ →
      Tendsto (fun n => ∫⁻ x, F n x ∂μ) atTop (𝓝 (∫⁻ x, f x ∂μ))) ∧
    (let g (n : ℕ) (_x : ℝ) := ENNReal.ofReal (1 / ((n:ℝ)+1))
     (∀ n, Measurable (g n)) ∧ Antitone g ∧
       (∀ n, (∫⁻ x, g n x) = ∞) ∧ (∀ x, Tendsto (fun n => g n x) atTop (𝓝 0)) ∧
       (∫⁻ _x : ℝ, (0 : ℝ≥0∞)) = 0) := by
  constructor
  · intro X _ μ F f hF ha lim fin
    have eq : f = fun x => ⨅ n, F n x := by
      ext x
      exact tendsto_nhds_unique (lim x)
        (tendsto_atTop_iInf (show Antitone (fun n => F n x) from fun _ _ h => ha h x))
    rw [eq, lintegral_iInf hF ha fin]
    exact tendsto_atTop_iInf (fun _ _ h => lintegral_mono (ha h))
  · dsimp only
    refine ⟨fun _ => measurable_const, ?_, ?_, ?_, by simp⟩
    · intro m n h x
      apply ENNReal.ofReal_le_ofReal
      gcongr
    · intro n
      rw [lintegral_const, Real.volume_univ, ENNReal.mul_top]
      simp [ENNReal.ofReal_eq_zero]; positivity
    · intro x
      simpa using ENNReal.tendsto_ofReal
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

end Arche.Lessons.Astra.ClaimsDevAnaMeasureMonotoneSortedCoins1.Falling
