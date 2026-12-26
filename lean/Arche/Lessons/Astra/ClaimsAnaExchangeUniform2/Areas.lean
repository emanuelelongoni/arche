import Arche.Lessons.First.W5Exchange.Corner
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open Filter Topology Set
namespace Arche.Lessons.Astra.ClaimsAnaExchangeUniform2.Areas

open Arche.Lessons.First.W5Exchange.Corner

theorem certificate :
    (∀ (a b d : ℝ) (u v : ℝ → ℝ), a ≤ b →
      ContinuousOn u (Icc a b) → ContinuousOn v (Icc a b) →
      (∀ x ∈ Icc a b, |u x - v x| ≤ d) →
      |(∫ x in a..b, u x) - ∫ x in a..b, v x| ≤ d * (b - a)) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ x, |x| ≤ f n x ∧ f n x ≤ |x| + 1 / n) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ x, HasDerivAt (f n) (x / √(x^2 + 1 / (n:ℝ)^2)) x) ∧
    (∀ n : ℕ, 1 ≤ n → deriv (f n) 0 = 0) ∧
    (∀ x > 0, Tendsto (fun n => deriv (f n) x) atTop (𝓝 1)) ∧
    ¬ DifferentiableAt ℝ (fun x : ℝ => |x|) 0 := by
  obtain ⟨hb, _, _, _, hc, _, hd, ht, _, hz, _⟩ := corner
  refine ⟨?_, hb, hd, hz, ht, hc⟩
  intro a b d u v hab hu hv h
  rw [← uIcc_of_le hab] at hu hv
  rw [← intervalIntegral.integral_sub (hu.intervalIntegrable) (hv.intervalIntegrable)]
  have he : ∀ x ∈ uIoc a b, ‖u x - v x‖ ≤ d := by
    rw [uIoc_of_le hab]
    exact fun x hx => by simpa [Real.norm_eq_abs] using h x ⟨hx.1.le, hx.2⟩
  simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] using
    intervalIntegral.norm_integral_le_of_norm_le_const he

end Arche.Lessons.Astra.ClaimsAnaExchangeUniform2.Areas
