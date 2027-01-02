import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevProbLineNestedFivePoints2.Extra
open MeasureTheory

/-- For a fixed added direction, normalize the part perpendicular to the old
space to a unit vector u. By Pythagoras the RSS gain is its squared component.
When the old space contains m, the true component is zero. -/
theorem expected {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} {e : Fin n → Ω → ℝ} {v : ℝ} (m u : Fin n → ℝ)
    (h : ∀ i, MemLp (e i) 2 μ)
    (cov : ∀ i j, ∫ z, e i z * e j z ∂μ = if i = j then v else 0)
    (hu : ∑ i, u i ^ 2 = 1) (hm : ∑ i, u i * m i = 0) :
    (∫ z, (∑ i, u i * (m i + e i z))^2 ∂μ) = v := by
  simp only [mul_add, Finset.sum_add_distrib, hm, zero_add]
  let L (z : Ω) := ∑ j, u j * e j z
  have hl : MemLp L 2 μ := memLp_finsetSum _ fun j _ => (h j).const_mul (u j)
  have linear (g : Ω → ℝ) (hg : MemLp g 2 μ) :
      (∫ z, g z * L z ∂μ) = ∑ j, u j * ∫ z, g z * e j z ∂μ := by
    simp only [L, Finset.mul_sum, mul_left_comm (g _) (u _)]
    rw [integral_finsetSum (f := fun j z => u j * (g z * e j z)) _ fun j _ => (hg.integrable_mul (h j)).const_mul (u j)]
    simp only [integral_const_mul]
  change (∫ z, L z ^ 2 ∂μ) = _
  calc
    _ = v * ∑ j, u j ^ 2 := by
      simp only [sq, linear _ hl, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp_rw [mul_comm (L _) (e j _), linear _ (h j), cov]
      simp [mul_ite]
      ring
    _ = v := by rw [hu,mul_one]

end Arche.Lessons.Astra.ClaimsDevProbLineNestedFivePoints2.Extra
