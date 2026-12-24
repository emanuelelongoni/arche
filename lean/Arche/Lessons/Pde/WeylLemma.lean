import Mathlib

open MeasureTheory
namespace Arche.Lessons.Pde.WeylLemma

/-- ana.pde.weyl-lemma.proof, Step 3. Work with the measure restricted to
the averaging ball. Keeping the mass explicit gives the estimate even before
normalization. In the application C is max ρ divided by ε to the dimension. -/
theorem errorBound {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {u k : X → ℝ} (hu : Integrable u μ)
    (hk : Integrable k μ) {C : ℝ} (bound : ∀ᵐ z ∂μ, ‖k z‖ ≤ C) (a : ℝ) :
    |(∫ z, u z * k z ∂μ) - a * (∫ z, k z ∂μ)| ≤ C * ∫ z, |u z - a| ∂μ := by
  have prod := hu.mul_bdd hk.aestronglyMeasurable bound
  rw [← integral_const_mul, ← integral_sub prod (hk.const_mul a), ← integral_const_mul,
    ← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le ((hu.sub (integrable_const a)).abs.const_mul C)
  filter_upwards [bound] with z hz
  change ‖u z * k z - a * k z‖ ≤ C * |u z - a|
  rw [← sub_mul,norm_mul,Real.norm_eq_abs,mul_comm]
  exact mul_le_mul_of_nonneg_right hz (abs_nonneg _)

end Arche.Lessons.Pde.WeylLemma
