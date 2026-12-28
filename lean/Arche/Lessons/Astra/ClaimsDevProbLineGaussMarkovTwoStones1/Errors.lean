import Mathlib.Probability.Moments.Variance

namespace Arche.Lessons.Astra.ClaimsDevProbLineGaussMarkovTwoStones1.Errors
open MeasureTheory ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private lemma half (b s : ℝ) {e : Ω → ℝ} (he : MemLp e 2 P)
    (hm : (∫ ω, e ω ∂P) = 0) (hv : variance e P = 2 * s^2) :
    (∫ ω, b + (1/2 : ℝ) * e ω ∂P) = b ∧
    variance (fun ω => b + (1/2 : ℝ) * e ω) P = s^2 / 2 := by
  have hi := (he.integrable one_le_two).const_mul (1/2 : ℝ)
  constructor
  · rw [integral_add (integrable_const b) hi, integral_const_mul, hm]
    simp
  · rw [variance_const_add hi.aestronglyMeasurable, variance_const_mul, hv]
    ring

theorem m1 (b₁ b₂ s : ℝ) (e₁ e₂ : Ω → ℝ) (h₁ : MemLp e₁ 2 P) (h₂ : MemLp e₂ 2 P)
    (m₁ : (∫ ω, e₁ ω ∂P) = 0) (m₂ : (∫ ω, e₂ ω ∂P) = 0)
    (v₁ : variance e₁ P = s^2) (v₂ : variance e₂ P = s^2)
    (h : (∫ ω, e₁ ω * e₂ ω ∂P) = 0) :
    let Y₁ := fun ω => b₁ + b₂ + e₁ ω
    let Y₂ := fun ω => b₁ - b₂ + e₂ ω
    let X₁ := fun ω => (Y₁ ω + Y₂ ω) / 2
    let X₂ := fun ω => (Y₁ ω - Y₂ ω) / 2
    ((∫ ω, X₁ ω ∂P) = b₁ ∧ variance X₁ P = s^2 / 2) ∧
    ((∫ ω, X₂ ω ∂P) = b₂ ∧ variance X₂ P = s^2 / 2) := by
  intro Y₁ Y₂ X₁ X₂
  have i₁ := h₁.integrable one_le_two
  have i₂ := h₂.integrable one_le_two
  have cross : covariance e₁ e₂ P = 0 := by
    rw [covariance_eq_sub h₁ h₂, m₁, m₂, zero_mul, sub_zero]
    exact h
  have sum : X₁ = fun ω => b₁ + (1/2 : ℝ) * (e₁ + e₂) ω := by
    funext ω
    simp only [X₁, Y₁, Y₂, Pi.add_apply]
    ring
  have diff : X₂ = fun ω => b₂ + (1/2 : ℝ) * (e₁ - e₂) ω := by
    funext ω
    simp only [X₂, Y₁, Y₂, Pi.sub_apply]
    ring
  rw [sum, diff]
  refine ⟨half b₁ s (h₁.add h₂) ?_ ?_, half b₂ s (h₁.sub h₂) ?_ ?_⟩
  · rw [integral_add' i₁ i₂, m₁, m₂, add_zero]
  · rw [variance_add h₁ h₂, cross, v₁, v₂]
    ring
  · rw [integral_sub' i₁ i₂, m₁, m₂, sub_zero]
  · rw [variance_sub h₁ h₂, cross, v₁, v₂]
    ring

end Arche.Lessons.Astra.ClaimsDevProbLineGaussMarkovTwoStones1.Errors
