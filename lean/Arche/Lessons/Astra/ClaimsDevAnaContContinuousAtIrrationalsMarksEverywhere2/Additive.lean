import Arche.Lessons.ContinuousFunctions.Additive

namespace Arche.Lessons.Astra.ClaimsDevAnaContContinuousAtIrrationalsMarksEverywhere2.Additive

open Arche.Lessons.ContinuousFunctions.Additive

private theorem scale {f : ℝ → ℝ} (h : ∀ x y, f (x+y) = f x + f y) (r : ℚ) (x : ℝ) :
    f ((r : ℝ)*x) = r*f x := by
  let F : ℝ →+ ℝ := ⟨⟨f, by simpa using h 0 0⟩, h⟩
  change F ((r : ℝ)*x) = r*F x
  simpa only [Rat.smul_def] using map_rat_smul F r x

theorem wild_prices :
    (∃ f : ℝ → ℝ, (∀ x y, f (x+y) = f x + f y) ∧ f 1 = 1 ∧ f (√2) = 0) ∧
    ∀ f : ℝ → ℝ, (∀ x y, f (x+y) = f x + f y) → f 1 = 1 → f (√2) = 0 →
      (∀ r s : ℚ, f ((r : ℝ) + s*√2) = r) ∧
      f (3 + 2*√2) = 3 ∧ f (1/√2) = 0 ∧ f (1/(√2-1)) = 1 := by
  obtain ⟨g, hg, g1, g2, _⟩ := wild
  refine ⟨⟨g,hg,g1,g2⟩, ?_⟩
  intro f h h1 h2
  have values (r s : ℚ) : f ((r : ℝ) + s*√2) = r := by
    have hr : f (r : ℝ) = r := by simpa [h1] using scale h r 1
    rw [h, hr, scale h, h2, mul_zero, add_zero]
  have sq : (√2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have e : (1:ℝ)/√2 = 1/2*√2 := by
    rw [div_eq_iff (by positivity)]
    linear_combination -sq/2
  have d : (1:ℝ)/(√2-1) = 1+√2 := by
    rw [div_eq_iff (by nlinarith [Real.sqrt_nonneg 2])]
    linear_combination -sq
  refine ⟨values, ?_, ?_, ?_⟩
  · simpa using values 3 2
  · rw [e]; simpa using values 0 (1/2)
  · rw [d]; simpa using values 1 1

end Arche.Lessons.Astra.ClaimsDevAnaContContinuousAtIrrationalsMarksEverywhere2.Additive
