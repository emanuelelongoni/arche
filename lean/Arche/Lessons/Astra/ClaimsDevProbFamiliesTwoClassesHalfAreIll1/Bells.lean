import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic

namespace Arche.Lessons.Astra.ClaimsDevProbFamiliesTwoClassesHalfAreIll1.Bells
open ProbabilityTheory Real

/-- m2. The normalizing constants cancel in the ratio. -/
theorem equalWidth (x : ℝ) :
    log (gaussianPDFReal 2 1 x / gaussianPDFReal 0 1 x) = 2*x - 2 := by
  have eq : gaussianPDFReal 2 1 x / gaussianPDFReal 0 1 x = exp (2*x - 2) := by
    unfold gaussianPDFReal
    norm_num
    rw [mul_div_mul_left _ _ (by positivity), ← exp_sub]
    congr 1
    ring
  rw [eq, log_exp]

/-- The density-based posterior with equal prior weights, evaluated
pointwise even at observations that have probability zero. -/
noncomputable def wider (x : ℝ) :=
  ((1/2) * gaussianPDFReal 0 4 x) /
    ((1/2) * gaussianPDFReal 0 4 x + (1/2) * gaussianPDFReal 0 1 x)

/-- m3. The variance-four density has half the normalizing constant. -/
theorem unequalWidth :
    (∀ x : ℝ, log (gaussianPDFReal 0 4 x / gaussianPDFReal 0 1 x) =
      3*x^2/8 - log 2) ∧
    (∀ x : ℝ, wider x = exp (3*x^2/8) / (exp (3*x^2/8) + 2)) ∧
    wider 0 = 1/3 := by
  have ratio (x : ℝ) : gaussianPDFReal 0 4 x / gaussianPDFReal 0 1 x = exp (3*x^2/8) / 2 := by
    unfold gaussianPDFReal
    norm_num
    have root : √(2 * π * 4) = √(2 * π) * 2 := by
      rw [sqrt_mul (by positivity)]
      norm_num
    rw [root, show 3*x^2/8 = -x^2/8 - -x^2/2 by ring, exp_sub]
    field_simp
  have post (x : ℝ) : wider x = exp (3*x^2/8) / (exp (3*x^2/8) + 2) := by
    have positive := gaussianPDFReal_pos 0 1 x one_ne_zero
    have eq := (div_eq_iff positive.ne').mp (ratio x)
    unfold wider
    rw [eq]
    field_simp
    ring
  refine ⟨fun x => ?_, post, ?_⟩
  · rw [ratio, log_div (exp_pos _).ne' (by norm_num), log_exp]
  · norm_num [post]

end Arche.Lessons.Astra.ClaimsDevProbFamiliesTwoClassesHalfAreIll1.Bells
