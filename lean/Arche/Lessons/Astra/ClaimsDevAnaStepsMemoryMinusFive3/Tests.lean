import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaStepsMemoryMinusFive3.Tests

/-- Exact value at the third time minus the rule applied to the first two
exact values and their derivatives. -/
noncomputable def defect (a b c d : ℝ) (y : ℝ → ℝ) (t h : ℝ) : ℝ :=
  y (t + 2*h) - (a * y (t+h) + b * y t + h * (c * deriv y (t+h) + d * deriv y t))

def exactThroughTwo (a b c d : ℝ) : Prop :=
  ∀ t h : ℝ, defect a b c d (fun _ => 1) t h = 0 ∧
    defect a b c d id t h = 0 ∧ defect a b c d (fun x => x^2) t h = 0

def polynomialClaims : Prop :=
  ∀ a b c d : ℝ,
    (exactThroughTwo a b c d ↔ b = 1-a ∧ c = 2-a/2 ∧ d = -a/2) ∧
    (exactThroughTwo a b c d → ∀ t h : ℝ,
      defect a b c d (fun x => x^3) t h = (2+a/2)*h^3) ∧
    (∀ x : ℝ, x^2 - a*x - (1-a) = 0 ↔ x = 1 ∨ x = a-1) ∧
    (∀ x : ℂ, x^2 - a*x - (1-a) = 0 ↔ x = 1 ∨ x = a-1)

private lemma roots {K : Type*} [Field K] (a x : K) :
    x^2 - a*x - (1-a) = 0 ↔ x = 1 ∨ x = a-1 := by
  rw [show x^2 - a*x - (1-a) = (x-1)*(x-(a-1)) by ring,
    mul_eq_zero, sub_eq_zero, sub_eq_zero]

theorem verified : polynomialClaims := by
  intro a b c d
  have coeff : exactThroughTwo a b c d ↔ b = 1-a ∧ c = 2-a/2 ∧ d = -a/2 := by
    constructor
    · intro tests
      obtain ⟨constant,linear,quadratic⟩ := tests 0 1
      norm_num [defect,deriv_pow] at constant linear quadratic
      exact ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨rfl,rfl,rfl⟩ t h
      norm_num [defect,deriv_pow]
      repeat' constructor <;> ring
  refine ⟨coeff, ?_, roots a, roots (a : ℂ)⟩
  intro tests t h
  obtain ⟨rfl,rfl,rfl⟩ := coeff.mp tests
  norm_num [defect,deriv_pow]
  ring

end Arche.Lessons.Astra.ClaimsDevAnaStepsMemoryMinusFive3.Tests
