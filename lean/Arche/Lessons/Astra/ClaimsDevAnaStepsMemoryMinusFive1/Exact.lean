import Mathlib
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaStepsMemoryMinusFive1.Exact

def test (a b c d : ℝ) (y : ℝ → ℝ) :=
  ∀ h : ℝ, a * y h + b * y 0 + h * (c * deriv y h + d * deriv y 0) = y (2*h)

theorem exact_rule (a b c d : ℝ) :
    (test a b c d (fun _ => 1) ∧ test a b c d id ∧
     test a b c d (fun x => x^2) ∧ test a b c d (fun x => x^3)) ↔
    a = -4 ∧ b = 5 ∧ c = 4 ∧ d = 2 := by
  constructor
  · rintro ⟨e,f,g,j⟩
    specialize e 1
    specialize f 1
    specialize g 1
    specialize j 1
    norm_num [deriv_pow] at e f g j
    refine ⟨?_,?_,?_,?_⟩ <;> linarith
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    refine ⟨fun h => ?_,fun h => ?_,fun h => ?_,fun h => ?_⟩ <;>
      norm_num [deriv_pow] <;> ring

end Arche.Lessons.Astra.ClaimsDevAnaStepsMemoryMinusFive1.Exact
