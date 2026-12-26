import Mathlib


namespace Arche.Lessons.Astra.ClaimsDevLinNumericEliminationSmallPivot2.Backward

theorem one_third :
    let y : ℝ := 0.333
    3*y = 0.999 ∧ 3*y ≠ 1 ∧ (1000/333)*y = 1 ∧ 3.33*y ≠ 1 ∧
    3.33*y = 1.10889 ∧ (∀ c : ℝ, c*y = 1 ↔ c = 1000/333) := by
  norm_num
  intro c
  constructor <;> intro h <;> linarith

theorem count_factors (a c y p x d₁ d₂ d₃ : ℝ) (ha : a ≠ 0)
    (h₂ : 1 + d₂ ≠ 0) (h₃ : 1 + d₃ ≠ 0)
    (hx : x = (p - c*y*(1+d₁))*(1+d₂)/a*(1+d₃)) :
    let A := [(1+d₂)⁻¹,(1+d₃)⁻¹]
    let C := [1+d₁]
    A.length = 2 ∧ C.length = 1 ∧ a*A.prod = a/((1+d₂)*(1+d₃)) ∧
    c*C.prod = c*(1+d₁) ∧ (a*A.prod)*x + (c*C.prod)*y = p := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · simp only [List.prod_cons,List.prod_nil,mul_one]
    field_simp
  · simp
  · simp only [List.prod_cons,List.prod_nil,mul_one,hx]
    field_simp
    ring

end Arche.Lessons.Astra.ClaimsDevLinNumericEliminationSmallPivot2.Backward
