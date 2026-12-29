import Mathlib


namespace Arche.Lessons.Astra.ClaimsDevAnaStepsMemoryMinusFive2.Weights

theorem find_weights (γ δ : ℝ) :
    ((∀ t h : ℝ, 0 < h →
        t + 2*h = t + h*(γ*1 + δ*1) ∧
        (t + 2*h)^2 = t^2 + h*(γ*(2*(t+h)) + δ*(2*t))) ↔ γ = 2 ∧ δ = 0) ∧
    ((∀ t h : ℝ, 0 < h →
        1 = -1 + 2*(1:ℝ) + h*(γ*0+δ*0) ∧
        t + 2*h = -(t+h) + 2*t + h*(γ*1+δ*1)) ↔ γ+δ = 3) := by
  constructor
  · constructor
    · intro p
      obtain ⟨a,b⟩ := p 0 1 one_pos
      constructor <;> linarith
    · rintro ⟨rfl,rfl⟩ t h _
      constructor <;> ring
  · constructor
    · intro p
      linarith [(p 0 1 one_pos).2]
    · intro hsum t h _
      rw [show γ = 3-δ by linarith]
      constructor <;> ring

end Arche.Lessons.Astra.ClaimsDevAnaStepsMemoryMinusFive2.Weights
