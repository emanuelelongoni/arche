import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevAnaPiecesMeshPaperLantern2.Plane

def fits (d a b c : ℝ) :=
  a + b*(-0.2) + c*0 = (-0.2)^2 ∧ a + b*0.2 + c*0 = 0.2^2 ∧ a + b*0 + c*d = 0^2

theorem certificate :
    (∀ d a b c : ℝ, fits d a b c ↔ a = 0.04 ∧ b = 0 ∧ c*d = -0.04) ∧
    (∀ d : ℝ, d ≠ 0 → fits d 0.04 0 (-0.04/d)) ∧
    (∀ a b c : ℝ, fits 0.1 a b c ↔ a = 0.04 ∧ b = 0 ∧ c = -0.4) ∧
    (∀ a b c : ℝ, fits 0.01 a b c ↔ a = 0.04 ∧ b = 0 ∧ c = -4) := by
  have h (d a b c : ℝ) : fits d a b c ↔ a = 0.04 ∧ b = 0 ∧ c*d = -0.04 := by
    unfold fits
    constructor <;> rintro ⟨x,y,z⟩ <;> refine ⟨?_,?_,?_⟩ <;> linarith
  refine ⟨h,fun d hd => (h _ _ _ _).mpr ⟨rfl,rfl,div_mul_cancel₀ _ hd⟩,?_,?_⟩
  all_goals
    intro a b c
    rw [h]
    constructor <;> rintro ⟨x,y,z⟩ <;> exact ⟨x,y,by linarith⟩

end Arche.Lessons.Astra.ClaimsDevAnaPiecesMeshPaperLantern2.Plane
