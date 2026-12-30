import Mathlib
open Filter Topology
namespace Arche.Lessons.Astra.ClaimsDevLingQuantityExceptionsThirtyPercentLocals1.Percent
variable {α : Type*} [DecidableEq α]
def Left (p : ℝ) (A B : Finset α) := ((A ∩ B).card : ℝ) = p * A.card
def Right (p : ℝ) (A B : Finset α) := ((A ∩ B).card : ℝ) = p * B.card

theorem certificate :
    (6:ℝ) = 15/100 * 40 ∧ (6:ℝ) = 30/100 * 20 ∧
    (∀ (p : ℝ) (A B : Finset α),
      (Left p A B ↔ Left p A (A ∩ B)) ∧
      (Right p A B ↔ Right p (A ∩ B) B)) ∧
    (∀ p : ℝ, 0 < p → p ≤ 1 → Nonempty α →
      ¬ ∀ A B : Finset α, Right p A B ↔ Right p A (A ∩ B)) := by
  refine ⟨by norm_num,by norm_num,?_,?_⟩
  · intro p A B
    simp [Left,Right]
  · rintro p hp _ ⟨x⟩ h
    simpa [Right, hp.ne', hp.ne] using h ∅ {x}
end Arche.Lessons.Astra.ClaimsDevLingQuantityExceptionsThirtyPercentLocals1.Percent
