import Arche.Lessons.Astra.ClaimsDevTopNearnessPreordersArrowsBetweenPoints1.Remove
import Arche.Lessons.Astra.ClaimsDevTopNearnessPreordersArrowsBetweenPoints1.Rename

namespace Arche.Lessons.Astra.ClaimsDevTopNearnessPreordersArrowsBetweenPoints1.Arrows

/-- Both conclusions apply to every finite preorder, including the labelled sets
of size three and four. The count does not depend on choosing a distinct pair. -/
theorem certificate {X : Type*} [Finite X] (R : X → X → Prop) (h : IsPreorder X R) :
    (∀ x y, R x y → x ≠ y →
      (IsPreorder X (Remove.erasePair R x y) ↔ ¬ ∃ z, z ≠ x ∧ z ≠ y ∧ R x z ∧ R z y)) ∧
    Nat.card (Rename.renamings R) ∣ (Nat.card X).factorial :=
  ⟨Remove.criterion R h, Rename.count R h⟩

end Arche.Lessons.Astra.ClaimsDevTopNearnessPreordersArrowsBetweenPoints1.Arrows
