import Mathlib

set_option autoImplicit false
namespace Arche.Lessons.Astra.ClaimsDevGeoQuotientSurfacesNetThreeArms2.Signs

theorem same :
    (∀ x y : ℂ, (-x)^2 + (-y)^2 = x^2 + y^2) ∧
    (¬ ∀ x y : ℂ, -x + -y = x + y) ∧
    (∀ x y : ℂ, (-x)^3 * (-y) = x^3 * y) ∧
    (¬ ∀ x y : ℂ, (-x)^2 * (-y) = x^2 * y) ∧
    (∀ x y : ℂ, x ≠ 0 → (-y) / (-x) = y / x) := by
  refine ⟨by intros; ring, fun h => ?_, by intros; ring, fun h => ?_, by simp⟩
  · have := h 1 0
    norm_num at this
  · have := h 1 1
    norm_num at this

end Arche.Lessons.Astra.ClaimsDevGeoQuotientSurfacesNetThreeArms2.Signs

