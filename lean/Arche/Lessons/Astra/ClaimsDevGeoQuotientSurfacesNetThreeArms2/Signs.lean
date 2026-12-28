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

theorem free (w t : ℂ) (hw : w ≠ 0) :
    ∃ x y : ℂ, x ≠ -x ∧ ∀ u v : ℂ,
      (u^2 = w ∧ u ≠ 0 ∧ v / u = t) ↔
      (u = x ∧ v = y) ∨ (u = -x ∧ v = -y) := by
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq w zero_lt_two
  have xn : x ≠ 0 := fun h => hw (by rw [← hx, h]; norm_num)
  refine ⟨x, t*x, fun h => xn (by linear_combination h / 2), ?_⟩
  intro u v
  constructor
  · rintro ⟨hu, hn, hv⟩
    rw [(div_eq_iff hn).mp hv]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hu.trans hx.symm) with e | e
    · exact Or.inl ⟨e, by rw [e]⟩
    · exact Or.inr ⟨e, by rw [e, mul_neg]⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp [hx, xn]

end Arche.Lessons.Astra.ClaimsDevGeoQuotientSurfacesNetThreeArms2.Signs

