import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevTopSheavesNerveImpossibleTriangle1.Ratios

/-- The three rescalings fit exactly when the cyclic product is one.
Arbitrary positive rescalings preserve this product. -/
theorem certificate (d12 d23 d31 : ℝ) (h12 : 0 < d12) (h23 : 0 < d23) (_h31 : 0 < d31) :
    ((∃ l1 l2 l3 : ℝ, 0 < l1 ∧ 0 < l2 ∧ 0 < l3 ∧
        d12 = l1/l2 ∧ d23 = l2/l3 ∧ d31 = l3/l1) ↔ d12*d23*d31 = 1) ∧
    (∀ l1 l2 l3 : ℝ, 0 < l1 → 0 < l2 → 0 < l3 →
      (d12*l2/l1)*(d23*l3/l2)*(d31*l1/l3) = d12*d23*d31) := by
  constructor
  · constructor
    · rintro ⟨l1,l2,l3,h1,h2,h3,rfl,rfl,rfl⟩
      field_simp
    · intro h
      refine ⟨1,1/d12,1/(d12*d23),one_pos,by positivity,by positivity,?_,?_,?_⟩
      · field_simp
      · field_simp
      · rw [div_one, eq_div_iff (mul_pos h12 h23).ne', mul_comm]
        exact h
  · intro l1 l2 l3 h1 h2 h3
    field_simp

end Arche.Lessons.Astra.ClaimsDevTopSheavesNerveImpossibleTriangle1.Ratios
