import Arche.Lessons.Places.Quartic

namespace Arche.Lessons.Astra.ClaimsDevNtPlacesQuarticOneSignTooMany1.Pair

/-- Dehomogenise the rational pair, and construct the pair over any field. -/
theorem certificate :
    (∀ x y u w : ℚ, (x,y,u,w) ≠ (0,0,0,0) →
      2*y^2 = u^2 - 17*w^2 → u*w = x^2 →
      w ≠ 0 ∧ 2*(y/w)^2 = (x/w)^4 - 17) ∧
    (∀ (K : Type*) [Field K] (x y z : K), (x,y,z) ≠ (0,0,0) →
      2*y^2 = x^4 - 17*z^4 →
      (x*z,y,x^2,z^2) ≠ (0,0,0,0) ∧
      2*y^2 = (x^2)^2 - 17*(z^2)^2 ∧ x^2*z^2 = (x*z)^2) := by
  constructor
  · intro x y u w ne h e
    have hw : w ≠ 0 := by
      intro hw
      subst w
      have hx : x = 0 := by simpa using e.symm
      obtain ⟨hy, hu⟩ := Places.Quartic.noRootTwo (y := y) (u := u) (by simpa using h)
      exact ne (by simp [hx, hy, hu])
    refine ⟨hw, ?_⟩
    have r : u/w = (x/w)^2 := by field_simp; linear_combination e
    rw [show (x/w)^4 = (u/w)^2 by rw [r]; ring]
    field_simp
    linear_combination h
  · intro K _ x y z ne h
    refine ⟨fun eq => ne ?_, by linear_combination h, by ring⟩
    simp only [Prod.mk.injEq, pow_eq_zero_iff two_ne_zero] at eq ⊢
    exact ⟨eq.2.2.1, eq.2.1, eq.2.2.2⟩

end Arche.Lessons.Astra.ClaimsDevNtPlacesQuarticOneSignTooMany1.Pair
