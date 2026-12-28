import Mathlib

set_option autoImplicit false
namespace Arche.Lessons.Astra.ClaimsDevTopCohomologyDualityMillsAndStreams2.Dimensions
noncomputable section

/-- Filter the six proposed Euler numbers by the surface duality constraint.
The three admissible dimensions are realized by genera zero, one and two. -/
theorem whichNumbers (χ : ℤ)
    (option : χ = 4 ∨ χ = 2 ∨ χ = 1 ∨ χ = 0 ∨ χ = -2 ∨ χ = -3) :
    ((∃ b : ℕ, Even b ∧ χ = 1 - (b : ℤ) + 1) ↔ χ = 2 ∨ χ = 0 ∨ χ = -2) ∧
    ((χ = 2 ∨ χ = 0 ∨ χ = -2) ↔ ∃ g : ℕ, g ≤ 2 ∧ χ = 2 - 2 * (g : ℤ)) := by
  constructor
  · constructor
    · rintro ⟨b, ⟨k, hk⟩, h⟩
      omega
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, by decide, by norm_num⟩
      · exact ⟨2, even_two, by norm_num⟩
      · exact ⟨4, by decide, by norm_num⟩
  · constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, by decide, by norm_num⟩
      · exact ⟨1, by decide, by norm_num⟩
      · exact ⟨2, by decide, by norm_num⟩
    · rintro ⟨g, hg, h⟩
      omega

end
end Arche.Lessons.Astra.ClaimsDevTopCohomologyDualityMillsAndStreams2.Dimensions
