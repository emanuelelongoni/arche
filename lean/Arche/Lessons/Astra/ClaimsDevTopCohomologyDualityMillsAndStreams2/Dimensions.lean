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

open Finset

theorem dimensionFromCount {F E : Type*} (faces : Finset F) (edges : Finset E)
    (inc : F → E → Prop) [∀ f e, Decidable (inc f e)]
    (triangles : ∀ f ∈ faces, (edges.bipartiteAbove inc f).card = 3)
    (closed : ∀ e ∈ edges, (faces.bipartiteBelow inc e).card = 2)
    (V b : ℕ) (vertices : V = 12) (fields : faces.card = 40)
    (euler : (V : ℤ) - edges.card + faces.card = 1 - (b : ℤ) + 1) :
    edges.card = 60 ∧ b = 10 := by
  have count := card_mul_eq_card_mul inc triangles closed
  omega

/-- Apply the complementary-degree dimension theorem in dimension three. -/
theorem dimensionThree (b c : ℕ → ℕ)
    (connected : b 0 = 1) (first : b 1 = 3)
    (partners : ∀ i ≤ 3, b i = b (3 - i))
    (euler : (c 0 : ℤ) - c 1 + c 2 - c 3 = (b 0 : ℤ) - b 1 + b 2 - b 3) :
    b 2 = 3 ∧ b 3 = 1 ∧ (c 0 : ℤ) - c 1 + c 2 - c 3 = 0 := by
  have h₂ : b 1 = b 2 := partners 1 (by decide)
  have h₃ : b 0 = b 3 := partners 0 (by decide)
  omega

end
end Arche.Lessons.Astra.ClaimsDevTopCohomologyDualityMillsAndStreams2.Dimensions
