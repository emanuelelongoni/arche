import Mathlib.Data.Set.Image

set_option autoImplicit false

namespace Arche.Developments.HowManyCoffees.Claim3

/-!
Certificate for the claim `m3` of `dev.alg.closure.adjoint-exists.how-many-coffees`, stated in the section
"Best answers that you have used already". `h '' A` is the image and `h ⁻¹' B` the inverse image.
-/

/-- The claim `m3`. -/
theorem certificate :
    (∀ (X Y : Type*) (h : X → Y) (A : Set X) (B C : Set Y),
      -- `h(A) ⊆ B` exactly when `A ⊆ h⁻¹(B)`
      (h '' A ⊆ B ↔ A ⊆ h ⁻¹' B) ∧
      -- `h⁻¹(C) ⊆ A` exactly when `C` lies in the set of all `y` whose preimages all lie in `A`
      (h ⁻¹' C ⊆ A ↔ C ⊆ {y | ∀ x, h x = y → x ∈ A})) ∧
    -- `C ∩ A ⊆ B` exactly when `C ⊆ (X \ A) ∪ B`
    ∀ (X : Type*) (A B C : Set X), C ∩ A ⊆ B ↔ C ⊆ (Set.univ \ A) ∪ B := by
  refine ⟨fun X Y h A B C => ⟨⟨fun k x hx => k ⟨x, hx, rfl⟩, ?_⟩, ?_, fun k x hx => k hx x rfl⟩,
    fun X A B C => ⟨fun k x hx => ?_, fun k x hx => ?_⟩⟩
  · rintro k _ ⟨x, hx, rfl⟩
    exact k hx
  · rintro k _ hy x rfl
    exact k hy
  · by_cases hA : x ∈ A
    · exact Or.inr (k ⟨hx, hA⟩)
    · exact Or.inl ⟨trivial, hA⟩
  · exact (k hx.1).resolve_left fun hn => hn.2 hx.2

end Arche.Developments.HowManyCoffees.Claim3
