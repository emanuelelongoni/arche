import Mathlib.CategoryTheory.Iso

set_option autoImplicit false

namespace Arche.Developments.ThereAndBack.Claim3

open CategoryTheory

/-!
Certificate for the claim `m3` of `dev.cat.iso.concrete.there-and-back`, "What does one gain from an
isomorphism?". Mathlib's `u ≫ f` is the prose `f ∘ u`, first `u` and then `f`, and `inv f` is `f⁻¹`.
-/

/-- The claim `m3`. -/
theorem certificate {C : Type*} [Category* C] {A B : C} (f : A ⟶ B) [IsIso f] (X : C) :
    -- the arrows into A and into B, with the way back
    Function.Bijective (fun u : X ⟶ A => u ≫ f) ∧
    Function.LeftInverse (fun v : X ⟶ B => v ≫ inv f) (fun u : X ⟶ A => u ≫ f) ∧
    Function.RightInverse (fun v : X ⟶ B => v ≫ inv f) (fun u : X ⟶ A => u ≫ f) ∧
    -- the arrows out of B and out of A
    Function.Bijective (fun w : B ⟶ X => f ≫ w) := by
  have h1 : Function.LeftInverse (fun v : X ⟶ B => v ≫ inv f) (fun u : X ⟶ A => u ≫ f) := by
    intro u
    calc (u ≫ f) ≫ inv f = u ≫ (f ≫ inv f) := Category.assoc _ _ _
      _ = u := by rw [IsIso.hom_inv_id, Category.comp_id]
  have h2 : Function.RightInverse (fun v : X ⟶ B => v ≫ inv f) (fun u : X ⟶ A => u ≫ f) := by
    intro v
    calc (v ≫ inv f) ≫ f = v ≫ (inv f ≫ f) := Category.assoc _ _ _
      _ = v := by rw [IsIso.inv_hom_id, Category.comp_id]
  refine ⟨⟨h1.injective, h2.surjective⟩, h1, h2,
    Function.bijective_iff_has_inverse.2 ⟨fun w => inv f ≫ w, fun w => ?_, fun w => ?_⟩⟩
  · change inv f ≫ (f ≫ w) = w
    rw [← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
  · change f ≫ (inv f ≫ w) = w
    rw [← Category.assoc, IsIso.hom_inv_id, Category.id_comp]

end Arche.Developments.ThereAndBack.Claim3
