import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic

set_option autoImplicit false

namespace Arche.Developments.WriteItOnce.Claim3

open CategoryTheory

/-!
Certificate for the claim `m3` of `dev.cat.universal.initial.write-it-once`, stated in the pause before
the section "Which category is it?".

`StructuredArrow A F` is the category of solutions `A ↓ F`: its objects are the pairs of an object `B`
of `D` and an arrow `f : A → F(B)`, and an arrow `h` from `(B, f)` to `(B', f')` is an arrow
`h.right : B → B'` of `D` with `F(h) ∘ f = f'`. In Lean `f ≫ g` is the prose `g ∘ f`.
-/

universe v₁ u₁ v₂ u₂

variable {D : Type u₁} [Category.{v₁} D] {C : Type u₂} [Category.{v₂} C] {F : D ⥤ C} {A : C}

/-- The step of the pause: from `F(k) ∘ u = v` it follows that `F(k⁻¹) ∘ v = u`. -/
theorem inverse_respects {X Y : D} {u : A ⟶ F.obj X} {v : A ⟶ F.obj Y} (k : X ≅ Y)
    (hk : u ≫ F.map k.hom = v) : v ≫ F.map k.inv = u := by
  rw [← hk, Category.assoc, ← F.map_comp, k.hom_inv_id, F.map_id, Category.comp_id]

/-- The claim `m3`. The first part says again what the arrows of the category of solutions are. -/
theorem certificate {B B' : D} (f : A ⟶ F.obj B) (f' : A ⟶ F.obj B') :
    (∀ h : B ⟶ B', (∃ k : StructuredArrow.mk f ⟶ StructuredArrow.mk f', k.right = h) ↔
      f ≫ F.map h = f') ∧
    ∀ h : StructuredArrow.mk f ⟶ StructuredArrow.mk f', IsIso h ↔ IsIso (C := D) h.right := by
  refine ⟨fun h => ⟨?_, fun e => ⟨StructuredArrow.homMk h e, rfl⟩⟩, fun h => ⟨?_, ?_⟩⟩
  · rintro ⟨k, rfl⟩
    exact StructuredArrow.w k
  · rintro ⟨l, h1, h2⟩
    exact ⟨l.right, congrArg (·.right) h1, congrArg (·.right) h2⟩
  · rintro ⟨l, h1, h2⟩
    have back : f' ≫ F.map l = f := inverse_respects ⟨h.right, l, h1, h2⟩ (StructuredArrow.w h)
    exact ⟨StructuredArrow.homMk l back, StructuredArrow.ext _ _ h1, StructuredArrow.ext _ _ h2⟩

end Arche.Developments.WriteItOnce.Claim3
