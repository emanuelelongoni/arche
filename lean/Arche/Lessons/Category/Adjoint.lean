import Mathlib.CategoryTheory.Functor.Category
import Mathlib.Logic.Equiv.Defs

/-!
# The unit from a natural family of hom-set bijections

In cat.adjoint.unit.proof, Lean's `f ≫ g` is the prose `g ∘ f`.
-/

set_option autoImplicit false

namespace Arche.Lessons.Category.Adjoint

open CategoryTheory

universe u₁ v₁ u₂ v₂

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- cat.adjoint.hom, definition with both naturality conditions. -/
structure HomAdjunction (F : C ⥤ D) (G : D ⥤ C) where
  /-- cat.adjoint.hom, the bijection at each pair of objects. -/
  transpose : ∀ (A : C) (B : D), (F.obj A ⟶ B) ≃ (A ⟶ G.obj B)
  /-- cat.adjoint.hom, condition 1, naturality in B. -/
  natural_right : ∀ {A : C} {B B' : D} (d : F.obj A ⟶ B) (h : B ⟶ B'),
    transpose A B' (d ≫ h) = transpose A B d ≫ G.map h
  /-- cat.adjoint.hom, condition 2, naturality in A. -/
  natural_left : ∀ {A A' : C} {B : D} (c : A ⟶ A') (d : F.obj A' ⟶ B),
    transpose A B (F.map c ≫ d) = c ≫ transpose A' B d

variable {F : C ⥤ D} {G : D ⥤ C} {A A' : C}

/-- cat.adjoint.unit.proof, step 1. Transpose the identity of FA. -/
def component (φ : HomAdjunction F G) (A : C) : A ⟶ G.obj (F.obj A) :=
  φ.transpose A (F.obj A) (𝟙 (F.obj A))

/-- cat.adjoint.unit.proof, step 2. Insert identities at either end of F(c). -/
theorem identities (F : C ⥤ D) (c : A ⟶ A') :
    𝟙 (F.obj A) ≫ F.map c = F.map c ≫ 𝟙 (F.obj A') := by
  calc
    _ = F.map c := Category.id_comp _
    _ = _ := by rw [Category.comp_id]

/-- cat.adjoint.unit.proof, step 3. Apply condition 1 at the identity of FA. -/
theorem transpose_left (φ : HomAdjunction F G) (c : A ⟶ A') :
    φ.transpose A (F.obj A') (𝟙 (F.obj A) ≫ F.map c) =
      component φ A ≫ G.map (F.map c) :=
  φ.natural_right (A := A) (𝟙 (F.obj A)) (F.map c)

/-- cat.adjoint.unit.proof, step 4. Apply condition 2 at the identity of FA'. -/
theorem transpose_right (φ : HomAdjunction F G) (c : A ⟶ A') :
    φ.transpose A (F.obj A') (F.map c ≫ 𝟙 (F.obj A')) = c ≫ component φ A' :=
  φ.natural_left c (𝟙 (F.obj A'))

/-- cat.adjoint.unit.proof, step 5. Apply the same function to equal arrows. -/
theorem square (φ : HomAdjunction F G) (c : A ⟶ A') :
    component φ A ≫ G.map (F.map c) = c ≫ component φ A' := by
  calc
    _ = φ.transpose A (F.obj A') (𝟙 (F.obj A) ≫ F.map c) := by rw [transpose_left]
    _ = φ.transpose A (F.obj A') (F.map c ≫ 𝟙 (F.obj A')) :=
      congrArg (φ.transpose A (F.obj A')) (identities F c)
    _ = _ := transpose_right φ c

/-- cat.adjoint.unit, whole statement from step 5 of cat.adjoint.unit.proof. -/
theorem unit_natural (φ : HomAdjunction F G) :
    (∀ {A A' : C} (c : A ⟶ A'), φ.transpose A (F.obj A) (𝟙 _) ≫ G.map (F.map c) =
      c ≫ φ.transpose A' (F.obj A') (𝟙 _)) ∧
    ∃ η : 𝟭 C ⟶ F ⋙ G, ∀ A : C, η.app A = φ.transpose A (F.obj A) (𝟙 (F.obj A)) := by
  let η : 𝟭 C ⟶ F ⋙ G :=
    { app := component φ
      naturality := fun _ _ c => by
        change c ≫ component φ _ = component φ _ ≫ G.map (F.map c)
        rw [← square φ c] }
  exact ⟨fun c => square φ c, η, fun _ => rfl⟩

end Arche.Lessons.Category.Adjoint
