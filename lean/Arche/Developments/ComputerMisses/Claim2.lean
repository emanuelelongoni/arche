import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.Functor.Const

set_option autoImplicit false

namespace Arche.Developments.ComputerMisses.Claim2

/-!
Certificate for the claim `m2` of `dev.cat.adjunction.equivalence.what-a-computer-misses`, stated at "A small example shows how far this can go". `C ≌ D` is an equivalence of categories: two functors, and natural isomorphisms from the ways
there and back to the identity functors.
-/

open CategoryTheory

universe v₁ v₂ u₁ u₂

/-- From each object to each object there is exactly one arrow. -/
def OneArrowEach (C : Type u₁) [Category.{v₁} C] : Prop := ∀ X Y : C, ∃ f : X ⟶ Y, ∀ g : X ⟶ Y, g = f

/-- There is exactly one object. -/
def OneObject (C : Type u₁) : Prop := ∃ X : C, ∀ Y : C, Y = X

/-- There are exactly two objects. -/
def TwoObjects (C : Type u₁) : Prop := ∃ X Y : C, X ≠ Y ∧ ∀ Z : C, Z = X ∨ Z = Y

section

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- Two arrows between the same objects are equal. -/
theorem OneArrowEach.eq (h : OneArrowEach C) {X Y : C} (f g : X ⟶ Y) : f = g := by
  obtain ⟨k, hk⟩ := h X Y
  exact (hk f).trans (hk g).symm

/-- All objects are isomorphic. -/
theorem OneArrowEach.iso (h : OneArrowEach C) (X Y : C) : Nonempty (X ≅ Y) := by
  obtain ⟨f, -⟩ := h X Y
  obtain ⟨g, -⟩ := h Y X
  exact ⟨⟨f, g, h.eq _ _, h.eq _ _⟩⟩

/-- Every functor between two such categories with at least one object is full, faithful and reaches everything up
to isomorphism. -/
theorem isEquivalence (hC : OneArrowEach C) (hD : OneArrowEach D) (X : C) (F : C ⥤ D) : F.IsEquivalence where
  faithful := ⟨fun _ => hC.eq _ _⟩
  full := ⟨fun {Y Z} _ => ⟨(hC Y Z).choose, hD.eq _ _⟩⟩
  essSurj := ⟨fun Y => ⟨X, hD.iso _ Y⟩⟩

theorem equivalent (hC : OneArrowEach C) (hD : OneArrowEach D) (X : C) (Y : D) : Nonempty (C ≌ D) :=
  have := isEquivalence hC hD X ((Functor.const C).obj Y)
  ⟨((Functor.const C).obj Y).asEquivalence⟩

end

/-- The category with the objects `X` and exactly one arrow from each object to each object. -/
structure Points (X : Type) where
  /-- The object as an element of `X`. -/
  val : X

instance (X : Type) : Category (Points X) where
  Hom _ _ := Unit
  id _ := ()
  comp _ _ := ()

theorem points_one (X : Type) : OneArrowEach (Points X) := fun _ _ => ⟨(), fun _ => rfl⟩

/-- `𝓘`: two objects. -/
abbrev I : Type := Points Bool

/-- `𝓔`: a single object. -/
abbrev E : Type := Points Unit

theorem two_I : TwoObjects I := by
  refine ⟨⟨false⟩, ⟨true⟩, fun h => Bool.noConfusion (congrArg Points.val h), ?_⟩
  rintro ⟨_ | _⟩
  · exact .inl rfl
  · exact .inr rfl

theorem one_E : OneObject E := ⟨⟨()⟩, fun _ => rfl⟩

/-- Claim `m2`, for all categories `C` with two objects and `D` with one object that have exactly one arrow from
each object to each object. They are equivalent, and no functor in either direction matches the objects one to one.
There are such categories, `𝓘` and `𝓔`. -/
theorem certificate :
    (∀ (C : Type u₁) [Category.{v₁} C] (D : Type u₂) [Category.{v₂} D],
      TwoObjects C → OneArrowEach C → OneObject D → OneArrowEach D →
      Nonempty (C ≌ D) ∧ (∀ F : C ⥤ D, ¬ Function.Bijective F.obj) ∧
        ∀ F : D ⥤ C, ¬ Function.Bijective F.obj) ∧
    (TwoObjects I ∧ OneArrowEach I) ∧ OneObject E ∧ OneArrowEach E := by
  refine ⟨fun C _ D _ hC oneC hD oneD => ?_, ⟨two_I, points_one _⟩, one_E, points_one _⟩
  obtain ⟨X, Y, ne, -⟩ := hC
  obtain ⟨Z, only⟩ := hD
  refine ⟨equivalent oneC oneD X Z, fun F hF => ne (hF.1 ((only _).trans (only _).symm)), fun F hF => ne ?_⟩
  obtain ⟨A, hA⟩ := hF.2 X
  obtain ⟨B, hB⟩ := hF.2 Y
  rw [← hA, ← hB, only A, only B]

end Arche.Developments.ComputerMisses.Claim2
