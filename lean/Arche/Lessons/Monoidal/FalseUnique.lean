import Mathlib.CategoryTheory.FintypeCat
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

/-!
# Two monoidal structures on the category of finite sets
-/

namespace Arche.Lessons.Monoidal.FalseUnique

open CategoryTheory

universe u

/-- A bijection of finite sets as an isomorphism. -/
def bij {X Y : FintypeCat.{u}} (e : X ≃ Y) : X ≅ Y := FintypeCat.equivEquivIso e

/-- Step 1. The product `X × Y` with the unit `{*}`. -/
@[reducible] def product : MonoidalCategory FintypeCat.{u} where
  tensorObj X Y := FintypeCat.of (X × Y)
  tensorUnit := FintypeCat.of PUnit
  tensorHom f g := FintypeCat.homMk fun p => (f p.1, g p.2)
  whiskerLeft _ _ _ g := FintypeCat.homMk fun p => (p.1, g p.2)
  whiskerRight f _ := FintypeCat.homMk fun p => (f p.1, p.2)
  associator X Y Z := bij
    { toFun := fun p => (p.1.1, (p.1.2, p.2))
      invFun := fun p => ((p.1, p.2.1), p.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  leftUnitor X := bij
    { toFun := fun p => p.2
      invFun := fun x => (PUnit.unit, x)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rightUnitor X := bij
    { toFun := fun p => p.1
      invFun := fun x => (x, PUnit.unit)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  tensorHom_def _ _ := by apply FintypeCat.hom_ext; rintro ⟨x, y⟩; rfl
  id_tensorHom_id _ _ := by apply FintypeCat.hom_ext; rintro ⟨x, y⟩; rfl
  tensorHom_comp_tensorHom _ _ _ _ := by apply FintypeCat.hom_ext; rintro ⟨x, y⟩; rfl
  whiskerLeft_id _ _ := by apply FintypeCat.hom_ext; rintro ⟨x, y⟩; rfl
  id_whiskerRight _ _ := by apply FintypeCat.hom_ext; rintro ⟨x, y⟩; rfl
  associator_naturality _ _ _ := by apply FintypeCat.hom_ext; rintro ⟨⟨x, y⟩, z⟩; rfl
  leftUnitor_naturality _ := by apply FintypeCat.hom_ext; rintro ⟨_, x⟩; rfl
  rightUnitor_naturality _ := by apply FintypeCat.hom_ext; rintro ⟨x, _⟩; rfl
  pentagon _ _ _ _ := by apply FintypeCat.hom_ext; rintro ⟨⟨⟨w, x⟩, y⟩, z⟩; rfl
  triangle _ _ := by apply FintypeCat.hom_ext; rintro ⟨⟨x, _⟩, y⟩; rfl

/-- Step 1. The disjoint union `X ⊔ Y` with the unit `∅`. -/
@[reducible] def union : MonoidalCategory FintypeCat.{u} where
  tensorObj X Y := FintypeCat.of (X ⊕ Y)
  tensorUnit := FintypeCat.of PEmpty
  tensorHom f g := FintypeCat.homMk (Sum.map f g)
  whiskerLeft _ _ _ g := FintypeCat.homMk (Sum.map id g)
  whiskerRight f _ := FintypeCat.homMk (Sum.map f id)
  associator X Y Z := bij
    { toFun := Sum.elim (Sum.elim Sum.inl fun y => Sum.inr (Sum.inl y)) fun z => Sum.inr (Sum.inr z)
      invFun := Sum.elim (fun x => Sum.inl (Sum.inl x)) (Sum.elim (fun y => Sum.inl (Sum.inr y)) Sum.inr)
      left_inv := by rintro ((x | y) | z) <;> rfl
      right_inv := by rintro (x | y | z) <;> rfl }
  leftUnitor X := bij
    { toFun := Sum.elim PEmpty.elim id
      invFun := Sum.inr
      left_inv := by rintro (x | x); exacts [x.elim, rfl]
      right_inv := fun _ => rfl }
  rightUnitor X := bij
    { toFun := Sum.elim id PEmpty.elim
      invFun := Sum.inl
      left_inv := by rintro (x | x); exacts [rfl, x.elim]
      right_inv := fun _ => rfl }
  tensorHom_def _ _ := by apply FintypeCat.hom_ext; rintro (x | y) <;> rfl
  id_tensorHom_id _ _ := by apply FintypeCat.hom_ext; rintro (x | y) <;> rfl
  tensorHom_comp_tensorHom _ _ _ _ := by apply FintypeCat.hom_ext; rintro (x | y) <;> rfl
  whiskerLeft_id _ _ := by apply FintypeCat.hom_ext; rintro (x | y) <;> rfl
  id_whiskerRight _ _ := by apply FintypeCat.hom_ext; rintro (x | y) <;> rfl
  associator_naturality _ _ _ := by apply FintypeCat.hom_ext; rintro ((x | y) | z) <;> rfl
  leftUnitor_naturality _ := by apply FintypeCat.hom_ext; rintro (x | x); exacts [x.elim, rfl]
  rightUnitor_naturality _ := by apply FintypeCat.hom_ext; rintro (x | x); exacts [rfl, x.elim]
  pentagon _ _ _ _ := by apply FintypeCat.hom_ext; rintro (((w | x) | y) | z) <;> rfl
  triangle _ _ := by apply FintypeCat.hom_ext; rintro ((x | x) | y); exacts [rfl, x.elim, rfl]

/-- Step 2. For two sets with one element the products are not isomorphic. -/
theorem different : ¬ Nonempty (product.tensorObj (FintypeCat.of PUnit.{u + 1}) (FintypeCat.of PUnit) ≅
    union.tensorObj (FintypeCat.of PUnit) (FintypeCat.of PUnit)) := by
  rintro ⟨i⟩
  have e : PUnit.{u + 1} × PUnit.{u + 1} ≃ PUnit.{u + 1} ⊕ PUnit.{u + 1} :=
    FintypeCat.equivEquivIso.symm i
  have := Nat.card_congr e
  simp at this

/-- **cat.monoidal.false-unique.witness**. It is not true that two monoidal structures on one
category have isomorphic products. -/
theorem witness : ¬ ∀ (C : Type (u + 1)) [Category.{u} C] (M N : MonoidalCategory C) (X Y : C),
    Nonempty (M.tensorObj X Y ≅ N.tensorObj X Y) :=
  fun h => different (h FintypeCat.{u} product union _ _)

end Arche.Lessons.Monoidal.FalseUnique
