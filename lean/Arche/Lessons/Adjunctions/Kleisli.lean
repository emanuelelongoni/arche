import Mathlib

open CategoryTheory CategoryTheory.Limits
noncomputable section
namespace Arche.Lessons.Adjunctions.Kleisli

variable {C : Type*} [Category* C] (T : CategoryTheory.Monad C)

/-- cat.adjunction.kleisli.proof: specialize the free adjunction to a free target. -/
def hat (X Y : C) : (X ⟶ T.obj Y) ≃ (T.free.obj X ⟶ T.free.obj Y) :=
  (T.adj.homEquiv X (T.free.obj Y)).symm

theorem formula {X Y : C} (f : X ⟶ T.obj Y) :
    (hat T X Y f).f = T.map f ≫ T.μ.app Y := by
  unfold hat CategoryTheory.Monad.adj
  rw [Adjunction.mkOfHomEquiv_homEquiv]
  rfl

theorem restrict {X Y : C} (h : T.free.obj X ⟶ T.free.obj Y) :
    (hat T X Y).symm h = T.η.app X ≫ h.f := by
  unfold hat CategoryTheory.Monad.adj
  rw [Adjunction.mkOfHomEquiv_homEquiv]
  rfl

def bullet {X Y Z : C} (f : X ⟶ T.obj Y) (g : Y ⟶ T.obj Z) :=
  f ≫ T.map g ≫ T.μ.app Z

/-- cat.adjunction.kleisli.proof: compare composites by restriction. -/
theorem comp {X Y Z : C} (f : X ⟶ T.obj Y) (g : Y ⟶ T.obj Z) :
    hat T X Z (bullet T f g) = hat T X Y f ≫ hat T Y Z g := by
  apply (hat T X Z).symm.injective
  rw [Equiv.symm_apply_apply, restrict, CategoryTheory.Monad.Algebra.comp_f]
  have first : T.η.app X ≫ (hat T X Y f).f = f := by
    exact (restrict T _).symm.trans ((hat T X Y).symm_apply_apply f)
  erw [← Category.assoc, first, formula]
  rfl

theorem identity (X : C) : hat T X X (T.η.app X) = 𝟙 _ := by
  apply CategoryTheory.Monad.Algebra.Hom.ext
  rw [formula]
  exact T.right_unit X

structure Obj (T : CategoryTheory.Monad C) where
  base : C

/-- cat.adjunction.kleisli.proof: transport the laws through the injective hat map. -/
instance category : Category (Obj T) where
  Hom X Y := X.base ⟶ T.obj Y.base
  id X := T.η.app X.base
  comp f g := bullet T f g
  id_comp := by
    intro X Y f
    apply (hat T X.base Y.base).injective
    rw [comp, identity, Category.id_comp]
  comp_id := by
    intro X Y f
    apply (hat T X.base Y.base).injective
    rw [comp, identity, Category.comp_id]
  assoc := by
    intro X Y Z W f g h
    apply (hat T X.base W.base).injective
    rw [comp, comp, comp, comp, Category.assoc]

/-- cat.adjunction.kleisli.proof: the free-algebra embedding. -/
def embedding : Obj T ⥤ T.Algebra where
  obj X := T.free.obj X.base
  map {X Y} f := hat T X.base Y.base f
  map_id X := identity T X.base
  map_comp f g := comp T f g

/-- cat.adjunction.kleisli.proof: restriction gives the inverse on every hom set. -/
def fullyFaithful : (embedding T).FullyFaithful where
  preimage {X Y} := (hat T X.base Y.base).symm
  map_preimage {X Y} := (hat T X.base Y.base).apply_symm_apply
  preimage_map {X Y} := (hat T X.base Y.base).symm_apply_apply
end Arche.Lessons.Adjunctions.Kleisli
