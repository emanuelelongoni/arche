import Mathlib.CategoryTheory.Action
import Mathlib.CategoryTheory.Category.Preorder

set_option autoImplicit false

namespace Arche.Developments.ThroughAndBack.Claim3

/-!
Certificate for the claim `m3` of `dev.cat.natural.preserves.through-and-back`, stated in "From order to
order" and "From a group to the sets". A preordered set is read as a category by Mathlib's instance, with
one arrow `a ⟶ b` if `a ≤ b` and none otherwise. The category with one object of a group is `SingleObj G`,
in which the composite `h ≫ g` is `gh`, and `Type u` is the category of sets.
-/

open CategoryTheory

universe u v

/-- The functors from `G` to the sets, and the sets with an action of `G`. -/
def functorsActions (G : Type v) [Group G] :
    (SingleObj G ⥤ Type u) ≃ (X : Type u) × MulAction G X where
  toFun F := ⟨F.obj (SingleObj.star G),
    { smul := fun g x => F.map (X := SingleObj.star G) (Y := SingleObj.star G) g x
      one_smul := fun x => ConcreteCategory.congr_hom (F.map_id (SingleObj.star G)) x
      mul_smul := fun g h x => ConcreteCategory.congr_hom
        (F.map_comp (X := SingleObj.star G) (Y := SingleObj.star G) (Z := SingleObj.star G) h g) x }⟩
  invFun p := letI := p.2; actionAsFunctor G p.1
  left_inv _ := rfl
  right_inv _ := rfl

/-- Claim `m3`. (a) Between two elements there is at most one arrow, and there is one exactly if `a ≤ b`.
(b) Each functor between preordered sets keeps the order on the objects, and each map that keeps the order
comes from exactly one functor. (c) The functors from `G` to the sets correspond one to one to the sets with
an action: `F` goes to the set `F(⋆)`, and the action of `G` on `X` belongs to the functor that sends the one
object to `X` and `g` to `x ↦ g • x`. -/
theorem certificate :
    (∀ (P : Type u) [Preorder P] (a b : P), Subsingleton (a ⟶ b) ∧ (Nonempty (a ⟶ b) ↔ a ≤ b)) ∧
    (∀ (P : Type u) (Q : Type v) [Preorder P] [Preorder Q],
      (∀ (F : P ⥤ Q) (a b : P), a ≤ b → F.obj a ≤ F.obj b) ∧
      ∀ f : P → Q, (∀ a b, a ≤ b → f a ≤ f b) → ∃! F : P ⥤ Q, ∀ a, F.obj a = f a) ∧
    ∀ (G : Type v) [Group G], ∃ e : (SingleObj G ⥤ Type u) ≃ (X : Type u) × MulAction G X,
      (∀ F, (e F).1 = F.obj (SingleObj.star G)) ∧
      ∀ (X : Type u) (a : MulAction G X),
        e.symm ⟨X, a⟩ = actionAsFunctor G X ∧ (actionAsFunctor G X).obj (SingleObj.star G) = X ∧
        ∀ g : G, (actionAsFunctor G X).map (X := SingleObj.star G) (Y := SingleObj.star G) g =
          TypeCat.ofHom fun x : X => g • x := by
  refine ⟨fun P _ a b => ⟨inferInstance, ⟨fun ⟨h⟩ => leOfHom h, fun h => ⟨homOfLE h⟩⟩⟩,
    fun P Q _ _ => ⟨fun F a b h => leOfHom (F.map (homOfLE h)), fun f hf => ?_⟩,
    fun G _ => ⟨functorsActions G, fun _ => rfl, fun _ _ => ⟨rfl, rfl, fun _ => rfl⟩⟩⟩
  refine ⟨{ obj := f, map := fun h => homOfLE (hf _ _ (leOfHom h)) }, fun _ => rfl, fun F hF => ?_⟩
  exact CategoryTheory.Functor.ext hF fun _ _ _ => Subsingleton.elim _ _

end Arche.Developments.ThroughAndBack.Claim3
