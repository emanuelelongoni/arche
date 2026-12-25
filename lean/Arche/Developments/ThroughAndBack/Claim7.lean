import Mathlib.CategoryTheory.Types.Basic
import Mathlib.CategoryTheory.Opposites
import Mathlib.Data.Set.Lattice.Image

set_option autoImplicit false

namespace Arche.Developments.ThroughAndBack.Claim7

/-!
Certificate for the claim `m7` of `dev.cat.natural.preserves.through-and-back`, stated in the answer to
"Forwards and backwards". `f '' A` is the set of all `f(a)` with `a` in `A`, and `f ⁻¹' B` is the set of all
`x` with `f(x)` in `B`. `(Type u)ᵒᵖ` is the category of sets with all arrows turned round.
-/

open CategoryTheory

universe u

/-- The subsets, with the images. -/
def images : Type u ⥤ Type u where
  obj X := Set X
  map f := TypeCat.ofHom fun A => f '' A
  map_id _ := congrArg TypeCat.ofHom (funext fun A : Set _ => Set.image_id A)
  map_comp f g := congrArg TypeCat.ofHom (funext fun A : Set _ => Set.image_comp g f A)

/-- The subsets, with the inverse images: a functor from the sets with all arrows turned round. -/
def inverseImages : (Type u)ᵒᵖ ⥤ Type u where
  obj X := Set X.unop
  map f := TypeCat.ofHom fun B => f.unop ⁻¹' B
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Claim `m7`, first as equations between subsets for sets of any size, then with the two functors. -/
theorem certificate :
    ((∀ (X : Type*) (A : Set X), id '' A = A) ∧
      ∀ (X Y Z : Type*) (f : X → Y) (g : Y → Z) (A : Set X), (g ∘ f) '' A = g '' (f '' A)) ∧
    ((∀ (Y : Type*) (B : Set Y), id ⁻¹' B = B) ∧
      ∀ (X Y Z : Type*) (f : X → Y) (g : Y → Z) (B : Set Z), (g ∘ f) ⁻¹' B = f ⁻¹' (g ⁻¹' B)) ∧
    (∀ (X Y : Type*) (f : X → Y) (B B' : Set Y), f ⁻¹' (B ∩ B') = f ⁻¹' B ∩ f ⁻¹' B') ∧
    (∀ (X Y : Type*) (f : X → Y) (a b : X), a ≠ b → f a = f b →
      ({a} ∩ {b} : Set X) = ∅ ∧ f '' {a} = {f a} ∧ f '' {b} = {f a} ∧
        f '' ({a} ∩ {b}) ≠ f '' {a} ∩ f '' {b}) ∧
    (∃ F : Type u ⥤ Type u, ∃ value : ∀ X, F.obj X = Set X,
      ∀ (X Y : Type u) (f : X ⟶ Y) (A : F.obj X), cast (value Y) (F.map f A) = f '' cast (value X) A) ∧
    ∃ F : (Type u)ᵒᵖ ⥤ Type u, ∃ value : ∀ X : Type u, F.obj (Opposite.op X) = Set X,
      ∀ (X Y : Type u) (f : X ⟶ Y) (B : F.obj (Opposite.op Y)),
        cast (value X) (F.map f.op B) = f ⁻¹' cast (value Y) B := by
  refine ⟨⟨fun _ => Set.image_id, fun _ _ _ f g => Set.image_comp g f⟩,
    ⟨fun _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩, fun _ _ _ _ _ => rfl, fun X Y f a b ne same => ?_,
    ⟨images, fun _ => rfl, fun _ _ _ _ => rfl⟩, ⟨inverseImages, fun _ => rfl, fun _ _ _ _ => rfl⟩⟩
  have none : ({a} ∩ {b} : Set X) = ∅ := Set.singleton_inter_eq_empty.mpr ne
  refine ⟨none, Set.image_singleton, by rw [Set.image_singleton, same], fun h => ?_⟩
  rw [none, Set.image_empty, Set.image_singleton, Set.image_singleton, ← same, Set.inter_self] at h
  exact (Set.singleton_nonempty (f a)).ne_empty h.symm

end Arche.Developments.ThroughAndBack.Claim7
