import Arche.Lessons.Category.ConcreteCategories
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Topology.Continuous

set_option autoImplicit false

namespace Arche.Developments.OneAfterAnother.Claim5

open Arche.Lessons.Category.Thin Arche.Lessons.Category.ConcreteCategories

universe u v

/-!
Certificate for the claim `m5` of `dev.cat.products.arrows.one-after-another`, stated in "Two checks are
enough", its list, and the pause after it.

There are objects `Ob`, each object `A` has a set `U A`, and `Adm A B f` says that the map `f` from `U A`
to `U B` is allowed from `A` to `B`. `IsConcrete U Adm` is the pair of checks of the text: each identity
map is allowed, and with two maps the composite is allowed. `Arrow Adm A B` is the type of allowed maps
from `A` to `B`. `CatOn Hom` is the data and laws of a category whose arrows are given by `Hom`;
`K.comp f g` is first `f`, then `g`.
-/

/-- The objects and the allowed maps form a category in which arrows are composed as maps. Which arrows
are the identities is not prescribed. -/
def FormsCategory {Ob : Type u} (U : Ob → Type v) (Adm : ∀ A B : Ob, (U A → U B) → Prop) : Prop :=
  ∃ K : CatOn (Arrow Adm), ∀ (A B C : Ob) (f : Arrow Adm A B) (g : Arrow Adm B C),
    (K.comp f g).fn = g.fn ∘ f.fn

/-- The two checks are enough. -/
theorem formsCategory {Ob : Type u} {U : Ob → Type v} {Adm : ∀ A B : Ob, (U A → U B) → Prop}
    (h : IsConcrete U Adm) : FormsCategory U Adm :=
  ⟨cat h, fun _ _ _ _ _ => rfl⟩

/-- Claim `m5`. `Ob` is any choice of groups, vector spaces, ordered sets or spaces. Homomorphisms, linear
maps, maps that keep the order and continuous maps contain the identity maps and with two maps their
composite, and so they form a category. All sets with the maps that are not one-to-one do not: each
identity map is one-to-one, and a set with a single element has no map to itself that is not. -/
theorem certificate :
    (∀ (Ob : Type u) (G : Ob → Type v) [∀ A, Group (G A)],
      let Adm := fun (A B : Ob) (f : G A → G B) => ∀ x y, f (x * y) = f x * f y
      IsConcrete G Adm ∧ FormsCategory G Adm) ∧
    (∀ (k : Type*) [Field k] (Ob : Type u) (V : Ob → Type v) [∀ A, AddCommGroup (V A)]
      [∀ A, Module k (V A)],
      let Adm := fun (A B : Ob) (f : V A → V B) =>
        (∀ x y, f (x + y) = f x + f y) ∧ ∀ (c : k) x, f (c • x) = c • f x
      IsConcrete V Adm ∧ FormsCategory V Adm) ∧
    (∀ (Ob : Type u) (P : Ob → Type v) [∀ A, Preorder (P A)],
      let Adm := fun (A B : Ob) (f : P A → P B) => ∀ x y, x ≤ y → f x ≤ f y
      IsConcrete P Adm ∧ FormsCategory P Adm) ∧
    (∀ (Ob : Type u) (X : Ob → Type v) [∀ A, TopologicalSpace (X A)],
      let Adm := fun (A B : Ob) (f : X A → X B) => ∀ W : Set (X B), IsOpen W → IsOpen (f ⁻¹' W)
      IsConcrete X Adm ∧ FormsCategory X Adm ∧ ∀ A B f, Adm A B f ↔ Continuous f) ∧
    ((∀ A : Type v, Function.Injective (fun x : A => x)) ∧
      (∀ (A : Type v) [Subsingleton A] (f : A → A), Function.Injective f) ∧
      ¬ FormsCategory (fun A : Type v => A) (fun _ _ f => ¬ Function.Injective f)) := by
  refine ⟨fun Ob G _ => ?_, fun k _ Ob V _ _ => ?_, fun Ob P _ => ?_, fun Ob X _ => ?_,
    fun A => Function.injective_id, fun A _ f => Function.injective_of_subsingleton f, ?_⟩
  · have h : IsConcrete G (fun A B f => ∀ x y, f (x * y) = f x * f y) :=
      ⟨fun _ _ _ => rfl, fun _ _ _ f g hf hg x y => (congrArg g (hf x y)).trans (hg _ _)⟩
    exact ⟨h, formsCategory h⟩
  · have h : IsConcrete V (fun A B f =>
        (∀ x y, f (x + y) = f x + f y) ∧ ∀ (c : k) x, f (c • x) = c • f x) :=
      ⟨fun _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩, fun _ _ _ f g hf hg =>
        ⟨fun x y => (congrArg g (hf.1 x y)).trans (hg.1 _ _),
          fun c x => (congrArg g (hf.2 c x)).trans (hg.2 _ _)⟩⟩
    exact ⟨h, formsCategory h⟩
  · have h : IsConcrete P (fun A B f => ∀ x y, x ≤ y → f x ≤ f y) :=
      ⟨fun _ _ _ h => h, fun _ _ _ _ _ hf hg x y h => hg _ _ (hf x y h)⟩
    exact ⟨h, formsCategory h⟩
  · have h : IsConcrete X (fun A B f => ∀ W : Set (X B), IsOpen W → IsOpen (f ⁻¹' W)) :=
      ⟨fun _ _ h => h, fun _ _ _ _ _ hf hg W h => hf _ (hg W h)⟩
    exact ⟨h, formsCategory h, fun _ _ _ => continuous_def.symm⟩
  · rintro ⟨K, -⟩
    exact (K.id PUnit.{v + 1}).adm (Function.injective_of_subsingleton _)

end Arche.Developments.OneAfterAnother.Claim5
