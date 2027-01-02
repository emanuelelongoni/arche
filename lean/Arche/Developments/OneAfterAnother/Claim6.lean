import Arche.Developments.OneAfterAnother.Claim5
import Mathlib.Basic.Real.Basic

set_option autoImplicit false

namespace Arche.Developments.OneAfterAnother.Claim6

open Arche.Lessons.Category.ConcreteCategories Claim5

universe v

/-!
Certificate for the claim `m6` of `dev.cat.products.arrows.one-after-another`, stated in "Two checks are
enough" and in the pause after it.

As in `Claim5`, `Adm A B f` says that the map `f` is allowed from `A` to `B`, `IsConcrete U Adm` is the
pair of checks of the text, and `FormsCategory U Adm` says that the allowed maps are the arrows of a
category in which arrows are composed as maps.
-/

/-- Claim `m6`. There is one object, with the set of real numbers, and the map `x ↦ 0` alone is allowed.
This is a category with exactly one arrow. The arrow is not the identity map, so the first check fails.
All sets with the bijective maps pass both checks and form a category. -/
theorem certificate :
    (let Adm := fun (_ _ : Unit) (f : ℝ → ℝ) => f = fun _ => 0;
      FormsCategory (fun _ : Unit => ℝ) Adm ∧
      (∃! f : Arrow (U := fun _ : Unit => ℝ) Adm () (), f.fn = fun _ => 0) ∧
      (∀ f : Arrow (U := fun _ : Unit => ℝ) Adm () (), f.fn = (fun _ => 0) ∧ f.fn ≠ fun x => x) ∧
      ¬ IsConcrete (fun _ : Unit => ℝ) Adm) ∧
    (let Adm := fun (A B : Type v) (f : A → B) => Function.Bijective f;
      IsConcrete (fun A : Type v => A) Adm ∧ FormsCategory (fun A : Type v => A) Adm) := by
  have ne : (fun _ : ℝ => (0 : ℝ)) ≠ fun x => x := fun h => zero_ne_one (congrFun h 1)
  refine ⟨⟨⟨{ id := fun _ => ⟨fun _ => 0, rfl⟩
              comp := fun f g => ⟨g.fn ∘ f.fn, by rw [g.adm]; rfl⟩
              id_comp := fun f => Arrow.eq fun x => by simp [f.adm]
              comp_id := fun f => Arrow.eq fun x => by simp [f.adm]
              assoc := fun _ _ _ => rfl }, fun _ _ _ _ _ => rfl⟩,
      ⟨⟨fun _ => 0, rfl⟩, rfl, fun f h => Arrow.eq (congrFun h)⟩,
      fun f => ⟨f.adm, fun h => ne (f.adm.symm.trans h)⟩, fun h => ne (h.one ()).symm⟩, ?_⟩
  have h : IsConcrete (fun A : Type v => A) (fun _ _ f => Function.Bijective f) :=
    ⟨fun _ => Function.bijective_id, fun _ _ _ _ _ hf hg => hg.comp hf⟩
  exact ⟨h, formsCategory h⟩

end Arche.Developments.OneAfterAnother.Claim6
