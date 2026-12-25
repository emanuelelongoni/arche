import Arche.Lessons.Category.Universal
import Mathlib.Algebra.Category.Grp.Basic

set_option autoImplicit false

namespace Arche.Developments.TwelvePlaces.Claim8

/-!
Certificate for the claim `m8` of `dev.cat.product-examples.slice.twelve-places`, stated after "Does
everything fit into the sum?". `GrpCat` is the category of all groups with all homomorphisms, and `Type u`
that of sets with all maps.
-/

open CategoryTheory
open Arche.Lessons.Category.Universal (Coproduct)

universe u v

/-- Turn the two summands round. -/
theorem turn {C : Type u} [Category.{v} C] {X Y P : C} {i : X ⟶ P} {j : Y ⟶ P} (h : Coproduct i j) :
    Coproduct j i := fun S a b => by
  obtain ⟨m, hm, only⟩ := h S b a
  exact ⟨m, hm.symm, fun n hn => only n hn.symm⟩

/-- Groups: take the identity on `G` and the constant map on `H`. This gives a way back from the sum. -/
theorem group_first {G H P : GrpCat.{u}} {i : G ⟶ P} {j : H ⟶ P} (h : Coproduct i j) :
    Function.Injective i.hom := by
  obtain ⟨m, ⟨back, _⟩, _⟩ := h G (𝟙 G) (GrpCat.ofHom 1)
  have one (x : G) : m.hom (i.hom x) = x := congrArg (fun k : G ⟶ G => k.hom x) back
  exact Function.LeftInverse.injective one

/-- Sets: ask on `X` if an element is `x`, and answer anything on `Y`. -/
theorem set_first {X Y P : Type u} {i : X ⟶ P} {j : Y ⟶ P} (h : Coproduct i j) :
    Function.Injective fun x => i x := by
  intro x x' e
  obtain ⟨m, ⟨one, _⟩, _⟩ := h (ULift.{u} Prop) (↾fun z => ⟨z = x⟩) (↾fun _ => ⟨True⟩)
  have value (z : X) : (m (i z)).down = (z = x) := congrArg ULift.down (types_congr_hom one z)
  have e : i x = i x' := e
  have := (value x).symm.trans ((congrArg (fun p => (m p).down) e).trans (value x'))
  exact (this.mp rfl).symm

/-- Claim `m8`. For any sum of two groups among all groups, and for any sum of two sets, both maps into the
sum are one-to-one. -/
theorem certificate :
    (∀ {G H P : GrpCat.{u}} {i : G ⟶ P} {j : H ⟶ P}, Coproduct i j →
      Function.Injective i.hom ∧ Function.Injective j.hom) ∧
    ∀ {X Y P : Type u} {i : X ⟶ P} {j : Y ⟶ P}, Coproduct i j →
      (Function.Injective fun x => i x) ∧ Function.Injective fun y => j y :=
  ⟨fun h => ⟨group_first h, group_first (turn h)⟩, fun h => ⟨set_first h, set_first (turn h)⟩⟩

end Arche.Developments.TwelvePlaces.Claim8
