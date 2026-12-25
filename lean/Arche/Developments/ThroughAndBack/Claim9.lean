import Arche.Lessons.Category.Forget
import Arche.Lessons.First.W3Natural.Equivalences

set_option autoImplicit false

namespace Arche.Developments.ThroughAndBack.Claim9

/-!
Certificate for the claim `m9` of `dev.cat.natural.preserves.through-and-back`, stated in "What can be read
back". `forget GrpCat` is the functor from groups to sets that keeps the elements and the maps.
-/

open CategoryTheory

universe u

/-- The group `C = {1, -1}` in the universe `u`. -/
abbrev C : GrpCat.{u} := GrpCat.of (ULift.{u} ℤˣ)

/-- The exchange of the two elements of `C`. -/
def exchange : (forget GrpCat.{u}).obj C ⟶ (forget GrpCat.{u}).obj C :=
  TypeCat.ofHom fun x : C.{u} => ULift.up (-x.down)

/-- The exchange comes from no homomorphism, since `1` does not go to `1`. -/
theorem exchange_new (f : C.{u} ⟶ C) : (forget GrpCat.{u}).map f ≠ exchange := by
  intro h
  have a : f 1 = ULift.up (-1) := ConcreteCategory.congr_hom h (1 : C.{u})
  have b : f 1 = 1 := map_one f.hom
  exact absurd (congrArg ULift.down (b.symm.trans a)) (by decide)

/-- Claim `m9`. Different homomorphisms with the same ends have different maps. The exchange is a map of the
set of `C` that comes from no homomorphism, so the functor is not full. A one-to-one homomorphism can be
cancelled on the left; this is proved as in the text, from the same fact for sets and faithfulness. -/
theorem certificate :
    ((∀ (G H : GrpCat.{u}) (f g : G ⟶ H), f ≠ g → (forget GrpCat.{u}).map f ≠ (forget GrpCat.{u}).map g) ∧
      (forget GrpCat.{u}).Faithful) ∧
    ((exchange.{u} (1 : C.{u}) = ULift.up (-1) ∧ exchange.{u} (ULift.up (-1) : C.{u}) = (1 : C.{u})) ∧
      (∀ f : C.{u} ⟶ C, (forget GrpCat.{u}).map f ≠ exchange) ∧ ¬ (forget GrpCat.{u}).Full) ∧
    ∀ (G H : GrpCat.{u}) (f : G ⟶ H), Function.Injective f → Mono f := by
  have faithful : (forget GrpCat.{u}).Faithful := Arche.Forget.faithful
  refine ⟨⟨fun G H f g ne same => ne (faithful.map_injective same), faithful⟩,
    ⟨⟨rfl, ULift.ext (by decide)⟩, exchange_new, fun full => ?_⟩, fun G H f one => ?_⟩
  · obtain ⟨f, hf⟩ := full.map_surjective exchange
    exact exchange_new f hf
  · refine Arche.Lessons.First.W3Natural.Equivalences.mono_back (forget GrpCat.{u}) f ⟨fun g h same => ?_⟩
    ext x
    exact one (ConcreteCategory.congr_hom same x)

end Arche.Developments.ThroughAndBack.Claim9
