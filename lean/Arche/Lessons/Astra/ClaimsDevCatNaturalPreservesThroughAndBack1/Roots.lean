import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevCatNaturalPreservesThroughAndBack1.Roots
open CategoryTheory
universe u v

lemma sends {G : Type u} {H : Type v} [Group G] [Group H]
    (f : G →* H) (x : G) (h : x^2 = 1) : (f x)^2 = 1 := by
  rw [← map_pow, h, map_one]

/-- All square roots of the identity, including the identity itself. -/
def I : GrpCat.{u} ⥤ Type u where
  obj G := {x : G // x^2 = 1}
  map f := TypeCat.ofHom fun x => ⟨f.hom x.val, sends f.hom x.val x.property⟩
  map_id _ := rfl
  map_comp _ _ := rfl

theorem certificate :
    (∀ {G : Type u} {H : Type v} [Group G] [Group H]
      (f : G →* H) (x : G), x^2 = 1 → (f x)^2 = 1) ∧
    (∀ G : GrpCat.{u}, I.obj G = {x : G // x^2 = 1}) ∧
    (∀ {G H : GrpCat.{u}} (f : G ⟶ H) (x : I.obj G),
      (I.map f x).val = f.hom x.val) ∧
    (∀ G : GrpCat.{u}, I.map (𝟙 G) = 𝟙 (I.obj G)) ∧
    (∀ {G H K : GrpCat.{u}} (f : G ⟶ H) (g : H ⟶ K),
      I.map (f ≫ g) = I.map f ≫ I.map g) :=
  ⟨fun f x => sends f x, fun _ => rfl, fun _ _ => rfl, I.map_id, I.map_comp⟩

end Arche.Lessons.Astra.ClaimsDevCatNaturalPreservesThroughAndBack1.Roots
