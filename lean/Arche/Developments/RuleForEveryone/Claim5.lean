import Arche.Lessons.First.W3Natural.PowerMaps

set_option autoImplicit false

namespace Arche.Developments.RuleForEveryone.Claim5

/-!
Certificate for the claim `m5` of `dev.cat.natural.power-maps.a-rule-for-everyone`, stated in the answer to
"One element decides". Groups and sets lie in any universe `u`, and the operation of a group is written as
multiplication. So the group of the integers is `Z = ULift (Multiplicative ℤ)`, and `num k` is the number `k`
in it. `U` is the functor from groups to sets.
-/

open CategoryTheory
open Arche.Lessons.First.W3Natural.PowerMaps (U Z num value through through_one one_pow)

universe u

/-- The integers as an object of the category of groups. -/
abbrev integers : GrpCat.{u} := GrpCat.of Z.{u}

/-- The homomorphism `h_x : ℤ → G` with `h_x(1) = x`. -/
def h {G : GrpCat.{u}} (x : G) : integers ⟶ G := GrpCat.ofHom (through x)

theorem h_one {G : GrpCat.{u}} (x : G) : h x (num 1) = x := through_one x

/-- It is the only one. -/
theorem h_unique {G : GrpCat.{u}} (x : G) (k : integers ⟶ G) (hk : k (num 1) = x) : k = h x := by
  ext z
  have power : z = (num 1 : Z.{u}) ^ value z :=
    ULift.ext (congrArg Multiplicative.ofAdd (one_pow.{u} (value z)).symm)
  have left : k ((num 1 : Z.{u}) ^ value z) = k (num 1) ^ value z := map_zpow k.hom _ _
  rw [← power, hk] at left
  exact left

/-- `α_G(x) = F(h_x)(α_ℤ(1))`, by the square for `h_x`. -/
theorem decided {F : GrpCat.{u} ⥤ Type u} (α : U.{u} ⟶ F) (G : GrpCat.{u}) (x : G) :
    α.app G x = F.map (h x) (α.app integers (num 1)) := by
  have natural : α.app G (h x (num 1)) = F.map (h x) (α.app integers (num 1)) :=
    ConcreteCategory.congr_hom (α.naturality (h x)) (num 1)
  rwa [h_one] at natural

/-- The way back: `α_G(x) = F(h_x)(u)`. It is natural because `f ∘ h_x = h_{f(x)}`. -/
def back (F : GrpCat.{u} ⥤ Type u) (u : F.obj integers) : U.{u} ⟶ F where
  app G := TypeCat.ofHom fun x : G => F.map (h x) u
  naturality G H f := by
    ext x
    have same : h x ≫ f = h (f x) := h_unique _ _ (congrArg f (h_one x))
    change F.map (h (f x)) u = F.map f (F.map (h x) u)
    rw [← same, F.map_comp]
    rfl

/-- `h_1` is the identity of `ℤ`, so the way back followed by the way there gives `u` again. -/
theorem back_one (F : GrpCat.{u} ⥤ Type u) (u : F.obj integers) :
    (back F u).app integers (num 1) = u := by
  have same : h (num 1 : integers) = 𝟙 integers.{u} := (h_unique _ (𝟙 integers.{u}) rfl).symm
  change F.map (h (num 1 : integers)) u = u
  rw [same, F.map_id]
  rfl

/-- Claim `m5`. `h x` is the only homomorphism from `ℤ` that sends `1` to `x`. For every functor `F` from
groups to sets `α ↦ α_ℤ(1)` is a bijection from the natural transformations `U ⇒ F` to `F(ℤ)`, and
`α_G(x) = F(h_x)(α_ℤ(1))`; each `u` in `F(ℤ)` gives the transformation `x ↦ F(h_x)(u)`. For `F = U` this
is `x ↦ x ^ n`, where `n` is the integer `α_ℤ(1)`. -/
theorem certificate :
    (∀ (G : GrpCat.{u}) (x : G), h x (num 1) = x ∧ ∀ k : integers ⟶ G, k (num 1) = x → k = h x) ∧
    (∀ F : GrpCat.{u} ⥤ Type u,
      Function.Bijective (fun α : U.{u} ⟶ F => (α.app integers (num 1) : F.obj integers)) ∧
      (∀ (α : U.{u} ⟶ F) (G : GrpCat.{u}) (x : G),
        α.app G x = F.map (h x) (α.app integers (num 1))) ∧
      ∀ u : F.obj integers, ∃ α : U.{u} ⟶ F, α.app integers (num 1) = u ∧
        ∀ (G : GrpCat.{u}) (x : G), α.app G x = F.map (h x) u) ∧
    ∀ (α : U.{u} ⟶ U.{u}) (G : GrpCat.{u}) (x : G),
      α.app G x = x ^ value (α.app integers (num 1)) := by
  refine ⟨fun G x => ⟨h_one x, h_unique x⟩, fun F => ⟨⟨fun α β same => ?_, fun u => ⟨back F u, back_one F u⟩⟩,
    decided, fun u => ⟨back F u, back_one F u, fun _ _ => rfl⟩⟩, fun α G x => decided α G x⟩
  ext G x
  exact (decided α G x).trans ((congrArg (F.map (h x)) same).trans (decided β G x).symm)

end Arche.Developments.RuleForEveryone.Claim5
