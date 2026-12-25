import Arche.Lessons.First.W3Natural.PowerMaps
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Data.Fin.VecNotation

set_option autoImplicit false

namespace Arche.Developments.RuleForEveryone.Claim2

/-!
Certificate for the claim `m2` of `dev.cat.natural.power-maps.a-rule-for-everyone`, stated in the pause
about two elements. Groups lie in any universe `u`. The free group on `a` and `b` is Mathlib's
`FreeGroup (Fin 2)`, whose elements are the cancelled words. `U` is the functor from groups to sets.
-/

open CategoryTheory
open Arche.Lessons.First.W3Natural.PowerMaps (U)

universe u

/-- The free group with the two generators `a` and `b`. -/
abbrev Words : Type := FreeGroup (Fin 2)

/-- The generator `a`. -/
def a : Words := FreeGroup.of 0
/-- The generator `b`. -/
def b : Words := FreeGroup.of 1

/-- The functor `G ↦ U(G) × U(G)`. A homomorphism works on both entries. -/
def Pairs : GrpCat.{u} ⥤ Type u where
  obj G := G × G
  map f := TypeCat.ofHom fun p => (f p.1, f p.2)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The word `w` in `x` and `y`: put `x` for `a` and `y` for `b`. -/
def put {G : Type u} [Group G] (x y : G) : Words →* G := FreeGroup.lift ![x, y]

theorem put_a {G : Type u} [Group G] (x y : G) : put x y a = x := FreeGroup.lift_apply_of
theorem put_b {G : Type u} [Group G] (x y : G) : put x y b = y := FreeGroup.lift_apply_of

/-- `put x y` is the only homomorphism that sends `a` to `x` and `b` to `y`. -/
theorem put_unique {G : Type u} [Group G] {x y : G} (h : Words →* G) (ha : h a = x) (hb : h b = y) :
    h = put x y := by
  refine FreeGroup.ext_hom _ _ fun i => ?_
  match i with
  | 0 => exact ha.trans (put_a x y).symm
  | 1 => exact hb.trans (put_b x y).symm

/-- The rule `(x, y) ↦ w(x, y)`. -/
def rule (w : Words) : Pairs.{u} ⟶ U.{u} where
  app G := TypeCat.ofHom fun p : G × G => put p.1 p.2 w
  naturality G H f := by
    ext p
    have h : f.hom.comp (put p.1 p.2) = put (f p.1) (f p.2) :=
      put_unique _ (congrArg f (put_a p.1 p.2)) (congrArg f (put_b p.1 p.2))
    exact (DFunLike.congr_fun h w).symm

/-- The free group in the universe `u`. -/
abbrev Free : GrpCat.{u} := GrpCat.of (ULift.{u} Words)

/-- The answer to the pair `(a, b)`. -/
def answer (α : Pairs.{u} ⟶ U.{u}) : Words :=
  ULift.down (α.app Free ((⟨a⟩, ⟨b⟩) : ULift.{u} Words × ULift.{u} Words))

/-- The answer for `x` and `y` is the same word in `x` and `y`. -/
theorem decided (α : Pairs.{u} ⟶ U.{u}) (G : GrpCat.{u}) (x y : G) :
    α.app G ((x, y) : G × G) = put x y (answer α) := by
  let h : Free.{u} ⟶ G := GrpCat.ofHom ((put x y).comp MulEquiv.ulift.toMonoidHom)
  have natural : α.app G ((put x y a, put x y b) : G × G) = put x y (answer α) :=
    ConcreteCategory.congr_hom (α.naturality h) ((⟨a⟩, ⟨b⟩) : ULift.{u} Words × ULift.{u} Words)
  rwa [put_a, put_b] at natural

/-- The answer of the rule `w` to `(a, b)` is `w` itself. -/
theorem answer_rule (w : Words) : answer (rule.{u} w) = w := by
  let up : Words →* ULift.{u} Words := MulEquiv.ulift.symm.toMonoidHom
  have h : up = put ⟨a⟩ ⟨b⟩ := put_unique up rfl rfl
  exact congrArg ULift.down (DFunLike.congr_fun h w).symm

/-- Claim `m2`. For `x`, `y` in any group exactly one homomorphism from the free group sends `a` to `x`
and `b` to `y`, and `w(x, y)` is the value of `w`. The rules `(x, y) ↦ w(x, y)` are natural, `w ↦ rule w` is
a bijection, and its inverse asks for the answer to `(a, b)`. The rules `x y`, `y x` and `x y x⁻¹ y⁻¹` belong to
the words `a b`, `b a` and `a b a⁻¹ b⁻¹`. -/
theorem certificate :
    (∀ (G : Type u) [Group G] (x y : G),
      ∃! h : Words →* G, h a = x ∧ h b = y) ∧
    (∀ (G : Type u) [Group G] (x y : G), put x y a = x ∧ put x y b = y) ∧
    (∀ (w : Words) (G : GrpCat.{u}) (x y : G), (rule w).app G ((x, y) : G × G) = put x y w) ∧
    Function.Bijective (rule.{u}) ∧
    (∀ α : Pairs.{u} ⟶ U.{u}, ∃! w : Words,
      ∀ (G : GrpCat.{u}) (x y : G), α.app G ((x, y) : G × G) = put x y w) ∧
    (∀ (α : Pairs.{u} ⟶ U.{u}) (G : GrpCat.{u}) (x y : G),
      α.app G ((x, y) : G × G) = put x y (answer α)) ∧
    ∀ (G : GrpCat.{u}) (x y : G),
      (rule (a * b)).app G ((x, y) : G × G) = x * y ∧
      (rule (b * a)).app G ((x, y) : G × G) = y * x ∧
      (rule (a * b * a⁻¹ * b⁻¹)).app G ((x, y) : G × G) = x * y * x⁻¹ * y⁻¹ := by
  have ext (α : Pairs.{u} ⟶ U.{u}) (w : Words)
      (h : ∀ (G : GrpCat.{u}) (x y : G), α.app G ((x, y) : G × G) = put x y w) : rule w = α := by
    ext G p
    exact (h G p.1 p.2).symm
  refine ⟨fun G _ x y => ⟨put x y, ⟨put_a x y, put_b x y⟩, fun h hh => put_unique h hh.1 hh.2⟩,
    fun G _ x y => ⟨put_a x y, put_b x y⟩, fun _ _ _ _ => rfl,
    ⟨Function.LeftInverse.injective answer_rule, fun α => ⟨answer α, ext α _ (decided α)⟩⟩,
    fun α => ⟨answer α, decided α, fun w hw => ?_⟩, decided, fun G x y => ⟨?_, ?_, ?_⟩⟩
  · rw [← ext α w hw, answer_rule]
  · change put x y (a * b) = _
    rw [map_mul, put_a, put_b]
  · change put x y (b * a) = _
    rw [map_mul, put_a, put_b]
  · change put x y (a * b * a⁻¹ * b⁻¹) = _
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, put_a, put_b]

end Arche.Developments.RuleForEveryone.Claim2
