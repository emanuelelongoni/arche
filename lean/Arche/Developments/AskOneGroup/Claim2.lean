import Arche.Lessons.First.W3Universal.Questions
import Arche.Lessons.First.W3Universal.Represented

set_option autoImplicit false

namespace Arche.Developments.AskOneGroup.Claim2

/-!
Certificate for the claim `m2` of `dev.cat.universal.represented.ask-one-group`, stated in the section
"What can one make of an answer?". `pairs` is the functor of the commuting pairs, `pairs.obj B` is
`{(b, c) | b c = c b}`, and `U` is the functor of the elements. `Z` is the group of the integers, `num m` the
integer `m` in it, and `basis` the pair `((1, 0), (0, 1))` in `Z × Z`. Groups lie in any universe `u`, and
their operation is written as multiplication.
-/

open CategoryTheory
open Arche.Lessons.First.W3Natural.PowerMaps
open Arche.Lessons.First.W3Universal.Arrows (IsUniversalElement)
open Arche.Lessons.First.W3Universal.Questions
open Arche.Lessons.First.W3Universal.Represented (theta theta_one iso_iff)

universe u v w

/-- If `X` with `x` is a universal element of `F`, the natural transformations from `F` to `G` correspond to
the elements of `G(X)`: each is known by its value at `x`, and every value occurs. -/
theorem rules_bijective {D : Type w} [Category.{v} D] {F : D ⥤ Type v} (G : D ⥤ Type v) {X : D}
    {x : F.obj X} (hx : IsUniversalElement F X x) :
    Function.Bijective fun α : F ⟶ G => α.app X x := by
  constructor
  · intro α β h
    ext B b
    obtain ⟨k, rfl, -⟩ := hx B b
    have a : α.app B (F.map k x) = G.map k (α.app X x) := ConcreteCategory.congr_hom (α.naturality k) x
    have a' : β.app B (F.map k x) = G.map k (β.app X x) := ConcreteCategory.congr_hom (β.naturality k) x
    exact a.trans ((congrArg (G.map k) h).trans a'.symm)
  · intro y
    have := (iso_iff F X x).2 hx
    refine ⟨inv (theta F X x) ≫ theta G X y, ?_⟩
    have h : theta F X x ≫ inv (theta F X x) ≫ theta G X y = theta G X y := by simp
    have h' := ConcreteCategory.congr_hom (NatTrans.congr_app h X) (𝟙 X)
    have e : (inv (theta F X x) ≫ theta G X y).app X ((theta F X x).app X (𝟙 X)) = y :=
      h'.trans (theta_one G X y)
    rwa [theta_one] at e

/-- The rule `(b, c) ↦ b ^ m c ^ n`. -/
def rule (m n : ℤ) : pairs.{u} ⟶ U.{u} where
  app B := TypeCat.ofHom fun p => p.1.1 ^ m * p.1.2 ^ n
  naturality B C f := by
    ext p
    change f.hom p.1.1 ^ m * f.hom p.1.2 ^ n = f.hom (p.1.1 ^ m * p.1.2 ^ n)
    rw [map_mul, map_zpow, map_zpow]

/-- The rule of `(m, n)` answers the pair `((1, 0), (0, 1))` with `(m, n)`. -/
theorem rule_basis (m n : ℤ) :
    (rule.{u} m n).app (GrpCat.of (Z.{u} × Z.{u})) basis = (num m, num n) :=
  (known_pair (MonoidHom.id (Z.{u} × Z.{u})) rfl rfl (num m, num n)).symm

/-- Claim `m2`. For each pair `(m, n)` the maps `(b, c) ↦ b ^ m c ^ n` are a natural transformation from the
commuting pairs to the elements, every natural transformation is of this form for exactly one pair
`(m, n)`, and `(m, n)` is its answer for the pair `((1, 0), (0, 1))` in `Z × Z`. -/
theorem certificate :
    (∀ m n : ℤ, ∃ α : pairs.{u} ⟶ U.{u}, ∀ (B : GrpCat.{u}) (p : pairs.obj B),
      α.app B p = p.1.1 ^ m * p.1.2 ^ n) ∧
    (∀ α : pairs.{u} ⟶ U.{u}, ∃! q : ℤ × ℤ, ∀ (B : GrpCat.{u}) (p : pairs.obj B),
      α.app B p = p.1.1 ^ q.1 * p.1.2 ^ q.2) ∧
    ∀ (α : pairs.{u} ⟶ U.{u}) (m n : ℤ),
      (∀ (B : GrpCat.{u}) (p : pairs.obj B), α.app B p = p.1.1 ^ m * p.1.2 ^ n) ↔
        α.app (GrpCat.of (Z.{u} × Z.{u})) basis = (num m, num n) := by
  have third : ∀ (α : pairs.{u} ⟶ U.{u}) (m n : ℤ),
      (∀ (B : GrpCat.{u}) (p : pairs.obj B), α.app B p = p.1.1 ^ m * p.1.2 ^ n) ↔
        α.app (GrpCat.of (Z.{u} × Z.{u})) basis = (num m, num n) := by
    refine fun α m n => ⟨fun h => (h _ basis).trans (rule_basis m n), fun h B p => ?_⟩
    rw [(rules_bijective U pairs_universal).1 (h.trans (rule_basis m n).symm)]
    rfl
  refine ⟨fun m n => ⟨rule m n, fun _ _ => rfl⟩, fun α => ?_, third⟩
  let z : Z.{u} × Z.{u} := α.app (GrpCat.of (Z.{u} × Z.{u})) basis
  refine ⟨(value z.1, value z.2), (third α _ _).2 rfl, fun q hq => ?_⟩
  have h : z = (num q.1, num q.2) := (third α _ _).1 hq
  rw [h]
  rfl

end Arche.Developments.AskOneGroup.Claim2
