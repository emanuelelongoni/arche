import Arche.Lessons.First.W3Universal.Questions

set_option autoImplicit false

namespace Arche.Developments.AskOneGroup.Claim3

/-!
Certificate for the claim `m3` of `dev.cat.universal.represented.ask-one-group`, stated in the problem "The
question for squares". Groups lie in any universe `u`, and their operation is written as multiplication.
`Zmod n` is the group `Z/n`, and `cls n k` is the class of `k` in it.
-/

open CategoryTheory
open Arche.Lessons.First.W3Universal.Arrows (IsUniversalElement)
open Arche.Lessons.First.W3Universal.Questions (Zmod cls cls_eq cls_power cls_surjective exists_modHom
  cls_root)

universe u

/-- The functor that sends a group `B` to the set `{c² | c ∈ B}` of its squares, and a homomorphism `f` to
the map `b ↦ f(b)`. -/
def squares : GrpCat.{u} ⥤ Type u where
  obj B := {b : B // ∃ c : B, b = c ^ 2}
  map f := TypeCat.ofHom fun b => ⟨f.hom b.1, by
    obtain ⟨c, hc⟩ := b.2
    exact ⟨f.hom c, by rw [hc, map_pow]⟩⟩

theorem cls_zero (n : ℕ) : cls.{u} n 0 = 1 := by rw [cls_power, zpow_zero]

/-- Claim `m3`. No group `X` with a square `x` in it is a universal element of the functor of the squares. -/
theorem certificate :
    ¬ ∃ (X : GrpCat.{u}) (x : squares.obj X), IsUniversalElement squares X x := by
  rintro ⟨X, ⟨x, y, hy⟩, universal⟩
  -- every homomorphism from `X` to `Z/2` sends `x` to the neutral element, so there is only one
  have kill (h : X ⟶ GrpCat.of (Zmod.{u} 2)) : h.hom x = 1 := by
    obtain ⟨k, hk⟩ := cls_surjective 2 (h.hom y)
    rw [hy, map_pow, hk, cls_power, ← zpow_natCast, zpow_comm, zpow_natCast, cls_root, one_zpow]
  have only (h h' : X ⟶ GrpCat.of (Zmod.{u} 2)) : h = h' :=
    (universal (GrpCat.of (Zmod.{u} 2)) ⟨1, 1, (one_pow 2).symm⟩).unique
      (Subtype.ext (kill h)) (Subtype.ext (kill h'))
  -- the square `2` in `Z/4`
  have two : cls.{u} 4 2 = cls 4 1 ^ 2 := by rw [cls_power, ← zpow_natCast]; rfl
  obtain ⟨h, hh, -⟩ := universal (GrpCat.of (Zmod.{u} 4)) ⟨cls 4 2, cls 4 1, two⟩
  have hx : h.hom x = cls 4 2 := congrArg Subtype.val hh
  obtain ⟨k, hk⟩ := cls_surjective 4 (h.hom y)
  have odd : (4 : ℤ) ∣ 2 - k * 2 := by
    refine (cls_eq 4 (k * 2) 2).1 ?_
    rw [← hx, hy, map_pow, hk, cls_power 4 (k * 2), cls_power 4 k, zpow_mul]
    exact zpow_natCast _ 2
  -- the projection to `Z/2`
  obtain ⟨p, hp⟩ := exists_modHom.{u} (n := 4) (b := cls.{u} 2 1)
    (by rw [show 4 = 2 * 2 from rfl, pow_mul, cls_root, one_pow])
  have e := only (h ≫ GrpCat.ofHom p) (GrpCat.ofHom 1)
  have e' : p (h.hom y) = 1 := congrArg (fun g : X ⟶ GrpCat.of (Zmod.{u} 2) => g.hom y) e
  rw [hk, hp, ← cls_power, ← cls_zero] at e'
  have := (cls_eq 2 k 0).1 e'
  omega

end Arche.Developments.AskOneGroup.Claim3
