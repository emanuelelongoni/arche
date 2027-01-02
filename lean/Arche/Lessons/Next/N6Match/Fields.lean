import Arche.Lessons.Category.FiniteLimits
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Tactic

/-!
The category of fields has all pullbacks and not all finite limits: two fields of different
characteristic have no product. In Lean `f ≫ g` is the prose `g ∘ f`.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N6Match.Fields

open CategoryTheory Arche.Lessons.Category.Universal
open Arche.Lessons.Category.TradingLimits (HasPullbacks)
open Arche.Lessons.Category.FiniteLimits (FinitelyComplete)

universe u w t

/-- A field of the universe `u`. -/
structure Fld : Type (u + 1) where
  carrier : Type u
  [field : Field carrier]

attribute [instance] Fld.field

/-- The category of fields and homomorphisms of rings with 1. -/
instance : Category.{u} Fld.{u} where
  Hom K L := K.carrier →+* L.carrier
  id K := RingHom.id K.carrier
  comp f g := g.comp f

section Pullback

variable {X Y Z : Type u} [Field X] [Field Y] [Field Z] (f : X →+* Z) (g : Y →+* Z)

/-- Step 1. Sums, differences and products of matching pairs match. -/
def pairs : Subring (X × Y) where
  carrier := {t | f t.1 = g t.2}
  zero_mem' := (map_zero f).trans (map_zero g).symm
  one_mem' := (map_one f).trans (map_one g).symm
  add_mem' {s t} hs ht := by
    change f (s.1 + t.1) = g (s.2 + t.2)
    rw [map_add, map_add, show f s.1 = g s.2 from hs, show f t.1 = g t.2 from ht]
  mul_mem' {s t} hs ht := by
    change f (s.1 * t.1) = g (s.2 * t.2)
    rw [map_mul, map_mul, show f s.1 = g s.2 from hs, show f t.1 = g t.2 from ht]
  neg_mem' {s} hs := by
    change f (-s.1) = g (-s.2)
    rw [map_neg, map_neg, show f s.1 = g s.2 from hs]

/-- Step 1. If one entry of a matching pair is not 0, then neither is the other. -/
theorem entries (s : pairs f g) (h : s ≠ 0) : s.1.1 ≠ 0 ∧ s.1.2 ≠ 0 := by
  have hs : f s.1.1 = g s.1.2 := s.2
  have link : s.1.1 = 0 ↔ s.1.2 = 0 := by
    constructor
    · intro e
      exact g.injective (by rw [← hs, e, map_zero, map_zero])
    · intro e
      exact f.injective (by rw [hs, e, map_zero, map_zero])
  have not_first : s.1.1 ≠ 0 := fun e => h (Subtype.ext (Prod.ext e (link.mp e)))
  exact ⟨not_first, fun e => not_first (link.mpr e)⟩

/-- Step 1. The matching pairs form a field, with the inverse `(x⁻¹, y⁻¹)`. -/
instance pairsField : Field (pairs f g) :=
  { (inferInstance : CommRing (pairs f g)) with
    inv := fun s => ⟨(s.1.1⁻¹, s.1.2⁻¹), by
      change f s.1.1⁻¹ = g s.1.2⁻¹
      rw [map_inv₀, map_inv₀, show f s.1.1 = g s.1.2 from s.2]⟩
    exists_pair_ne := ⟨1, 0, fun h => one_ne_zero (congrArg (fun s : pairs f g => s.1.1) h)⟩
    mul_inv_cancel := fun s h => Subtype.ext (Prod.ext (mul_inv_cancel₀ (entries f g s h).1)
      (mul_inv_cancel₀ (entries f g s h).2))
    inv_zero := Subtype.ext (Prod.ext inv_zero inv_zero)
    nnqsmul := _
    nnqsmul_def := fun _ _ => rfl
    qsmul := _
    qsmul_def := fun _ _ => rfl }

end Pullback

/-- Step 1. The field of the matching pairs with its two projections is a pullback. -/
theorem isPullback {X Y Z : Fld.{u}} (f : X ⟶ Z) (g : Y ⟶ Z) :
    ∃ (p : Fld.mk (pairs f g) ⟶ X) (q : Fld.mk (pairs f g) ⟶ Y),
      (∀ s : pairs f g, p.toFun s = s.1.1 ∧ q.toFun s = s.1.2) ∧ Pullback f g p q := by
  let p : pairs f g →+* X.carrier := (RingHom.fst _ _).comp (pairs f g).subtype
  let q : pairs f g →+* Y.carrier := (RingHom.snd _ _).comp (pairs f g).subtype
  refine ⟨p, q, fun _ => ⟨rfl, rfl⟩, RingHom.ext fun s => s.2, fun T a b same => ?_⟩
  -- The homomorphism `t ↦ (a(t), b(t))`.
  let c : T.carrier →+* pairs f g :=
    (RingHom.prod a b).codRestrict (pairs f g) fun t => RingHom.congr_fun same t
  refine ⟨c, ⟨RingHom.ext fun _ => rfl, RingHom.ext fun _ => rfl⟩, fun d hd => ?_⟩
  exact RingHom.ext fun t => Subtype.ext (Prod.ext (RingHom.congr_fun hd.1 t)
    (RingHom.congr_fun hd.2 t))

theorem hasPullbacks : HasPullbacks Fld.{u} := fun f g => by
  obtain ⟨p, q, _, h⟩ := isPullback f g
  exact ⟨_, p, q, h⟩

/-- The field with two elements. -/
abbrev F₂ : Fld.{u} := ⟨ULift.{u} (ZMod 2)⟩
/-- The field with three elements. -/
abbrev F₃ : Fld.{u} := ⟨ULift.{u} (ZMod 3)⟩

/-- Step 2. No field `P` has homomorphisms to both. -/
theorem no_span (P : Fld.{u}) (p : P ⟶ F₂) (q : P ⟶ F₃) : False := by
  let p' : P.carrier →+* ULift.{u} (ZMod 2) := p
  let q' : P.carrier →+* ULift.{u} (ZMod 3) := q
  have two : (1 + 1 : P.carrier) = 0 := p'.injective (by
    rw [map_add, map_one, map_zero]
    exact ULift.down_injective (by decide : (1 + 1 : ZMod 2) = 0))
  have three : (1 + 1 + 1 : P.carrier) = 0 := q'.injective (by
    rw [map_add, map_add, map_one, map_zero]
    exact ULift.down_injective (by decide : (1 + 1 + 1 : ZMod 3) = 0))
  rw [two, zero_add] at three
  exact one_ne_zero three

/-- The remark. No field has homomorphisms from both. -/
theorem no_cospan (T : Fld.{u}) (p : F₂ ⟶ T) (q : F₃ ⟶ T) : False := by
  let p' : ULift.{u} (ZMod 2) →+* T.carrier := p
  let q' : ULift.{u} (ZMod 3) →+* T.carrier := q
  have two : (1 + 1 : T.carrier) = 0 := by
    rw [← map_one p', ← map_add, ← map_zero p']
    exact congrArg p' (ULift.down_injective (by decide : (1 + 1 : ZMod 2) = 0))
  have three : (1 + 1 + 1 : T.carrier) = 0 := by
    rw [← map_one q', ← map_add, ← map_add, ← map_zero q']
    exact congrArg q' (ULift.down_injective (by decide : (1 + 1 + 1 : ZMod 3) = 0))
  rw [two, zero_add] at three
  exact one_ne_zero three

/-- **cat.match.false-pullbacks-only.witness.** In the category of fields the matching pairs form a
pullback of any two arrows with a common target, and the fields with two and three elements have no
product. So a category with an object and all pullbacks need not have all finite limits. The last two
parts are the remarks: the ring of all pairs is never a field, and there is no terminal object. -/
theorem witness :
    (∀ {X Y Z : Fld.{u}} (f : X ⟶ Z) (g : Y ⟶ Z),
      ∃ (p : Fld.mk (pairs f g) ⟶ X) (q : Fld.mk (pairs f g) ⟶ Y),
        (∀ s : pairs f g, p.toFun s = s.1.1 ∧ q.toFun s = s.1.2) ∧ Pullback f g p q) ∧
    (¬ ∃ (P : Fld.{u}) (p : P ⟶ F₂) (q : P ⟶ F₃), Product p q) ∧
    (¬ ∀ (C : Type (u + 1)) [Category.{u} C], Nonempty C → HasPullbacks C →
      FinitelyComplete.{u, u + 1, w, t} C) ∧
    (∀ (X Y : Type u) [Field X] [Field Y], ¬ IsField (X × Y)) ∧
    ¬ ∃ T : Fld.{u}, Terminal T := by
  have none : ¬ ∃ (P : Fld.{u}) (p : P ⟶ F₂) (q : P ⟶ F₃), Product p q :=
    fun ⟨P, p, q, _⟩ => no_span P p q
  refine ⟨isPullback, none, fun claim => ?_, fun X Y _ _ h => ?_, fun ⟨T, hT⟩ => ?_⟩
  · exact none ((Arche.Lessons.Category.FiniteLimits.smallShapes
      (claim Fld.{u} ⟨F₂⟩ hasPullbacks)).2.1 F₂ F₃)
  · obtain ⟨b, hb⟩ := h.mul_inv_cancel (a := ((1, 0) : X × Y))
      fun e => one_ne_zero (congrArg Prod.fst e)
    have : (0 : Y) * b.2 = 1 := congrArg Prod.snd hb
    exact zero_ne_one ((zero_mul b.2).symm.trans this)
  · exact no_cospan T (hT F₂).choose (hT F₃).choose

end Arche.Lessons.Next.N6Match.Fields
