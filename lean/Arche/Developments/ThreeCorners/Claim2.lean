import Arche.Lessons.First.W2Structures.Products
import Mathlib.SetTheory.Cardinal.Finite

set_option autoImplicit false

namespace Arche.Developments.ThreeCorners.Claim2
open Arche.Lessons.UniversalAlgebra.Free Arche.Lessons.First.W2Structures.Products
universe s u v

/-!
Certificate for the claim `m2` of `dev.alg.structures.two-factors.three-corners`, the pause on
counting places. `classes α β` is the map `a ↦ ([a]_α, [a]_β)` into `A/α × A/β`.
-/

/-- Every place holds exactly one element exactly when the map into the table is bijective. -/
theorem places_iff {σ : Signature.{s}} {A : Alg.{s,u} σ} (α β : Cong A) :
    Function.Bijective (classes α β) ↔
      ∀ (p : α.quotient) (q : β.quotient), ∃! a : A, α.proj a = p ∧ β.proj a = q := by
  have h (a : A) (p : α.quotient) (q : β.quotient) :
      classes α β a = (p, q) ↔ α.proj a = p ∧ β.proj a = q := Prod.ext_iff
  rw [Function.bijective_iff_existsUnique]
  constructor
  · intro k p q
    simpa only [h] using k (p, q)
  · rintro k ⟨p, q⟩
    simpa only [h] using k p q

/-- Between finite sets with equally many elements, injective and surjective are the same. -/
theorem injective_iff_surjective {X : Type u} {Y : Type v} [Finite X] [Finite Y]
    (h : Nat.card X = Nat.card Y) (f : X → Y) : Function.Injective f ↔ Function.Surjective f :=
  ⟨fun k => (Nat.bijective_iff_injective_and_card f).2 ⟨k, h⟩ |>.2,
    fun k => (Nat.bijective_iff_surjective_and_card f).2 ⟨k, h⟩ |>.1⟩

/-- The claim `m2`. -/
theorem certificate :
    -- a map between two finite sets with the same number of elements is injective iff surjective
    (∀ (X : Type u) (Y : Type v) [Finite X] [Finite Y], Nat.card X = Nat.card Y →
      ∀ f : X → Y, Function.Injective f ↔ Function.Surjective f) ∧
    -- let `α` and `β` be congruences on a finite algebra `A` with as many elements as places
    ∀ (σ : Signature.{s}) (A : Alg.{s,u} σ) (α β : Cong A) [Finite A],
      Nat.card A = Nat.card (α.quotient × β.quotient) →
      -- the map `a ↦ ([a]_α, [a]_β)` is injective iff it is surjective
      (∀ a, classes α β a = (α.proj a, β.proj a)) ∧
      (Function.Injective (classes α β) ↔ Function.Surjective (classes α β)) ∧
      -- so no place holds two elements iff no place is empty
      ((∀ a b, α.rel a b ∧ β.rel a b → a = b) ↔
        ∀ (p : α.quotient) (q : β.quotient), ∃ a, α.proj a = p ∧ β.proj a = q) := by
  refine ⟨fun X Y _ _ h f => injective_iff_surjective h f, fun σ A α β _ h => ?_⟩
  have : Finite α.quotient := Finite.of_surjective _ α.proj_surjective
  have : Finite β.quotient := Finite.of_surjective _ β.proj_surjective
  have : Finite (times α.quotient β.quotient) := inferInstanceAs (Finite (α.quotient × β.quotient))
  have key : Function.Injective (classes α β) ↔ Function.Surjective (classes α β) :=
    injective_iff_surjective h _
  refine ⟨fun _ => rfl, key, Iff.trans ?_ (key.trans ?_)⟩
  · exact ⟨fun k a b e => k a b ((classes_eq α β a b).1 e),
      fun k a b e => k ((classes_eq α β a b).2 e)⟩
  · exact ⟨fun k p q => (k (p, q)).imp fun a e => Prod.ext_iff.1 e,
      fun k ⟨p, q⟩ => (k p q).imp fun a e => Prod.ext e.1 e.2⟩

end Arche.Developments.ThreeCorners.Claim2
