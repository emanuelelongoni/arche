import Arche.Developments.NoBestClock.Claim3

set_option autoImplicit false

namespace Arche.Developments.NoBestClock.Claim4

/-!
Certificate for the claim `m4` of `dev.cat.universal.best-quotient.no-best-clock`, stated in "The families
that agree form a group again".
-/

open Arche.Developments.NoBestClock.Claim1 Arche.Developments.NoBestClock.Claim3

/-- The families that agree, as a subgroup of the product of all `ℤ/n`. -/
def Agreeing : AddSubgroup Clocks where
  carrier := {b | ∀ (m n : ℕ+) (h : (m : ℕ) ∣ n), reduce h (b n) = b m}
  zero_mem' _ _ h := map_zero (reduce h)
  add_mem' hb hc m n h := (map_add (reduce h) _ _).trans (congrArg₂ (· + ·) (hb m n h) (hc m n h))
  neg_mem' hb m n h := (map_neg (reduce h) _).trans (congrArg Neg.neg (hb m n h))

/-- The homomorphism from `ℤ` that sends `z` to the family of its classes, which agree. -/
def toAgreeing : ℤ →+ Agreeing :=
  classes.codRestrict Agreeing fun z _ _ h => map_intCast (reduce h) z

theorem toAgreeing_injective : Function.Injective toAgreeing := fun _ _ h =>
  classes_injective (congrArg Subtype.val h)

/-- The claim `m4`. -/
theorem certificate :
    -- the elements of the subgroup are the families that agree
    (∀ b : Clocks, b ∈ Agreeing ↔ ∀ (m n : ℕ+) (h : (m : ℕ) ∣ n), reduce h (b n) = b m) ∧
    Infinite Agreeing ∧
    -- the homomorphism sends `z` to the family of its classes
    (∀ (z : ℤ) (n : ℕ+), (toAgreeing z : Clocks) n = (z : ZMod n)) ∧
    Function.Injective toAgreeing ∧ ¬ Function.Surjective toAgreeing := by
  refine ⟨fun _ => Iff.rfl, Infinite.of_injective _ toAgreeing_injective, fun _ _ => rfl,
    toAgreeing_injective, fun onto => ?_⟩
  obtain ⟨z, hz⟩ := onto ⟨a, fun _ _ h => agree h⟩
  exact no_integer ⟨z, fun n => congrFun (congrArg Subtype.val hz) n⟩

end Arche.Developments.NoBestClock.Claim4
