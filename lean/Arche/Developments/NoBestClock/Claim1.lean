import Mathlib.Data.PNat.Basic
import Mathlib.Data.ZMod.Basic

set_option autoImplicit false

namespace Arche.Developments.NoBestClock.Claim1

/-!
Certificate for the claim `m1` of `dev.cat.universal.best-quotient.no-best-clock`, stated in "All clocks
together forget nothing".

`ℕ+` are the integers `n ≥ 1`, and `ZMod n` is `ℤ/n`.
-/

/-- The product of all `ℤ/n` with `n ≥ 1`: the families with a hand position `a n` on each clock. -/
abbrev Clocks : Type := ∀ n : ℕ+, ZMod n

/-- The homomorphism that sends `z` to the family of its classes. -/
def classes : ℤ →+ Clocks where
  toFun z n := (z : ZMod n)
  map_zero' := funext fun _ => Int.cast_zero
  map_add' x y := funext fun _ => Int.cast_add x y

/-- If `z` is `0` on the clock with `|z| + 1` hours, then `z = 0`. -/
theorem classes_injective : Function.Injective classes := by
  refine (injective_iff_map_eq_zero classes).2 fun z hz => ?_
  have h : ((z : ℤ) : ZMod (z.natAbs + 1)) = 0 := congrFun hz ⟨z.natAbs + 1, Nat.succ_pos _⟩
  exact Int.eq_zero_of_abs_lt_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd z _).1 h) (by
    rw [Int.abs_eq_natAbs]; omega)

/-- The claim `m1`. -/
theorem certificate :
    -- the homomorphism sends `z` to the family of its classes
    (∀ (z : ℤ) (n : ℕ+), classes z n = (z : ZMod n)) ∧
    Function.Injective classes ∧ Infinite Clocks :=
  ⟨fun _ _ => rfl, classes_injective, Infinite.of_injective classes classes_injective⟩

end Arche.Developments.NoBestClock.Claim1
