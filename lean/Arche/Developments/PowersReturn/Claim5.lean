import Mathlib.NumberTheory.Wilson

set_option autoImplicit false

namespace Arche.Developments.PowersReturn.Claim5

/-!
Certificate for the claim `m5` of `dev.grp.cosets.fermat-euler.what-powers-do`, stated in the
paragraph after the theorem of Wilson.
-/

open Nat in
/-- The claim `m5`: an integer `n ≥ 2` is prime if and only if `(n - 1)!` is congruent to -1
modulo `n`. -/
theorem certificate (n : ℕ) (hn : 2 ≤ n) :
    n.Prime ↔ (((n - 1)! : ℕ) : ℤ) ≡ -1 [ZMOD n] := by
  rw [Nat.prime_iff_fac_equiv_neg_one (by omega), ← ZMod.intCast_eq_intCast_iff]
  push_cast
  rfl

end Arche.Developments.PowersReturn.Claim5
