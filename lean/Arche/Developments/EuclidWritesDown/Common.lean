import Mathlib.Data.Nat.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.EuclidWritesDown

/-!
Euclid's algorithm for the claims of `dev.nt.digits.euclid.what-euclid-writes-down`.
-/

/-- The list of the quotients in Euclid's algorithm for `a` and `b`: divide `a` by `b`, write the
quotient down, and go on with `b` and the remainder until the remainder is `0`. Each division gives
one quotient, so the length of the list is the number of divisions. -/
def quotients (a b : ℕ) : List ℕ :=
  if _h : b = 0 then [] else a / b :: quotients b (a % b)
termination_by b
decreasing_by exact Nat.mod_lt a (Nat.pos_of_ne_zero _h)

/-- The last divisor in Euclid's algorithm for `a` and `b`, which is the last remainder other than
`0` (or `b`, if the first division leaves no remainder). -/
def lastDivisor (a b : ℕ) : ℕ :=
  if _h : b = 0 then a else lastDivisor b (a % b)
termination_by b
decreasing_by exact Nat.mod_lt a (Nat.pos_of_ne_zero _h)

theorem quotients_zero (a : ℕ) : quotients a 0 = [] := by
  rw [quotients]; simp

theorem quotients_pos (a : ℕ) {b : ℕ} (hb : 0 < b) :
    quotients a b = a / b :: quotients b (a % b) := by
  rw [quotients]; simp [hb.ne']

theorem lastDivisor_zero (a : ℕ) : lastDivisor a 0 = a := by
  rw [lastDivisor]; simp

theorem lastDivisor_pos (a : ℕ) {b : ℕ} (hb : 0 < b) :
    lastDivisor a b = lastDivisor b (a % b) := by
  rw [lastDivisor]; simp [hb.ne']

end Arche.Developments.EuclidWritesDown
