import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace Arche.Developments.MoreThanTwo.Claim1

/-!
Certificate for the claim `m1` of `dev.ring.cancel.square-roots.more-than-two`, stated in the
paragraph "An extra square root of one tells a secret" and its margin note.
-/

/-- The claim `m1`: if `n ≥ 2` divides `x² - 1` and neither `x - 1` nor `x + 1`, then the greatest
common divisor of `x - 1` and `n` lies strictly between `1` and `n`. -/
theorem certificate (n x : ℤ) (hn : 2 ≤ n) (h : n ∣ x ^ 2 - 1) (h1 : ¬ n ∣ x - 1)
    (h2 : ¬ n ∣ x + 1) :
    1 < (Int.gcd (x - 1) n : ℤ) ∧ (Int.gcd (x - 1) n : ℤ) < n := by
  have hle : (Int.gcd (x - 1) n : ℤ) ≤ n := Int.le_of_dvd (by omega) (Int.gcd_dvd_right _ _)
  have hpos : 0 < Int.gcd (x - 1) n := Int.gcd_pos_of_ne_zero_right _ (by omega)
  have hne : (Int.gcd (x - 1) n : ℤ) ≠ n := fun he => h1 (he ▸ Int.gcd_dvd_left _ _)
  have hone : Int.gcd (x - 1) n ≠ 1 := fun he => h2 <| by
    have hc : IsCoprime n (x - 1) := (Int.isCoprime_iff_gcd_eq_one.mpr he).symm
    exact hc.dvd_of_dvd_mul_left (by rwa [show (x - 1) * (x + 1) = x ^ 2 - 1 by ring])
  omega

end Arche.Developments.MoreThanTwo.Claim1
