import Mathlib.Data.Int.GCD
import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.ReachedFromTwo.Claim3

/-!
Certificate for the claim `m3` of `dev.nt.division.linear-equation.reached-from-two`, stated in the
pause and the note on "Where two bounds meet".
-/

theorem dvd_reached {a b s : ℤ} (ha : s ∣ a) (hb : s ∣ b) (x y : ℤ) : s ∣ a * x + b * y :=
  dvd_add (ha.mul_right x) (hb.mul_right y)

/-- The claim `m3`. -/
theorem certificate :
    -- let `t > 0` be a common divisor of `a` and `b` with `t = ax + by` for some integers
    (∀ a b t : ℤ, 0 < t → t ∣ a → t ∣ b → (∃ x y : ℤ, t = a * x + b * y) →
      -- every common divisor of `a` and `b` divides `t`
      (∀ s : ℤ, s ∣ a → s ∣ b → s ∣ t) ∧
      -- `t` is the greatest of the common divisors, and it is `gcd(a, b)`
      IsGreatest {s : ℤ | s ∣ a ∧ s ∣ b} t ∧ t = Int.gcd a b) ∧
    -- every common divisor is at most every positive number of the form `ax + by`
    (∀ a b s x y : ℤ, s ∣ a → s ∣ b → 0 < a * x + b * y → s ≤ a * x + b * y) := by
  have bound : ∀ a b s x y : ℤ, s ∣ a → s ∣ b → 0 < a * x + b * y → s ≤ a * x + b * y :=
    fun a b s x y ha hb h => Int.le_of_dvd h (dvd_reached ha hb x y)
  refine ⟨?_, bound⟩
  rintro a b t ht hta htb ⟨x, y, hxy⟩
  have hdvd : ∀ s : ℤ, s ∣ a → s ∣ b → s ∣ t := fun s ha hb => hxy ▸ dvd_reached ha hb x y
  refine ⟨hdvd, ⟨⟨hta, htb⟩, fun s hs => Int.le_of_dvd ht (hdvd s hs.1 hs.2)⟩, ?_⟩
  exact Int.dvd_antisymm ht.le (Int.natCast_nonneg _) (Int.dvd_coe_gcd hta htb)
    (hdvd _ (Int.gcd_dvd_left ..) (Int.gcd_dvd_right ..))

end Arche.Developments.ReachedFromTwo.Claim3
