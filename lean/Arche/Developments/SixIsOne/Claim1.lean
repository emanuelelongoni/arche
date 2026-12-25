import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Arche.Developments.SixIsOne.Claim1

/-!
Certificate for the claim `m1` of `dev.ring.cancel.corner.six-is-one`, stated in the opening and in
the section "Six is not one".

A class of `ℤ/10` or `ℤ/8` is even if it is `2k` for some class `k`.
-/

/-- The claim `m1`. -/
theorem certificate :
    -- modulo ten: `6` leaves every even class as it is, is even, is not `1`, and kills `5`
    ((∀ s : ZMod 10, (∃ k, s = 2 * k) → 6 * s = s) ∧ (∃ k : ZMod 10, 6 = 2 * k) ∧
      (6 : ZMod 10) ≠ 1 ∧ (6 : ZMod 10) * 5 = 0 ∧ (5 : ZMod 10) ≠ 0) ∧
    -- the even classes modulo ten are `0, 2, 4, 6, 8`, and `1` is not among them
    ((∀ s : ZMod 10, (∃ k, s = 2 * k) ↔ s = 0 ∨ s = 2 ∨ s = 4 ∨ s = 6 ∨ s = 8) ∧
      ¬ ∃ k : ZMod 10, 1 = 2 * k) ∧
    -- modulo eight no even class leaves every even class as it is
    (¬ ∃ e : ZMod 8, (∃ k, e = 2 * k) ∧ ∀ s : ZMod 8, (∃ k, s = 2 * k) → e * s = s) ∧
    -- the products in the opening
    (6 * 2 = 12 ∧ 6 * 4 = 24 ∧ 6 * 6 = 36 ∧ 6 * 8 = 48 ∧ 6 * 138 % 10 = 8) := by
  refine ⟨by decide, by decide, by decide, by norm_num⟩

end Arche.Developments.SixIsOne.Claim1
