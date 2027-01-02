import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.IntervalCases

set_option autoImplicit false

namespace Arche.Developments.ALostMark.Claim6

/-!
Certificate for the claim `m6` of `dev.ring.cancel.power-additive.a-lost-mark`, stated by the
table of clocks.
-/

/-- The marked pairs of the table, with `m` hours and the exponent `n`: all exponents for `m = 2`,
the odd ones for `m = 3` and `m = 6`, the exponents `5` and `9` for `m = 5`, and `7` for `m = 7`. -/
def Marked (m n : ℕ) : Prop :=
  m = 2 ∨ (m = 3 ∧ n % 2 = 1) ∨ (m = 5 ∧ (n = 5 ∨ n = 9)) ∨ (m = 6 ∧ n % 2 = 1) ∨ (m = 7 ∧ n = 7)

instance (m n : ℕ) : Decidable (Marked m n) := by unfold Marked; infer_instance

/-- The claim `m6`. The clock with `m` hours is `ZMod m`. -/
theorem certificate (m n : ℕ) (hm : 2 ≤ m) (hm' : m ≤ 9) (hn : 2 ≤ n) (hn' : n ≤ 9) :
    (∀ a b : ZMod m, (a + b) ^ n = a ^ n + b ^ n) ↔ Marked m n := by
  interval_cases m <;> interval_cases n <;> decide +kernel

end Arche.Developments.ALostMark.Claim6
