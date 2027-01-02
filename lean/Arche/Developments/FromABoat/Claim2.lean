import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.FromABoat.Claim2

/-- The sum of mass times speed for the masses `3` and `1`. -/
def amount (v₁ v₂ : ℝ) : ℝ := 3 * |v₁| + 1 * |v₂|

/-- Half the sum of `m v²` for the masses `3` and `1`. -/
noncomputable def energy (v₁ v₂ : ℝ) : ℝ := 1 / 2 * (3 * v₁ ^ 2 + 1 * v₂ ^ 2)

/-- Claim m2. The velocities are `1, -1` before and `0, 2` after. The amount of motion is `4` before and
`2` after. With `1` added to all velocities it is `6` before and `6` after. The energy is `2` before and
after. -/
theorem certificate :
    (amount 1 (-1) = 4 ∧ amount 0 2 = 2) ∧
    (amount (1 + 1) (-1 + 1) = 6 ∧ amount (0 + 1) (2 + 1) = 6) ∧
    (energy 1 (-1) = 2 ∧ energy 0 2 = 2) := by
  norm_num [amount, energy]

end Arche.Developments.FromABoat.Claim2
