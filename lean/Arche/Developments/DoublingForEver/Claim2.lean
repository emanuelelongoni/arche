import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

set_option autoImplicit false

open Finset

namespace Arche.Developments.DoublingForEver.Claim2

/-!
Certificate for the claim `m2` of `dev.ana.tauberian.methods.doubling-for-ever`, stated in its opening:
the computer with eight binary digits, and why the sums `1, 3, 7, 15, …` are near `-1`.
-/

/-- The claim `m2`. -/
theorem certificate :
    -- `1 + 2 + 4 + ⋯ + 128` plus `1` is `0` in the whole numbers modulo `2 ^ 8`
    (1 + 2 + 4 + 8 + 16 + 32 + 64 + 128 + 1 : ZMod (2 ^ 8)) = 0 ∧
    -- eight binary digits, all of them `1`, stand for this sum, and read with a sign they are `-1`
    ((0b11111111#8).toNat = 1 + 2 + 4 + 8 + 16 + 32 + 64 + 128 ∧ (0b11111111#8).toInt = -1) ∧
    -- the partial sums `1 + 2 + ⋯ + 2 ^ (n - 1)` differ from `-1` by `2 ^ n`
    (∀ n : ℕ, (∑ i ∈ range n, 2 ^ i : ℤ) - (-1) = 2 ^ n) := by
  refine ⟨by decide, by decide, fun n => ?_⟩
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, pow_succ]; linear_combination ih

end Arche.Developments.DoublingForEver.Claim2
