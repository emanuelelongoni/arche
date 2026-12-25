import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

namespace Arche.Developments.ASumThatStops.Claim5

/-!
Certificate for the claim `m5` of `dev.ring.cancel.paths.a-sum-that-stops`, stated under
"Three ways to have a sum".
-/

/-- The claim `m5`. The clock with `2^k` hours is `ZMod (2^k)`, and `1 + 2 + ⋯ + 2^(n-1)` is the sum
of the `2^i` for `i < n`. -/
theorem certificate (k : ℕ) (_ : 1 ≤ k) (n : ℕ) (hn : k ≤ n) :
    (2 : ZMod (2 ^ k)) ^ n = 0 ∧ ∑ i ∈ Finset.range n, (2 : ZMod (2 ^ k)) ^ i = -1 := by
  have h : (2 : ZMod (2 ^ k)) ^ n = 0 := by
    refine pow_eq_zero_of_le hn ?_
    have := ZMod.natCast_self (2 ^ k)
    push_cast at this
    exact this
  refine ⟨h, ?_⟩
  have := mul_neg_geom_sum (2 : ZMod (2 ^ k)) n
  rw [h] at this
  linear_combination -this

end Arche.Developments.ASumThatStops.Claim5
