import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.ZMod.Basic

set_option autoImplicit false

namespace Arche.Developments.ASumThatStops.Claim1

/-!
Certificate for the claim `m1` of `dev.ring.cancel.paths.a-sum-that-stops`, stated under
"Undoing one minus a".
-/

/-- The claim `m1`. The sum `1 + a + ⋯ + a^(n-1)` is the sum of the `a^k` for `k < n`. The ring need
not be commutative. The clock with `32` hours is `ZMod 32`. -/
theorem certificate :
    (∀ (R : Type*) [Ring R] (a : R) (n : ℕ), 1 ≤ n →
      (1 - a) * ∑ k ∈ Finset.range n, a ^ k = 1 - a ^ n ∧
      (∑ k ∈ Finset.range n, a ^ k) * (1 - a) = 1 - a ^ n) ∧
    (2 : ZMod 32) ^ 5 = 0 ∧
    (1 + 2 + 4 + 8 + 16 : ZMod 32) = 31 ∧ (31 : ZMod 32) = -1 :=
  ⟨fun _ _ a n _ => ⟨mul_neg_geom_sum a n, geom_sum_mul_neg a n⟩, by decide, by decide, by decide⟩

end Arche.Developments.ASumThatStops.Claim1
