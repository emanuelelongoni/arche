import Arche.Developments.DistancesAlone.Basic

set_option autoImplicit false

namespace Arche.Developments.DistancesAlone.Claim7

/-!
Certificate for the claim `m7` of `dev.ana.near.limits.distances-alone`, stated in
the paragraph on the map `1 + 2x`.
-/

open Filter Topology
open Arche.Lessons.First.W5Near.PowersOfTwo Arche.Lessons.First.W5Near.SameLimits

/-- The map `f(x) = 1 + 2x` on the integers. -/
def f (x : ℤ) : ℤ := 1 + 2 * x

theorem iterate (n : ℕ) : f^[n] 0 = 2 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, f, pow_succ]; ring

/-- The claim `m7`. -/
theorem certificate :
    -- `f` doubles every usual distance
    (∀ x y, usual (f x) (f y) = 2 * usual x y) ∧
    -- and halves every halving distance
    (∀ x y, d (f x) (f y) = d x y / 2) ∧
    -- the walk from 0 gives `1, 3, 7, 15, …`, the sums of the opening, and they converge to -1
    ((∀ n, f^[n] 0 = 2 ^ n - 1) ∧ (∀ n, f^[n] 0 = ∑ i ∈ Finset.range n, (2 : ℤ) ^ i) ∧
      Lim d (fun n => f^[n] 0) (-1)) ∧
    -- the only fixed point
    (∀ x, f x = x ↔ x = -1) := by
  refine ⟨fun x y => ?_, fun x y => ?_, ⟨iterate, fun n => by rw [iterate, sum_two], ?_⟩,
    fun x => ?_⟩
  · have e : ((f x : ℤ) : ℝ) - (f y : ℤ) = 2 * ((x : ℝ) - y) := by
      unfold f
      push_cast
      ring
    rw [usual, e, abs_mul, abs_two, usual]
  · have e : f x - f y = 2 * (x - y) := by unfold f; ring
    rw [d, e, size_two_mul, d]
  · simpa only [Lim, iterate, ← sum_two, sum_two_dist] using inv_pow_lim (b := 2) (by norm_num)
  · unfold f
    omega

end Arche.Developments.DistancesAlone.Claim7
