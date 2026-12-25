import Arche.Developments.DistancesAlone.Basic

set_option autoImplicit false

namespace Arche.Developments.DistancesAlone.Claim10

/-!
Certificate for the claim `m10` of `dev.ana.near.limits.distances-alone`, stated in
the problem "The walk that runs away".
-/

open Filter Topology
open Arche.Lessons.First.W5Near.PowersOfTwo Arche.Lessons.First.W5Near.SameLimits

/-- The step `T(x) = 2x - 2` on the integers. -/
def T (x : ℤ) : ℤ := 2 * x - 2

theorem iterate (n : ℕ) (x : ℤ) : T^[n] x - 2 = 2 ^ n * (x - 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : T (T^[n] x) - 2 = 2 * (T^[n] x - 2) := by unfold T; ring
    rw [Function.iterate_succ_apply', e, ih, pow_succ]
    ring

/-- The claim `m10`. -/
theorem certificate :
    -- the walk from 3
    (T^[1] 3 = 4 ∧ T^[2] 3 = 6 ∧ T^[3] 3 = 10 ∧ T^[4] 3 = 18) ∧
    -- each step doubles the difference from 2
    (∀ (n : ℕ) (x : ℤ), T^[n] x - 2 = 2 ^ n * (x - 2)) ∧
    -- the only fixed point
    (∀ x, T x = x ↔ x = 2) ∧
    -- for the halving distance the walk converges to 2 from every integer
    (∀ (n : ℕ) (x : ℤ), d (T^[n] x) 2 ≤ 1 / 2 ^ n) ∧
    (∀ x : ℤ, Lim d (fun n => T^[n] x) 2) ∧
    -- for the usual distance the walk from 3 runs away: from some place on it is farther than any `C`
    (∀ C : ℝ, ∃ N, ∀ n ≥ N, C < usual (T^[n] 3) 2) := by
  have dvd (n : ℕ) (x : ℤ) : (2 : ℤ) ^ n ∣ T^[n] x - 2 := ⟨_, iterate n x⟩
  refine ⟨by decide, iterate, fun x => by unfold T; omega, fun n x => ?_, fun x => ?_,
    fun C => ?_⟩
  · rw [one_div]
    exact (size_le_iff _ n).2 (dvd n x)
  · exact lim_d_iff.2 fun k => ⟨k, fun n hn => (pow_dvd_pow 2 hn).trans (dvd n x)⟩
  · have e (n : ℕ) : usual (T^[n] 3) 2 = 2 ^ n := by
      have h : ((T^[n] 3 : ℤ) : ℝ) - (2 : ℤ) = 2 ^ n := by
        rw [← Int.cast_sub, iterate]
        norm_num
      rw [usual, h, abs_of_pos (by positivity)]
    simp only [e]
    exact eventually_atTop.1
      ((tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ))).eventually_gt_atTop C)

end Arche.Developments.DistancesAlone.Claim10
