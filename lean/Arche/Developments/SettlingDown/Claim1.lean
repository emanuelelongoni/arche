import Arche.Lessons.First.W4Topology.SumOfFactorials
import Arche.Lessons.First.W4Topology.Squeeze

set_option autoImplicit false

namespace Arche.Developments.SettlingDown.Claim1

/-!
Certificate for the claim `m1` of `dev.top.filters.extend.settling-down`: the opening with its pause,
and the section "Can a topology say it?".

`s n` is the sum `1! + 2! + … + n!` of integers, from `SumOfFactorials.lean`.
-/

open Set Arche.Lessons.First.W4Topology
open SumOfFactorials (s s_succ)

/-- A sequence of real numbers settles down for the usual distance. -/
def SettlesDown (a : ℕ → ℝ) : Prop := ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, |a m - a n| < ε

/-- If `k` divides all factorials after `n!`, the later sums have the remainder of `s n`. -/
theorem emod_eq {k : ℤ} {n : ℕ} (hk : ∀ i, n < i → k ∣ (i.factorial : ℤ)) {m : ℕ} (h : n ≤ m) :
    s m % k = s n % k :=
  Int.emod_eq_emod_iff_emod_sub_eq_zero.2 (Int.emod_eq_zero_of_dvd (SumOfFactorials.dvd_diff hk h))

/-- `k` divides `n!` for `n ≥ k ≥ 1`. -/
theorem dvd_fact {k n : ℕ} (hk : 1 ≤ k) (h : k ≤ n) : (k : ℤ) ∣ (n.factorial : ℤ) :=
  Int.natCast_dvd_natCast.2 (Nat.dvd_factorial hk h)

theorem hundred_dvd {n : ℕ} (h : 10 ≤ n) : (100 : ℤ) ∣ (n.factorial : ℤ) :=
  Int.natCast_dvd_natCast.2 ((by decide : 100 ∣ Nat.factorial 10).trans
    (Nat.factorial_dvd_factorial h))

/-- The first eleven sums. -/
theorem first_sums : List.map s [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] =
    [1, 3, 9, 33, 153, 873, 5913, 46233, 409113, 4037913, 43954713] := by decide +kernel

/-- For every `k ≥ 1` the remainder on division by `k` is the same from `s (k - 1)` on. -/
theorem final_remainder {k : ℕ} (hk : 1 ≤ k) {n : ℕ} (h : k - 1 ≤ n) :
    s n % k = s (k - 1) % k :=
  emod_eq (fun _ hi => dvd_fact hk (by omega)) h

/-- The claim `m1`. -/
theorem certificate :
    -- the sums of the opening
    List.map s [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] =
      [1, 3, 9, 33, 153, 873, 5913, 46233, 409113, 4037913, 43954713] ∧
    -- the last digit, and the last two digits
    (∀ n ≥ 4, s n % 10 = 3) ∧ (∀ n ≥ 9, s n % 100 = 13) ∧
    -- the reasons: 100 divides all factorials from 10! on, and `k` divides all from `k!` on
    (∀ n ≥ 10, (100 : ℤ) ∣ (n.factorial : ℤ)) ∧
    (∀ k n : ℕ, 1 ≤ k → k ≤ n → (k : ℤ) ∣ (n.factorial : ℤ)) ∧
    -- for every `k` the remainder is the same for all `n ≥ k - 1`, so late sums are `k`-close
    (∀ k : ℕ, 1 ≤ k → ∀ m ≥ k - 1, ∀ n ≥ k - 1, s m % k = s n % k ∧ (k : ℤ) ∣ s m - s n) ∧
    -- division by 7
    (∀ n ≥ 6, s n % 7 = 5) ∧
    -- the line fits into an interval
    (∃ e : ℝ ≃ₜ Ioo (-1 : ℝ) 1, ∀ x, (e x : ℝ) = x / (1 + |x|)) ∧
    -- `1, 2, 3, …` does not settle down; its image is `1/2, 2/3, 3/4, …`, which does
    ¬ SettlesDown (fun n => (n : ℝ) + 1) ∧
    (∀ n : ℕ, ((n : ℝ) + 1) / (1 + |(n : ℝ) + 1|) = ((n : ℝ) + 1) / ((n : ℝ) + 2)) ∧
    SettlesDown (fun n => ((n : ℝ) + 1) / ((n : ℝ) + 2)) := by
  have him : ∀ n : ℕ,
      ((n : ℝ) + 1) / (1 + |(n : ℝ) + 1|) = ((n : ℝ) + 1) / ((n : ℝ) + 2) := by
    intro n
    rw [abs_of_nonneg (by positivity)]
    congr 1
    ring
  refine ⟨first_sums, fun n hn => ?_, fun n hn => ?_, fun n => hundred_dvd, fun k n => dvd_fact,
    fun k hk m hm n hn => ?_, fun n hn => ?_, ⟨Squeeze.hHomeo, fun _ => rfl⟩, fun h => ?_, him,
    fun ε hε => ?_⟩
  · exact (emod_eq (n := 4) (fun i hi => dvd_trans (by norm_num)
      (Int.natCast_dvd_natCast.2 (Nat.factorial_dvd_factorial (show 5 ≤ i from hi)))) hn).trans
      (by decide +kernel)
  · exact (emod_eq (fun i hi => hundred_dvd hi) hn).trans (by decide +kernel)
  · have h := (final_remainder hk hm).trans (final_remainder hk hn).symm
    exact ⟨h, Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.1 h)⟩
  · exact (final_remainder (k := 7) (by norm_num) hn).trans (by decide +kernel)
  · obtain ⟨N, hN⟩ := h 1 one_pos
    have := hN (N + 1) (by omega) N le_rfl
    push_cast at this
    rw [show (N : ℝ) + 1 + 1 - (N + 1) = 1 by ring, abs_one] at this
    exact lt_irrefl _ this
  · obtain ⟨N, hN⟩ := Squeeze.squeeze.2.2.2.2.2.1 ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    have h := hN m hm n hn
    simp only [Squeeze.dh, Squeeze.h, him] at h
    exact h

end Arche.Developments.SettlingDown.Claim1
