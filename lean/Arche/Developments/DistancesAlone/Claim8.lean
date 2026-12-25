import Arche.Developments.DistancesAlone.Basic

set_option autoImplicit false

namespace Arche.Developments.DistancesAlone.Claim8

/-!
Certificate for the claim `m8` of `dev.ana.near.limits.distances-alone`, stated in
the examples of the section "Two distances with the same limits".
-/

open Filter Topology
open Arche.Lessons.First.W5Near.PowersOfTwo Arche.Lessons.First.W5Near.SameLimits

/-- The distance that is 0 between equal integers and 1 otherwise. -/
def apart (m n : ℤ) : ℝ := if m = n then 0 else 1

theorem isDistance_apart : IsDistance apart where
  nonneg x y := by unfold apart; split_ifs <;> norm_num
  zero_iff x y := by simp [apart]
  symm x y := by simp [apart, eq_comm]
  triangle x y z := by
    unfold apart
    split_ifs <;> first | omega | norm_num

theorem apart_lt_one {m n : ℤ} : apart m n < 1 ↔ m = n := by
  unfold apart
  split_ifs with h <;> simp [h]

/-- Where different points have at least the distance 1, only the sequences that stand still from some
place on converge. -/
theorem lim_still {e : ℤ → ℤ → ℝ} (he : IsDistance e) (h : ∀ {m n}, e m n < 1 ↔ m = n)
    (x : ℕ → ℤ) (p : ℤ) : Lim e x p ↔ ∃ N, ∀ n ≥ N, x n = p := by
  rw [lim_iff he]
  constructor
  · intro H
    obtain ⟨N, hN⟩ := H 1 one_pos
    exact ⟨N, fun n hn => h.1 (hN n hn)⟩
  · rintro ⟨N, hN⟩ r hr
    refine ⟨N, fun n hn => ?_⟩
    change e (x n) p < r
    rw [hN n hn, (he.zero_iff p p).2 rfl]
    exact hr

theorem two_pow_lim : Lim d (fun n => 2 ^ n) 0 := by
  simpa only [Lim, d, sub_zero, size_two_pow] using inv_pow_lim (b := 2) (by norm_num)

/-- `2, 4, 8, …` does not stand still at 0. -/
theorem two_pow_moves : ¬ ∃ N, ∀ n ≥ N, (2 : ℤ) ^ n = 0 := by
  rintro ⟨N, hN⟩
  exact absurd (hN N le_rfl) (by positivity)

/-- The claim `m8`. -/
theorem certificate :
    IsDistance apart ∧
    -- the usual distance and `apart` have the same limits
    AgreeOnLimits usual apart ∧
    -- for both the convergent sequences are those that stand still from some place on
    (∀ (x : ℕ → ℤ) (p : ℤ), Lim usual x p ↔ ∃ N, ∀ n ≥ N, x n = p) ∧
    (∀ (x : ℕ → ℤ) (p : ℤ), Lim apart x p ↔ ∃ N, ∀ n ≥ N, x n = p) ∧
    -- for both `B(p, 1)` contains `p` alone
    (∀ p, ball usual p 1 = {p} ∧ ball apart p 1 = {p}) ∧
    -- for the halving distance no ball around 0 contains 0 alone, and `2^n → 0`
    (∀ r > 0, ball d 0 r ≠ {0}) ∧ Lim d (fun n => 2 ^ n) 0 ∧
    -- so it disagrees with both
    ¬ AgreeOnLimits d usual ∧ ¬ AgreeOnLimits d apart := by
  have hu := lim_still isDistance_usual usual_lt_one
  have ha := lim_still isDistance_apart apart_lt_one
  refine ⟨isDistance_apart, fun x p => (hu x p).trans (ha x p).symm, hu, ha,
    fun p => ⟨Set.ext fun _ => usual_lt_one, Set.ext fun _ => apart_lt_one⟩, fun r hr h => ?_,
    two_pow_lim, fun h => ?_, fun h => ?_⟩
  · obtain ⟨N, hN⟩ := (lim_iff isDistance_d).1 two_pow_lim r hr
    have := hN N le_rfl
    rw [h, Set.mem_singleton_iff] at this
    exact absurd this (by positivity)
  · exact two_pow_moves ((hu _ _).1 ((h _ _).1 two_pow_lim))
  · exact two_pow_moves ((ha _ _).1 ((h _ _).1 two_pow_lim))

end Arche.Developments.DistancesAlone.Claim8
