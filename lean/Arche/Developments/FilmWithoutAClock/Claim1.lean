import Arche.Lessons.Physics.Scaling
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.FilmWithoutAClock.Claim1

open Arche.Lessons.Physics.Scaling

/-!
Certificate for the claim `m1` of `dev.phys.observers.scale-free.film-without-a-clock`, stated in the
sections "Throw away every second picture", "Which progressions pass the test?" and "Is that really
all?". `SameRatios S` says `S(nk)/S(k) = S(n)/S(1)` for all `n, k ≥ 1`.
-/

/-- Claim `m1`. (1) Joined in pairs, `1, 2, 3, 4` gives `3, 7` and `1, 2, 4, 8` gives `3, 12`. The
second number is twice the first before, and it is not afterwards. (2) For `a > 0` and `2a + x ≠ 0`
the equation of the reading holds exactly for `x = 0` and `x = 2a`, and for these two `2a + x ≠ 0`.
(3) The numbers `1, 8, 27, 64` have the differences `1, 7, 19, 37`, joined in pairs `8` and
`56 = 7 · 8`. (4) For each real `p > 0` the function `n^p` has the property, and its differences are
positive. -/
theorem certificate :
    ((1 + 2 : ℝ) = 3 ∧ (3 + 4 : ℝ) = 7 ∧ (1 + 2 : ℝ) = 3 ∧ (4 + 8 : ℝ) = 12 ∧ (2 / 1 : ℝ) = 2 ∧
      (7 / 3 : ℝ) ≠ 2 ∧ (12 / 3 : ℝ) ≠ 2) ∧
    (∀ a x : ℝ, 0 < a →
      (2 * a + x ≠ 0 → ((2 * a + 5 * x) / (2 * a + x) = (a + x) / a ↔ x = 0 ∨ x = 2 * a)) ∧
      2 * a + 0 ≠ 0 ∧ 2 * a + 2 * a ≠ 0) ∧
    (((1 : ℝ) ^ 3 = 1 ∧ (2 : ℝ) ^ 3 = 8 ∧ (3 : ℝ) ^ 3 = 27 ∧ (4 : ℝ) ^ 3 = 64) ∧
      ((1 - 0 : ℝ) = 1 ∧ (8 - 1 : ℝ) = 7 ∧ (27 - 8 : ℝ) = 19 ∧ (64 - 27 : ℝ) = 37) ∧
      (1 + 7 : ℝ) = 8 ∧ (19 + 37 : ℝ) = 56 ∧ (56 : ℝ) = 7 * 8) ∧
    ∀ p : ℝ, 0 < p → SameRatios (fun n => (n : ℝ) ^ p) ∧
      ∀ n : ℕ, 1 ≤ n → 0 < (n : ℝ) ^ p - ((n - 1 : ℕ) : ℝ) ^ p := by
  refine ⟨by norm_num, fun a x ha => ⟨fun hx => ?_, by positivity, by positivity⟩, by norm_num,
    fun p hp => ⟨?_, fun n hn => ?_⟩⟩
  · rw [div_eq_div_iff hx ha.ne']
    constructor
    · intro h
      have : x * (x - 2 * a) = 0 := by linear_combination -h
      exact (mul_eq_zero.1 this).imp id sub_eq_zero.1
    · rintro (rfl | rfl) <;> ring
  · have h := power_sameRatios hp
    have e : total (fun n => (n : ℝ) ^ p - ((n : ℝ) - 1) ^ p) = fun n : ℕ => (n : ℝ) ^ p :=
      funext fun n => total_power hp n
    rwa [e] at h
  · rw [Nat.cast_sub hn, Nat.cast_one]
    exact power_pos_diff hp n hn

end Arche.Developments.FilmWithoutAClock.Claim1
