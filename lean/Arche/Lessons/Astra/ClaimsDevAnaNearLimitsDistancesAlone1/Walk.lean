import Arche.Developments.DistancesAlone.Claim1

namespace Arche.Lessons.Astra.ClaimsDevAnaNearLimitsDistancesAlone1.Walk
open Arche.Developments.DistancesAlone
open Arche.Lessons.First.W5Near.PowersOfTwo Arche.Lessons.First.W5Near.SameLimits
open Filter Topology

variable {a b : ℤ} {x : ℕ → ℤ}

private lemma escape (y : ℕ → ℤ) (inc : ∀ n, y n < y (n+1)) (R : ℝ) :
    ∃ n, R < (y n : ℝ) := by
  have lower (n : ℕ) : y 0 + (n : ℤ) ≤ y n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have := inc n
      omega
  obtain ⟨n, hn⟩ := exists_nat_gt (R - y 0)
  have h : (y 0 : ℝ) + n ≤ y n := by exact_mod_cast lower n
  exact ⟨n, by linarith⟩

/-- On taking two steps, the multiplier of differences is positive, so
the even terms form a strictly monotone sequence of integers. -/
lemma unbounded (step : ∀ n, x (n+1) = a + b * x n) (move : x 1 ≠ x 0)
    (hm : b ≠ -1) (hz : b ≠ 0) : ∀ R : ℝ, ∃ n, R < |(x n : ℝ)| := by
  let y (n : ℕ) := x (2*n)
  have recy (n : ℕ) : y (n+1) = a + b*a + b^2 * y n := by
    unfold y
    rw [show 2*(n+1) = 2*n+1+1 by omega, step (2*n+1), step (2*n)]
    ring
  have ne : y 1 ≠ y 0 := by
    have e : y 1 - y 0 = (1+b) * (x 1 - x 0) := by
      change x 2 - x 0 = _
      rw [step 1, step 0]
      ring
    exact sub_ne_zero.mp (e ▸ mul_ne_zero (show 1+b ≠ 0 by omega) (sub_ne_zero.mpr move))
  have lift (i j : ℕ) (h : y i < y j) : y (i+1) < y (j+1) := by
    rw [recy, recy]
    exact add_lt_add_right (mul_lt_mul_of_pos_left h (sq_pos_of_ne_zero hz)) _
  intro R
  rcases ne.lt_or_gt with h | h
  · have dec (n : ℕ) : y (n+1) < y n := by
      induction n with
      | zero => exact h
      | succ n ih => exact lift _ _ ih
    obtain ⟨n,hn⟩ := escape (fun i => -y i) (fun i => neg_lt_neg (dec i)) R
    rw [Int.cast_neg] at hn
    exact ⟨2*n, hn.trans_le (neg_le_abs _)⟩
  · have inc (n : ℕ) : y n < y (n+1) := by
      induction n with
      | zero => exact h
      | succ n ih => exact lift _ _ ih
    obtain ⟨n,hn⟩ := escape y inc R
    exact ⟨2*n, hn.trans_le (le_abs_self _)⟩

lemma period (step : ∀ n, x (n+1) = a + b * x n) (hm : b = -1) :
    ∀ n, x (n+2) = x n := by
  intro n
  rw [step (n+1), step n, hm]
  ring
