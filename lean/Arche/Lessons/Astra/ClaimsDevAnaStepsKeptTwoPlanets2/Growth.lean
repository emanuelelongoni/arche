import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaStepsKeptTwoPlanets2.Growth
open Real

lemma logStep : 0.00995033 < log 1.01 ∧ log 1.01 < 0.00995034 := by
  have h := abs_log_sub_add_sum_range_le (x := -0.01) (by norm_num) 4
  rw [abs_le, show (1:ℝ) - -0.01 = 1.01 by norm_num] at h
  norm_num [Finset.sum_range_succ] at h
  constructor <;> linarith

lemma logTarget : 6.90775 < log 1000 ∧ log 1000 < 6.90776 := by
  rw [show (1000:ℝ) = 10^3 by norm_num, log_pow, log_ten_eq]
  push_cast
  constructor
  · linarith [log_two_gt_d9, log_five_gt_d9]
  · linarith [log_two_lt_d9, log_five_lt_d9]

lemma turns (a : ℝ) (ha : 0.0995 < a) (hb : a ≤ 0.1) :
    62.8 < 2*π/a ∧ 2*π/a < 63.2 ∧
    11 < 695*a/(2*π) ∧ 695*a/(2*π) < 11.1 := by
  have h : 0 < a := by linarith
  have hp : 0 < 2*π := by positivity
  rw [lt_div_iff₀ h, div_lt_iff₀ h, lt_div_iff₀ hp, div_lt_iff₀ hp]
  constructor
  · linarith [pi_gt_d4]
  constructor
  · linarith [pi_lt_d4]
  constructor
  · linarith [pi_lt_d4]
  · linarith [pi_gt_d4]

theorem slow_growth :
    (∀ q p : ℝ, (q+p/10)^2 + (p-q/10)^2 = 1.01 * (q^2 + p^2)) ∧
    (∀ n : ℕ, 1000 < (1.01:ℝ)^n ↔ 695 ≤ n) ∧
    (600 < 695 ∧ 695 < 800) ∧
    (2.006 < (1.01:ℝ)^70 ∧ (1.01:ℝ)^70 < 2.007) ∧
    (∀ n : ℕ, 6000 ≤ n → (10:ℝ)^25 < (1.01:ℝ)^n) ∧
    (∀ n : ℕ, 1000 < (1.01:ℝ)^n ↔ log 1000 / log 1.01 < n) ∧
    (6.90775 < log 1000 ∧ log 1000 < 6.90776) ∧
    (0.00995033 < log 1.01 ∧ log 1.01 < 0.00995034) ∧
    (694.22 < log 1000 / log 1.01 ∧ log 1000 / log 1.01 < 694.23) ∧
    (∀ a : ℝ, a = 0.1 ∨ a = arctan 0.1 →
      62.8 < 2*π/a ∧ 2*π/a < 63.2 ∧
      11 < 695*a/(2*π) ∧ 695*a/(2*π) < 11.1) := by
  have hp : 0 < log 1.01 := log_pos (by norm_num)
  have hr : 694.22 < log 1000 / log 1.01 ∧ log 1000 / log 1.01 < 694.23 := by
    rw [lt_div_iff₀ hp, div_lt_iff₀ hp]
    constructor <;> linarith [logTarget.1, logTarget.2, logStep.1, logStep.2]
  have test (n : ℕ) : 1000 < (1.01:ℝ)^n ↔ log 1000 / log 1.01 < n := by
    rw [← log_lt_log_iff (by norm_num) (by positivity), log_pow, div_lt_iff₀ hp]
  refine ⟨by intros; ring, ?_, by decide, by norm_num, ?_, test, logTarget, logStep, hr, ?_⟩
  · intro n
    rw [test]
    constructor
    · intro h
      have hn : (694:ℝ) < n := by linarith [hr.1]
      exact_mod_cast hn
    · intro h
      have hn : (695:ℝ) ≤ n := by exact_mod_cast h
      linarith [hr.2]
  · intro n hn
    rw [← log_lt_log_iff (by positivity) (by positivity), log_pow, log_pow, log_ten_eq]
    push_cast
    have hn' : (6000:ℝ) ≤ n := by exact_mod_cast hn
    linarith [mul_le_mul_of_nonneg_right hn' hp.le,logStep.1,log_two_lt_d9,log_five_lt_d9]
  · intro a ha
    rcases ha with rfl|rfl
    · exact turns _ (by norm_num) le_rfl
    apply turns _ _ (arctan_lt_self (by norm_num)).le
    refine lt_of_lt_of_le ?_ (sin_le (arctan_pos.mpr (by norm_num)).le)
    rw [sin_arctan, lt_div_iff₀ (by positivity)]
    have hs : √(1+(0.1:ℝ)^2) < 1.005 := by
      rw [sqrt_lt (by positivity) (by norm_num)]
      norm_num
    linarith

end Arche.Lessons.Astra.ClaimsDevAnaStepsKeptTwoPlanets2.Growth
