import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

set_option autoImplicit false

namespace Arche.Developments.OverTheEdge.Claim7

/-!
Certificate for the claim `m7` of `dev.ana.series.blocks.over-the-edge`, the pause on `n/(n+1)`.
-/

/-- The terms `a_n = 1/n`, for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℝ := 1 / n

/-- The terms `b_n = 1/n²`, for `n ≥ 1`. -/
noncomputable def b (n : ℕ) : ℝ := 1 / (n : ℝ) ^ 2

/-- The claim `m7`. -/
theorem certificate :
    -- every ratio is `n/(n+1)`, less than 1
    (∀ n : ℕ, 1 ≤ n → a (n + 1) / a n = (n : ℝ) / (n + 1) ∧ a (n + 1) / a n < 1) ∧
    -- but no `q < 1` bounds the ratios from some place on: they are larger from some place on
    (∀ q : ℝ, q < 1 → ∃ N : ℕ, 1 ≤ N ∧ ∀ n, N ≤ n → q < a (n + 1) / a n) ∧
    -- it is the same for `1/n²`, although this sum has a value
    (∀ n : ℕ, 1 ≤ n → b (n + 1) / b n = ((n : ℝ) / (n + 1)) ^ 2 ∧ b (n + 1) / b n < 1) ∧
    (∀ q : ℝ, q < 1 → ∃ N : ℕ, 1 ≤ N ∧ ∀ n, N ≤ n → q < b (n + 1) / b n) ∧
    Summable (fun n : ℕ => b (n + 1)) := by
  have ratio (n : ℕ) (hn : 1 ≤ n) : a (n + 1) / a n = (n : ℝ) / (n + 1) := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    unfold a
    push_cast
    field_simp
  have square (n : ℕ) (hn : 1 ≤ n) : b (n + 1) / b n = ((n : ℝ) / (n + 1)) ^ 2 := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    unfold b
    push_cast
    field_simp
  refine ⟨fun n hn => ⟨ratio n hn, ?_⟩, fun q hq => ?_, fun n hn => ⟨square n hn, ?_⟩, fun q hq => ?_,
    (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)⟩
  · rw [ratio n hn, div_lt_one (by positivity)]
    linarith
  · obtain ⟨N, hN⟩ := exists_nat_gt (1 / (1 - q))
    have hq' : 0 < 1 - q := by linarith
    refine ⟨N + 1, by omega, fun n hn => ?_⟩
    have hn' : (N : ℝ) + 1 ≤ n := by exact_mod_cast hn
    rw [ratio n (by omega), lt_div_iff₀ (by positivity)]
    rw [div_lt_iff₀ hq'] at hN
    nlinarith
  · rw [square n hn]
    exact pow_lt_one₀ (by positivity) ((div_lt_one (by positivity)).2 (by linarith)) two_ne_zero
  · -- `(n/(n+1))² ≥ 1 - 2/(n+1)`
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / (1 - q))
    have hq' : 0 < 1 - q := by linarith
    refine ⟨N + 1, by omega, fun n hn => ?_⟩
    have hn' : (N : ℝ) + 1 ≤ n := by exact_mod_cast hn
    rw [square n (by omega), div_pow, lt_div_iff₀ (by positivity)]
    rw [div_lt_iff₀ hq'] at hN
    have h : 2 < (n + 1) * (1 - q) := by nlinarith
    nlinarith

end Arche.Developments.OverTheEdge.Claim7
