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

/-- The claim `m7`. -/
theorem certificate :
    -- every ratio is `n/(n+1)`, less than 1
    (∀ n : ℕ, 1 ≤ n → a (n + 1) / a n = (n : ℝ) / (n + 1) ∧ a (n + 1) / a n < 1) ∧
    -- but no `q < 1` bounds the ratios from some place on: they are larger from some place on
    (∀ q : ℝ, q < 1 → ∃ N : ℕ, 1 ≤ N ∧ ∀ n, N ≤ n → q < a (n + 1) / a n) := by
  have ratio (n : ℕ) (hn : 1 ≤ n) : a (n + 1) / a n = (n : ℝ) / (n + 1) := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    unfold a
    push_cast
    field_simp
  refine ⟨fun n hn => ⟨ratio n hn, ?_⟩, fun q hq => ?_⟩
  · rw [ratio n hn, div_lt_one (by positivity)]
    linarith
  · obtain ⟨N, hN⟩ := exists_nat_gt (1 / (1 - q))
    have hq' : 0 < 1 - q := by linarith
    refine ⟨N + 1, by omega, fun n hn => ?_⟩
    have hn' : (N : ℝ) + 1 ≤ n := by exact_mod_cast hn
    rw [ratio n (by omega), lt_div_iff₀ (by positivity)]
    rw [div_lt_iff₀ hq'] at hN
    nlinarith

end Arche.Developments.OverTheEdge.Claim7
