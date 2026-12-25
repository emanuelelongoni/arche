import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.BelowDecks.Claim6

/-- A pull proportional to `1/r²`, with the factor `k`, at the distance `r` from the centre. -/
noncomputable def pull (k r : ℝ) : ℝ := k / r ^ 2

/-- Claim m6. The time `t` in which `4.9 t²` is `1.2` lies between `0.49` and `0.50`, there is such a time,
and `1.2 t` lies between `0.58` and `0.60`. The pull at `6371 + 400` kilometres from the centre, divided by
the pull at `6371` kilometres, lies between `0.88` and `0.89`, for every factor `k ≠ 0`. -/
theorem certificate :
    (∃ t : ℝ, 0 ≤ t ∧ 4.9 * t ^ 2 = 1.2) ∧
    (∀ t : ℝ, 0 ≤ t → 4.9 * t ^ 2 = 1.2 →
      (0.49 < t ∧ t < 0.50) ∧ (0.58 < 1.2 * t ∧ 1.2 * t < 0.60)) ∧
    (∀ k : ℝ, k ≠ 0 → 0.88 < pull k (6371 + 400) / pull k 6371 ∧
      pull k (6371 + 400) / pull k 6371 < 0.89) := by
  refine ⟨⟨√(1.2 / 4.9), Real.sqrt_nonneg _, ?_⟩, fun t ht h => ?_, fun k hk => ?_⟩
  · rw [Real.sq_sqrt (by norm_num)]; norm_num
  · have h1 : 0.49 < t := by by_contra hc; push Not at hc; nlinarith
    have h2 : t < 0.50 := by by_contra hc; push Not at hc; nlinarith
    exact ⟨⟨h1, h2⟩, by linarith, by linarith⟩
  · have e : pull k (6371 + 400) / pull k 6371 = 6371 ^ 2 / (6371 + 400) ^ 2 := by
      unfold pull; field_simp
    rw [e]; norm_num

end Arche.Developments.BelowDecks.Claim6
