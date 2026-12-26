import Mathlib.Tactic
import Mathlib.Topology.MetricSpace.Pseudo.Basic

namespace Arche.Lessons.Astra.ClaimsAnaExchangeUniform1.Logic
open Filter

theorem negation {S : Type*} (F : ℕ → S → ℝ) (f : S → ℝ) :
    (¬ TendstoUniformly F f atTop) ↔
      ∃ ε : ℝ, 0 < ε ∧ ∀ N : ℕ, ∃ n ≥ N, ∃ s, ε ≤ |F n s - f s| := by
  simp only [Metric.tendstoUniformly_iff, eventually_atTop, Real.dist_eq, abs_sub_comm (f _)]
  push Not
  rfl

/-- A moving unit spike fails uniform convergence while none of the
other three proposed conditions holds. -/
def spike (n s : ℕ) : ℝ := if n = s then 1 else 0

theorem distractors :
    (¬ TendstoUniformly spike (fun _ => 0) atTop) ∧
    (¬ ∃ s : ℕ, ∃ ε : ℝ, 0 < ε ∧ ∀ N : ℕ, ∃ n ≥ N, ε ≤ |spike n s|) ∧
    (¬ ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n ≥ N, ∃ s, ε ≤ |spike n s|) ∧
    (¬ ∃ ε : ℝ, 0 < ε ∧ ∀ n s, ε ≤ |spike n s|) := by
  refine ⟨(negation _ _).mpr ⟨1, one_pos, fun N => ⟨N, le_rfl, N, by simp [spike]⟩⟩, ?_, ?_, ?_⟩
  · rintro ⟨s, ε, hε, h⟩
    obtain ⟨n, hn, hb⟩ := h (s+1)
    exact hε.not_ge (by simpa [spike, show n ≠ s by omega] using hb)
  · intro h
    obtain ⟨n, _, s, hs⟩ := h 2 (by norm_num) 0
    unfold spike at hs
    split at hs <;> norm_num at hs
  · rintro ⟨ε, hε, h⟩
    exact hε.not_ge (by simpa [spike] using h 0 1)

end Arche.Lessons.Astra.ClaimsAnaExchangeUniform1.Logic
