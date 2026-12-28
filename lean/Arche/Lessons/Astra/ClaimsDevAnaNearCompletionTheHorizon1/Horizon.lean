import Arche.Lessons.Astra.ClaimsDevAnaNearCompletionTheHorizon1.Lamps
import Arche.Lessons.Astra.ClaimsDevAnaNearCompletionTheHorizon1.Cosine

namespace Arche.Lessons.Astra.ClaimsDevAnaNearCompletionTheHorizon1.Horizon

open Arche.Lessons.First.W5Near.OnePoint Filter Topology Lamps

/-- All claims about extending the brightness of the lamps to the horizon.
The formulas indexed by naturals are restricted to positive indices on X. -/
theorem certificate :
    (∀ m n : X, dist m n = |1 / (m.1 : ℝ) - 1 / (n.1 : ℝ)|) ∧
    (CompleteSpace Y ∧ Isometry i ∧ DenseRange i ∧ (Set.range i)ᶜ = {zero}) ∧
    (∀ f : X → ℝ, Extends f ↔ ∃ c, HasLimit f c) ∧
    (∀ f g : X → ℝ, Set.Finite {m | f m ≠ g m} →
      (Extends f ↔ Extends g) ∧ ∀ c, HasLimit f c ↔ HasLimit g c) ∧
    (¬ ∃ c, HasLimit tenth c) ∧
    (¬ ∃ c, HasLimit (fun m => Cosine.f m.1) c) ∧
    Tendsto (fun n : ℕ => Cosine.f (n+1) - Cosine.f n) atTop (𝓝 0) ∧
    (∀ n : ℕ, 1 ≤ n → Cosine.f (2*n) = 1 - Cosine.f n) ∧
    (∀ k : ℕ, Cosine.f (2^k) ∈ ({0, 1} : Set ℝ)) := by
  obtain ⟨no, rest⟩ := Cosine.example_claim
  exact ⟨dist_def, onePoint.2.2.2.1, iff_limit, finite_changes, no_tenth,
    fun ⟨c,h⟩ => no ⟨c, restricted h⟩, rest⟩

end Arche.Lessons.Astra.ClaimsDevAnaNearCompletionTheHorizon1.Horizon
