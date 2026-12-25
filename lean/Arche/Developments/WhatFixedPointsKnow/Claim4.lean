import Arche.Developments.WhatFixedPointsKnow.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

set_option autoImplicit false

namespace Arche.Developments.WhatFixedPointsKnow.Claim4

open Filter Topology

/-!
Certificate for the claim `m4` of `dev.ana.contract.converse.what-fixed-points-know`, stated after
the definition of compactness. `Compact` is that definition, by sequences, from `Basic`. A subset is
taken as a metric space of its own, so the limit has to belong to the subset.
-/

/-- The claim `m4`. -/
theorem certificate :
    (∀ (X : Type*) [MetricSpace X] [Finite X], Compact X) ∧
    Compact (Set.Icc (0 : ℝ) 1) ∧
    -- closed bounded parts of the line, and of the space with `n` coordinates
    (∀ A : Set ℝ, IsClosed A → Bornology.IsBounded A → Compact A) ∧
    (∀ (n : ℕ) (A : Set (EuclideanSpace ℝ (Fin n))), IsClosed A → Bornology.IsBounded A →
      Compact A) ∧
    -- the numbers `x ≥ 1`: no subsequence of `1, 2, 3, …` converges, not even in the whole line
    (∀ φ : ℕ → ℕ, StrictMono φ → ∀ l : ℝ, ¬ Tendsto (fun n => (φ n : ℝ) + 1) atTop (𝓝 l)) ∧
    ¬ Compact (Set.Ici (1 : ℝ)) := by
  have none : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ l : ℝ,
      ¬ Tendsto (fun n => (φ n : ℝ) + 1) atTop (𝓝 l) := by
    intro φ hφ l
    exact not_tendsto_nhds_of_tendsto_atTop
      (tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop)) l
  refine ⟨fun X _ _ => compact_iff.2 inferInstance, compact_iff.2 inferInstance,
    fun A hc hb => compact_iff.2 (isCompact_iff_compactSpace.1
      (Metric.isCompact_of_isClosed_isBounded hc hb)),
    fun n A hc hb => compact_iff.2 (isCompact_iff_compactSpace.1
      (Metric.isCompact_of_isClosed_isBounded hc hb)), none, fun h => ?_⟩
  obtain ⟨p, φ, hφ, hp⟩ := h fun n => ⟨(n : ℝ) + 1, by simp⟩
  exact none φ hφ p ((continuous_subtypeVal.tendsto p).comp hp)

end Arche.Developments.WhatFixedPointsKnow.Claim4
