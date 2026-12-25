import Arche.Developments.WhatFixedPointsKnow.Basic

set_option autoImplicit false

namespace Arche.Developments.WhatFixedPointsKnow.Claim10

open Filter Topology

/-!
Certificate for the claim `m10` of `dev.ana.contract.converse.what-fixed-points-know`, the problem
"The walk arrives all the same". `Compact` is the definition of the reading, by sequences, from
`Basic`, and `T^[n] x` is the place of the walk from `x` after `n` steps.
-/

/-- The claim `m10`. -/
theorem certificate {K : Type*} [MetricSpace K] [Nonempty K] (hK : Compact K) (T : K → K)
    (h : ∀ x y, x ≠ y → dist (T x) (T y) < dist x y) :
    (∃! p, T p = p) ∧
    ∀ p, T p = p → ∀ x, Tendsto (fun n : ℕ => T^[n] x) atTop (𝓝 p) := by
  have lip : LipschitzWith 1 T := LipschitzWith.of_dist_le_mul fun x y => by
    by_cases e : x = y
    · simp [e]
    · simpa using (h x y e).le
  constructor
  · -- the point that moves least
    have : CompactSpace K := compact_iff.1 hK
    obtain ⟨p, -, hp⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
      (continuous_id.dist lip.continuous).continuousOn
    have fixed : T p = p := by
      by_contra ne
      exact (h p (T p) (Ne.symm ne)).not_ge (hp (Set.mem_univ (T p)))
    refine ⟨p, fixed, fun y hy => ?_⟩
    by_contra ne
    have := h y p ne
    rw [show T y = y from hy, fixed] at this
    exact lt_irrefl _ this
  · intro p hp x
    -- the distances from `p` never grow, so they tend to some `a`
    have step (n : ℕ) : dist (T^[n + 1] x) p ≤ dist (T^[n] x) p := by
      have := lip.dist_le_mul (T^[n] x) p
      rw [Function.iterate_succ_apply']
      rwa [hp, NNReal.coe_one, one_mul] at this
    obtain ⟨a, ha⟩ : ∃ a, Tendsto (fun n : ℕ => dist (T^[n] x) p) atTop (𝓝 a) :=
      ⟨_, tendsto_atTop_ciInf (antitone_nat_of_succ_le step)
        ⟨0, by rintro _ ⟨n, rfl⟩; exact dist_nonneg⟩⟩
    -- a subsequence converges to some `q`, and one step later to `T q`
    obtain ⟨q, φ, hφ, hq⟩ := hK fun n => T^[n] x
    have h1 : dist q p = a :=
      tendsto_nhds_unique (hq.dist tendsto_const_nhds) (ha.comp hφ.tendsto_atTop)
    have next : Tendsto (fun n => T^[φ n + 1] x) atTop (𝓝 (T q)) := by
      simp only [Function.iterate_succ_apply']
      exact (lip.continuous.tendsto q).comp hq
    have h2 : dist (T q) p = a :=
      tendsto_nhds_unique (next.dist tendsto_const_nhds)
        (ha.comp ((tendsto_add_atTop_nat 1).comp hφ.tendsto_atTop))
    have e : q = p := by
      by_contra ne
      have := h q p ne
      rw [hp, h1, h2] at this
      exact lt_irrefl _ this
    rw [tendsto_iff_dist_tendsto_zero]
    rwa [← h1, e, dist_self] at ha

end Arche.Developments.WhatFixedPointsKnow.Claim10
