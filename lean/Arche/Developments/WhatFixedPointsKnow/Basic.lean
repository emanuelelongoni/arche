import Arche.Developments.DistancesAlone.Basic
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.MetricSpace.Sequences

set_option autoImplicit false

/-!
Words shared by the certificates of the prose of
`dev.ana.contract.converse.what-fixed-points-know`.

The halving distance on the integers is `PowersOfTwo.d`. Limits, Cauchy sequences and completeness
for a distance that is given as a function `X → X → ℝ` are those of
`Arche.Lessons.First.W5Near.SameLimits`.
-/

namespace Arche.Developments.WhatFixedPointsKnow

open Filter Topology
open Arche.Lessons.First.W5Near.PowersOfTwo Arche.Lessons.First.W5Near.SameLimits

/-- Compactness as the reading defines it: every sequence in `K` has a subsequence that converges to
a point of `K`. -/
def Compact (K : Type*) [MetricSpace K] : Prop :=
  ∀ u : ℕ → K, ∃ p : K, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 p)

/-- The definition by sequences agrees with that of Mathlib. -/
theorem compact_iff {K : Type*} [MetricSpace K] : Compact K ↔ CompactSpace K := by
  constructor
  · intro h
    refine ⟨isCompact_iff_isSeqCompact.2 fun u _ => ?_⟩
    obtain ⟨p, φ, hφ, hp⟩ := h u
    exact ⟨p, Set.mem_univ p, φ, hφ, hp⟩
  · intro _ u
    obtain ⟨p, φ, hφ, hp⟩ := CompactSpace.tendsto_subseq u
    exact ⟨p, φ, hφ, hp⟩

/-- The theorem on contractions for a distance that is given as a function. -/
theorem fixed_of_complete {X : Type*} [Nonempty X] {d : X → X → ℝ} (hd : IsDistance d)
    (hc : Complete d) {T : X → X} {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1)
    (h : ∀ x y, d (T x) (T y) ≤ q * d x y) : ∃ p, T p = p := by
  let _ : MetricSpace X :=
    { dist := d
      dist_self := fun x => (hd.zero_iff x x).2 rfl
      dist_comm := hd.symm
      dist_triangle := hd.triangle
      eq_of_dist_eq_zero := fun {x y} => (hd.zero_iff x y).1 }
  have : CompleteSpace X := by
    refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
    obtain ⟨p, hp⟩ := hc u (Metric.cauchySeq_iff.1 hu)
    exact ⟨p, tendsto_iff_dist_tendsto_zero.2 hp⟩
  have c : ContractingWith ⟨q, h0⟩ T := ⟨h1, LipschitzWith.of_dist_le_mul h⟩
  exact ⟨_, c.fixedPoint_isFixedPt⟩

/-- Multiplying by an integer makes no halving size larger. -/
theorem size_mul_le (c a : ℤ) : size (c * a) ≤ size a := by
  by_cases ha : a = 0
  · simp [ha]
  · rw [size_of_ne ha, size_le_iff]
    exact ((dvd_iff_le ha _).2 le_rfl).mul_left c

end Arche.Developments.WhatFixedPointsKnow
