import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Data.Fintype.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Arche.Developments.WhatFixedPointsKnow.Claim1

/-!
Certificate for the claim `m1` of `dev.ana.contract.converse.what-fixed-points-know`, stated in the
opening.
-/

/-- The four chairs. -/
def chairs : Set ℝ := {0, 1, 3, 7}

/-- Where the person on the chair `x` goes: `7 → 3`, `3 → 1`, `1 → 0`, `0 → 0`. -/
noncomputable def go (x : ℝ) : ℝ := if x = 7 then 3 else if x = 3 then 1 else 0

/-- The claim `m1`. -/
theorem certificate :
    -- a point that moves least does not move, and there is such a point
    (∀ (X : Type*) [MetricSpace X] [Finite X] [Nonempty X] (T : X → X),
      (∀ x y, x ≠ y → dist (T x) (T y) < dist x y) →
      (∀ p, (∀ x, dist p (T p) ≤ dist x (T x)) → T p = p) ∧
      ∃ p, ∀ x, dist p (T p) ≤ dist x (T x)) ∧
    -- the example
    (go 7 = 3 ∧ go 3 = 1 ∧ go 1 = 0 ∧ go 0 = 0 ∧ (∀ x ∈ chairs, go x ∈ chairs) ∧
      (∀ x ∈ chairs, ∀ y ∈ chairs, x ≠ y → |go x - go y| < |x - y|) ∧
      ∀ x ∈ chairs, go x = x ↔ x = 0) := by
  have g7 : go 7 = 3 := by norm_num [go]
  have g3 : go 3 = 1 := by norm_num [go]
  have g1 : go 1 = 0 := by norm_num [go]
  have g0 : go 0 = 0 := by norm_num [go]
  refine ⟨fun X _ _ _ T h => ⟨fun p hp => ?_, Finite.exists_min fun x => dist x (T x)⟩,
    g7, g3, g1, g0, ?_, ?_, ?_⟩
  · by_contra ne
    -- the one who sat on `T p` has moved by less than `d(p, T p)`
    exact absurd (h p (T p) (Ne.symm ne)) (hp (T p)).not_gt
  · rintro x (rfl | rfl | rfl | rfl) <;> simp [g7, g3, g1, g0, chairs]
  · rintro x (rfl | rfl | rfl | rfl) y (rfl | rfl | rfl | rfl) hne <;>
      first
      | exact absurd rfl hne
      | (simp only [g7, g3, g1, g0]; norm_num [abs_lt, lt_abs])
  · rintro x (rfl | rfl | rfl | rfl) <;> norm_num [g7, g3, g1, g0]

end Arche.Developments.WhatFixedPointsKnow.Claim1
