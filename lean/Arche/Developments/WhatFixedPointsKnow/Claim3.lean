import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace Arche.Developments.WhatFixedPointsKnow.Claim3

/-!
Certificate for the claim `m3` of `dev.ana.contract.converse.what-fixed-points-know`, stated in the
section "Somebody moves least". The move that starts at `x` is `dist x (T x)`.
-/

/-- The claim `m3`. -/
theorem certificate {X : Type*} [MetricSpace X] (T : X → X)
    (h : ∀ x y, x ≠ y → dist (T x) (T y) < dist x y) :
    -- the image of a point that moves has a shorter move
    (∀ x, T x ≠ x → dist (T x) (T (T x)) < dist x (T x)) ∧
    -- going from `x` to `T x` by way of `y` and `T y`
    (∀ x y, dist x (T x) ≤ dist x y + dist y (T y) + dist (T y) (T x) ∧
      dist x y + dist y (T y) + dist (T y) (T x) ≤ dist y (T y) + 2 * dist x y) ∧
    (∀ x y, dist x (T x) ≤ dist y (T y) + 2 * dist x y) ∧
    ∀ x y, |dist x (T x) - dist y (T y)| ≤ 2 * dist x y := by
  have weak (x y : X) : dist (T x) (T y) ≤ dist x y := by
    by_cases e : x = y
    · simp [e]
    · exact (h x y e).le
  have way (x y : X) : dist x (T x) ≤ dist x y + dist y (T y) + dist (T y) (T x) ∧
      dist x y + dist y (T y) + dist (T y) (T x) ≤ dist y (T y) + 2 * dist x y := by
    refine ⟨dist_triangle4 _ _ _ _, ?_⟩
    have := weak y x
    rw [dist_comm y x] at this
    linarith
  have bound (x y : X) : dist x (T x) ≤ dist y (T y) + 2 * dist x y := (way x y).1.trans (way x y).2
  refine ⟨fun x hx => h _ _ hx.symm, way, bound, fun x y => abs_sub_le_iff.2 ⟨?_, ?_⟩⟩
  · linarith [bound x y]
  · have := bound y x
    rw [dist_comm y x] at this
    linarith

end Arche.Developments.WhatFixedPointsKnow.Claim3
