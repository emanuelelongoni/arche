import Arche.Developments.WhatFixedPointsKnow.Basic

set_option autoImplicit false

namespace Arche.Developments.WhatFixedPointsKnow.Claim7

open Arche.Lessons.First.W5Near.PowersOfTwo Arche.Lessons.First.W5Near.SameLimits
open Arche.Developments.DistancesAlone

/-!
Certificate for the claim `m7` of `dev.ana.contract.converse.what-fixed-points-know`, stated in the
section "The converse". `d` is the halving distance on the integers. As in the reading, the hole is
found by the equation `x = 1 + 4x`: in a complete space the contraction would have a fixed point.
-/

/-- The step `1 + 4x`. -/
def T (x : ℤ) : ℤ := 1 + 4 * x

/-- The claim `m7`. -/
theorem certificate :
    IsDistance d ∧ (∀ x y, d (T x) (T y) = d x y / 4) ∧ (∀ x, T x ≠ x) ∧ ¬ Complete d := by
  have quarter (x y : ℤ) : d (T x) (T y) = d x y / 4 := by
    have e : T x - T y = 2 * (2 * (x - y)) := by unfold T; ring
    rw [d, d, e, size_two_mul, size_two_mul]
    ring
  have free (x : ℤ) : T x ≠ x := by unfold T; omega
  refine ⟨isDistance_d, quarter, free, fun hc => ?_⟩
  obtain ⟨p, hp⟩ := fixed_of_complete isDistance_d hc (T := T) (q := 1 / 4) (by norm_num)
    (by norm_num) fun x y => by rw [quarter]; exact le_of_eq (by ring)
  exact free p hp

end Arche.Developments.WhatFixedPointsKnow.Claim7
