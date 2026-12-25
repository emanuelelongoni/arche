import Arche.Developments.DistancesAlone.Basic

set_option autoImplicit false

namespace Arche.Developments.DistancesAlone.Claim5

/-!
Certificate for the claim `m5` of `dev.ana.near.limits.distances-alone`, stated in
the paragraph on the distance from a fixed point.
-/

open Filter Topology
open Arche.Lessons.First.W5Near.PowersOfTwo Arche.Lessons.First.W5Near.SameLimits

/-- The claim `m5`, for every distance `d` on every set `X`: the map `x ↦ d(x, a)` to the real numbers
is a Lipschitz map with the constant 1. -/
theorem certificate {X : Type*} (d : X → X → ℝ) (hd : IsDistance d) (x x' a : X) :
    |d x a - d x' a| ≤ d x x' := by
  have h1 := hd.triangle x x' a
  have h2 := hd.triangle x' x a
  rw [hd.symm x' x] at h2
  rw [abs_le]
  constructor <;> linarith

end Arche.Developments.DistancesAlone.Claim5
