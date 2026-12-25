import Arche.Developments.WhatFixedPointsKnow.Basic

set_option autoImplicit false

namespace Arche.Developments.WhatFixedPointsKnow.Claim12

open Arche.Lessons.First.W5Near.PowersOfTwo Arche.Lessons.First.W5Near.SameLimits
open Arche.Developments.DistancesAlone

/-!
Certificate for the claim `m12` of `dev.ana.contract.converse.what-fixed-points-know`, the problem
"Which steps find a hole?". `d` is the halving distance on the integers.
-/

/-- The claim `m12`. -/
theorem certificate (m : ℤ) (hm : Even m) :
    (∀ x y : ℤ, d (1 + m * x) (1 + m * y) ≤ d x y / 2) ∧
    ((∃ x : ℤ, 1 + m * x = x) ↔ m = 0 ∨ m = 2) ∧
    (m = 0 → ∀ x : ℤ, 1 + m * x = x ↔ x = 1) ∧
    (m = 2 → ∀ x : ℤ, 1 + m * x = x ↔ x = -1) ∧
    -- each step without a fixed point shows that the space is not complete
    (m ≠ 0 → m ≠ 2 → ¬ Complete d) := by
  have half (x y : ℤ) : d (1 + m * x) (1 + m * y) ≤ d x y / 2 := by
    obtain ⟨c, rfl⟩ := hm
    have e : 1 + (c + c) * x - (1 + (c + c) * y) = 2 * (c * (x - y)) := by ring
    rw [d, d, e, size_two_mul]
    linarith [size_mul_le c (x - y)]
  have only : (∃ x : ℤ, 1 + m * x = x) ↔ m = 0 ∨ m = 2 := by
    constructor
    · rintro ⟨x, hx⟩
      have : (1 - m) * x = 1 := by linarith
      rcases Int.isUnit_iff.1 (IsUnit.of_mul_eq_one x this) with h | h
      · left; linarith
      · right; linarith
    · rintro (rfl | rfl)
      · exact ⟨1, by norm_num⟩
      · exact ⟨-1, by norm_num⟩
  refine ⟨half, only, ?_, ?_, fun h0 h2 hc => ?_⟩
  · rintro rfl x
    omega
  · rintro rfl x
    omega
  · have := fixed_of_complete isDistance_d hc (T := fun x => 1 + m * x) (q := 1 / 2)
      (by norm_num) (by norm_num) fun x y => (half x y).trans (le_of_eq (by ring))
    rcases only.1 this with h | h
    · exact h0 h
    · exact h2 h

end Arche.Developments.WhatFixedPointsKnow.Claim12
