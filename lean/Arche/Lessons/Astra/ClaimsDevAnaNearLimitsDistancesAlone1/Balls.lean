import Arche.Developments.DistancesAlone.Claim2

namespace Arche.Lessons.Astra.ClaimsDevAnaNearLimitsDistancesAlone1.Balls

open Arche.Lessons.First.W5Near.PowersOfTwo Arche.Lessons.First.W5Near.SameLimits
open Arche.Developments.DistancesAlone.Claim2 (ball_eq)

/-- The strict radius bound at depth n is exactly divisibility by 2ⁿ. -/
theorem mem_level (p x : ℤ) (n : ℕ) :
    x ∈ ball d p ((2 : ℝ) ^ (1 - (n : ℤ))) ↔ (2 : ℤ) ^ n ∣ x - p := by
  change size (x - p) < (2 : ℝ) ^ (1 - (n : ℤ)) ↔ _
  by_cases h : x - p = 0
  · rw [h, size_zero]
    exact iff_of_true (by positivity) (dvd_zero _)
  rw [size_of_ne h, dvd_iff_le h, ← zpow_natCast, ← zpow_neg,
    zpow_lt_zpow_iff_right₀ one_lt_two]
  omega

/-- m14, the two balls in the tree. The root has radius 2 and consists of all integers. -/
theorem certificate :
    (∀ (p q : ℤ) (r s : ℝ), 0 < r → 0 < s → r ≤ s →
      (ball d p r ∩ ball d q s).Nonempty → ball d p r ⊆ ball d q s) ∧
    (∀ (p : ℤ) (n : ℕ), ball d p ((2 : ℝ) ^ (1 - (n : ℤ))) =
      {x | ∃ k : ℤ, x = p + 2 ^ n * k}) := by
  constructor
  · rintro p q r s _ _ hrs ⟨x,hp,hq⟩
    rw [← ball_eq hp, ← ball_eq hq]
    exact fun _ hy => lt_of_lt_of_le hy hrs
  · intro p n
    ext x
    rw [mem_level]
    exact exists_congr fun k => by omega

end Arche.Lessons.Astra.ClaimsDevAnaNearLimitsDistancesAlone1.Balls
