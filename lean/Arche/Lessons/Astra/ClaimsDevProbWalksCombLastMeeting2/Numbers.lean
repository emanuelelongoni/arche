import Mathlib

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsDevProbWalksCombLastMeeting2.Numbers

def weight (h : ℕ) : ℚ := 1 / (max 1 h : ℕ)

theorem addTheWeights :
    4 + 5 + 3 + 2 = (14 : ℕ) ∧
    4 * weight 4 = 1 ∧ 5 * weight 10 = 1 / 2 ∧
    3 * weight 2 = 3 / 2 ∧ 2 * weight 0 = 2 ∧
    4 * weight 4 + 5 * weight 10 + 3 * weight 2 + 2 * weight 0 = 5 := by
  norm_num [weight, max_def]

def height (place : ℤ) : ℕ := min place.natAbs (place - 1).natAbs

def crosses (a b : ℤ) : Bool := decide ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0))

def route : List ℤ := [0, 1, 2, 1, 0, -1, 0, 1]

theorem readTheHeight :
    route[2]?.map height = some 1 ∧ route[4]?.map height = some 0 ∧
    route[5]?.map height = some 1 ∧
    ((route.zip route.tail).map fun edge => crosses edge.1 edge.2) =
      [true, false, false, true, false, false, true] ∧
    (route.zip route.tail).countP (fun edge => crosses edge.1 edge.2) = 3 := by
  decide

/-- The probability `p` of any flash after midnight times the conditional mean
`c` given that event is the unconditional mean, since the total is zero off the event. -/
theorem whatIsLeft :
    (∀ p c : ℝ, 0 ≤ p → p ≤ 1 → (0 < p → 1 / 10 ≤ c) → p * c = 1 / 1000 → p ≤ 1 / 100) ∧
    (∃ p w : ℝ, 0 ≤ p ∧ p ≤ 1 ∧ 1 / 10 ≤ w ∧ p * w = 1 / 1000 ∧ p = 1 / 100) := by
  constructor
  · intro p c hp _ conditional total
    by_cases h : 0 < p
    · nlinarith [mul_le_mul_of_nonneg_left (conditional h) hp]
    · linarith
  · exact ⟨1 / 100, 1 / 10, by norm_num⟩

end Arche.Lessons.Astra.ClaimsDevProbWalksCombLastMeeting2.Numbers
