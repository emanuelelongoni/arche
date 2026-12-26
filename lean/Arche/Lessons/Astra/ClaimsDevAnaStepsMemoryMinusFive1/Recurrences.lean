import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaStepsMemoryMinusFive1.Recurrences

theorem sharp (z : ℕ → ℝ) (d : ℝ) (h0 : z 0 = 0) (h1 : z 1 = d)
    (step : ∀ k : ℕ, z (k+2) = -4 * z (k+1) + 5 * z k) :
    (∀ k : ℕ, z k = d * (1 - (-5)^k) / 6) ∧
    z 2 = -4*d ∧ z 3 = 21*d ∧ z 4 = -104*d ∧ z 5 = 521*d ∧
    z 20 = -15894571940104 * d ∧
    10^13 < |(1-(-5:ℝ)^20)/6| ∧ |(1-(-5:ℝ)^20)/6| < 10^14 := by
  have e (k : ℕ) : z k = d * (1 - (-5)^k) / 6 := by
    induction k using Nat.twoStepInduction with
    | zero => simp [h0]
    | one => rw [h1]; ring
    | more k ih jh =>
      rw [step, ih, jh, pow_succ, pow_succ]
      ring
  refine ⟨e,?_⟩
  norm_num [e]
  ring_nf
  trivial

end Arche.Lessons.Astra.ClaimsDevAnaStepsMemoryMinusFive1.Recurrences
