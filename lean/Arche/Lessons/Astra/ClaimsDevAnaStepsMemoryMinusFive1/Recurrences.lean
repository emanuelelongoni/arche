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


def exactStep (y : ℝ → ℝ) :=
  ∀ t h : ℝ, y (t+2*h) = 2*y (t+h) - y t + h * (deriv y (t+h) - deriv y t)

theorem almost :
    (∀ N : ℕ, 0 < N → ∀ z : ℕ → ℝ, z 0 = 0 → z 1 = 1 / (N:ℝ) →
      (∀ k : ℕ, z (k+2) = 2*z (k+1) - z k) → z N = 1) ∧
    exactStep (fun _ => 1) ∧ exactStep id := by
  refine ⟨?_,fun t h => ?_,fun t h => ?_⟩
  · intro N hN z h0 h1 step
    have e (k : ℕ) : z k = (k:ℝ) / N := by
      induction k using Nat.twoStepInduction with
      | zero => simp [h0]
      | one => simpa using h1
      | more k ih jh =>
        rw [step,ih,jh]
        push_cast
        ring
    exact (e N).trans (div_self (by positivity))
  · simp
    ring
  · simp
    ring

end Arche.Lessons.Astra.ClaimsDevAnaStepsMemoryMinusFive1.Recurrences
