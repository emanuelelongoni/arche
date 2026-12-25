import Arche.Developments.PackOfCards.Basic

set_option autoImplicit false

open Real Filter
open scoped Topology Nat

namespace Arche.Developments.PackOfCards.Claim6

/-!
Certificate for the claim `m6` of `dev.ana.series.stirling.pack-of-cards`, stated at the end of the
section "Equally many heads".
-/

/-- The claim `m6`. -/
theorem certificate :
    -- the chance of equally many heads and tails
    Tendsto (fun n : ℕ => √n * (((2 * n)! : ℝ) / ((n ! : ℝ) * (n ! : ℝ) * 4 ^ n)))
      atTop (𝓝 (1 / √π)) ∧
    -- so the only possible constant is `√(2π)`
    (∀ C : ℝ, 0 < C →
      Tendsto (fun n : ℕ => (n ! : ℝ) / (√n * ((n : ℝ) / exp 1) ^ n)) atTop (𝓝 C) →
      C = √(2 * π)) ∧
    -- and it is the limit
    Tendsto (fun n : ℕ => (n ! : ℝ) / (√n * ((n : ℝ) / exp 1) ^ n)) atTop (𝓝 √(2 * π)) ∧
    -- Stirling's formula
    Tendsto (fun n : ℕ => (n ! : ℝ) / (√(2 * π * n) * ((n : ℝ) / exp 1) ^ n)) atTop (𝓝 1) := by
  refine ⟨chance_pi, constant, R_limit, ?_⟩
  have h := R_limit.div_const √(2 * π)
  rw [div_self (by positivity)] at h
  apply h.congr
  intro n
  rw [R, sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * π) (n : ℝ), div_div]
  congr 1
  ring

end Arche.Developments.PackOfCards.Claim6
