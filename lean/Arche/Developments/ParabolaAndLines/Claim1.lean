import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

set_option autoImplicit false

namespace Arche.Developments.ParabolaAndLines.Claim1

/-!
Certificate for the claim `m1` of `dev.lin.nearest.steps.parabola-and-lines`, stated in the opening.
-/

/-- The integral from `-1` to `1` of the square of the difference between the parabola `y = x ^ 2`
and the line `y = a + b x`. -/
noncomputable def cost (a b : ℝ) : ℝ := ∫ x in (-1 : ℝ)..1, (x ^ 2 - a - b * x) ^ 2

/-- The integral with the squares completed. -/
theorem cost_eq (a b : ℝ) : cost a b = 8 / 45 + 2 * (a - 1 / 3) ^ 2 + 2 / 3 * b ^ 2 := by
  have h : ∀ x : ℝ, (x ^ 2 - a - b * x) ^ 2 =
      ∑ i ∈ Finset.range 5, ![a ^ 2, 2 * a * b, b ^ 2 - 2 * a, -2 * b, 1] (Fin.ofNat 5 i) * x ^ i := by
    intro x
    simp [Finset.sum_range_succ, Fin.ofNat]
    ring
  simp only [cost, h]
  rw [intervalIntegral.integral_finsetSum
    fun i _ => (by fun_prop : Continuous _).intervalIntegrable _ _]
  simp only [intervalIntegral.integral_const_mul, integral_pow]
  norm_num [Finset.sum_range_succ, Fin.ofNat]
  ring

/-- The claim `m1`. -/
theorem certificate :
    -- the integral is least exactly for `a = 1/3`, `b = 0`
    (∀ a b : ℝ, (∀ a' b' : ℝ, cost a b ≤ cost a' b') ↔ a = 1 / 3 ∧ b = 0) ∧
    -- half of the least integral, that is the average of the squares, is `4/45`
    cost (1 / 3) 0 / 2 = 4 / 45 := by
  refine ⟨fun a b => ⟨fun h => ?_, ?_⟩, by rw [cost_eq]; norm_num⟩
  · have h1 := h (1 / 3) 0
    rw [cost_eq, cost_eq] at h1
    have ha : (a - 1 / 3) ^ 2 = 0 := by nlinarith [sq_nonneg (a - 1 / 3), sq_nonneg b]
    have hb : b ^ 2 = 0 := by nlinarith [sq_nonneg (a - 1 / 3), sq_nonneg b]
    exact ⟨sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ha), pow_eq_zero_iff two_ne_zero |>.1 hb⟩
  · rintro ⟨rfl, rfl⟩ a' b'
    rw [cost_eq, cost_eq]
    nlinarith [sq_nonneg (a' - 1 / 3), sq_nonneg b']

end Arche.Developments.ParabolaAndLines.Claim1
