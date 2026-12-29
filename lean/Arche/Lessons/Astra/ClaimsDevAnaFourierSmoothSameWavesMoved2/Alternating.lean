import Mathlib
open scoped Real
namespace Arche.Lessons.Astra.ClaimsDevAnaFourierSmoothSameWavesMoved2.Alternating

theorem alternating_squares :
    HasSum (fun n : ℕ => (-1:ℝ)^n / ((n:ℝ) + 1)^2) (π^2 / 12) ∧
    ∀ k : ℝ, HasSum (fun n : ℕ => (-1:ℝ)^n / ((n:ℝ) + 1)^2) (π^2 / k) → k = 12 := by
  suffices h : HasSum (fun n : ℕ => (-1:ℝ)^n / ((n:ℝ) + 1)^2) (π^2 / 12) by
    refine ⟨h,fun k h' => ?_⟩
    have e := h'.unique h
    rw [div_eq_mul_inv, div_eq_mul_inv] at e
    exact inv_injective (mul_left_cancel₀ (by positivity) e)
  have h := (hasSum_one_div_nat_pow_mul_cos (k := 1) one_ne_zero
    (by norm_num : (1/2:ℝ) ∈ Set.Icc (0:ℝ) 1)).neg
  have t := (hasSum_nat_add_iff' 1).mpr h
  simp only [Nat.mul_one, Nat.cast_add, Nat.cast_one, Finset.sum_range_one,
    Nat.cast_zero, zero_pow (by decide : (2:ℕ) ≠ 0), div_zero, zero_mul,
    neg_zero, sub_zero] at t
  have b := bernoulliFun_two (1/2)
  unfold bernoulliFun at b
  rw [b] at t
  convert t using 1
  · funext n
    rw [show 2*π*((n:ℝ)+1)*(1/2) = ↑(n+1 : ℕ)*π by push_cast; ring,
        Real.cos_nat_mul_pi, pow_succ]
    ring
  · norm_num [Nat.factorial]
    ring

end Arche.Lessons.Astra.ClaimsDevAnaFourierSmoothSameWavesMoved2.Alternating
