import Mathlib

set_option autoImplicit false
open Filter

namespace Arche.Lessons.Astra.AnaGridComputation3.Amp

/-- Half of the exponent from amplification eventually pays for the whole
initial Gaussian decay. The remaining half tends to infinity. -/
theorem growth (r : ℝ) (hr : 0 < r) :
    Tendsto (fun i : ℕ => Real.exp (- (i : ℝ)^2) * (1 + r^2) ^ (2 ^ (i+1) : ℕ)) atTop atTop := by
  have hp : 1 < 1 + r^2 := lt_add_of_pos_right _ (by positivity)
  have hl := Real.log_pos hp
  have hi := tendsto_pow_const_div_const_pow_of_one_lt 2 (show (1:ℝ) < 2 by norm_num)
  apply tendsto_atTop_mono' atTop (f₁ := fun i : ℕ => (1 + r^2)^(2^i : ℕ))
  · filter_upwards [hi.eventually (gt_mem_nhds hl)] with i h
    have e : (i:ℝ)^2 < Real.log (1 + r^2) * 2^i := (div_lt_iff₀ (by positivity)).mp h
    have h1 : 1 ≤ Real.exp (-(i:ℝ)^2) * (1 + r^2)^(2^i : ℕ) := by
      rw [← Real.exp_log (by positivity : 0 < 1 + r^2), ← Real.exp_natCast_mul,
        ← Real.exp_add, Real.one_le_exp_iff]
      push_cast
      linarith
    rw [pow_succ 2, mul_two, pow_add, ← mul_assoc]
    exact le_mul_of_one_le_left (by positivity) h1
  · exact (tendsto_pow_atTop_atTop_of_one_lt hp).comp
      (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 2))

end Arche.Lessons.Astra.AnaGridComputation3.Amp
