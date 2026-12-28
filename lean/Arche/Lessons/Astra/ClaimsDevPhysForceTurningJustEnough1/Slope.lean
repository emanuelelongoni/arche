import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevPhysForceTurningJustEnough1.Slope
open MeasureTheory Set Real Filter Topology
noncomputable section

theorem slope {m k h : ℝ} (b : ℝ) (hm : 0 < m) (hk : 0 < k) (hh : 0 < h) :
    IntervalIntegrable (fun s => √(m/(2*k*(b-s)))) volume (b-h) b ∧
    (∫ s in b-h..b, √(m/(2*k*(b-s)))) = √(m/(2*k)) * (2*√h) := by
  suffices e : (∫ s in b-h..b, √(m/(2*k*(b-s)))) = √(m/(2*k)) * (2*√h) from
    ⟨intervalIntegral.intervalIntegrable_of_integral_ne_zero (by rw [e]; positivity), e⟩
  calc
    _ = ∫ s in b-h..b, √(m/(2*k)) * (b-s)^(-(1/2) : ℝ) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le (by linarith : b-h ≤ b)]
      intro s hs
      simp only
      rw [Real.rpow_neg (sub_nonneg.mpr hs.2), ← Real.sqrt_eq_rpow, ← div_eq_mul_inv,
        ← Real.sqrt_div (by positivity), ← div_mul_eq_div_div]
    _ = _ := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_sub_left (fun s : ℝ => s ^ (-(1/2):ℝ)) b,
        sub_self, sub_sub_cancel, integral_rpow (Or.inl (by norm_num)),
        show -(1/2:ℝ)+1=1/2 by norm_num, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.sqrt_zero]
      ring

theorem roof {m h : ℝ} (hm : 0 < m) (hh : 0 < h) :
    IntervalIntegrable (fun s => √(m/(2*(0 - -|s|)))) volume (-h) 0 ∧
    (∫ s in -h..0, √(m/(2*(0 - -|s|)))) = √(2*m*h) := by
  suffices e : (∫ s in -h..0, √(m/(2*(0 - -|s|)))) = √(2*m*h) from
    ⟨intervalIntegral.intervalIntegrable_of_integral_ne_zero (by rw [e]; positivity), e⟩
  have e := (slope 0 hm (show (0:ℝ) < 1 by norm_num) hh).2
  simp only [zero_sub, mul_one] at e
  refine Eq.trans ?_ (e.trans ?_)
  · apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by linarith : -h ≤ 0)]
    intro s hs
    simp [abs_of_nonpos hs.2]
  · apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hh.le,
      Real.sq_sqrt (by positivity)]
    ring

end
end Arche.Lessons.Astra.ClaimsDevPhysForceTurningJustEnough1.Slope
