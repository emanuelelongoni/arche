import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaLaplaceUniquePriceOfPromises2.Moment
open Set MeasureTheory Real
noncomputable section

def price (f : ℝ → ℝ) (p : ℝ) := ∫ t in Ioi (0:ℝ), exp (-p*t) * f t

lemma ripple (k p : ℝ) (hp : 0 < p) :
    price (fun t => sin (k*t)) p = k / (p^2+k^2) := by
  let z : ℂ := ⟨-p,k⟩
  have h : z.re < 0 := neg_lt_zero.mpr hp
  have he (t : ℝ) : exp (-p*t) * sin (k*t) = RCLike.im (Complex.exp (z*t)) := by
    simp [RCLike.im_eq_complex_im, Complex.exp_im, z]
  unfold price
  simp_rw [he]
  rw [integral_im (integrableOn_exp_mul_complex_Ioi h 0), integral_exp_mul_complex_Ioi h]
  simp [RCLike.im_eq_complex_im, Complex.div_im, Complex.normSq_apply,z, pow_two]

theorem one_moment :
    ∃ f g : ℝ → ℝ, Continuous f ∧ Continuous g ∧ (∀ t, |f t| ≤ 1) ∧ (∀ t, |g t| ≤ 1) ∧
      f 1 = 0 ∧ g 1 = 1 ∧ ∀ p : ℝ, 0 < p →
        IntegrableOn (fun t => exp (-p*t) * f t) (Ioi 0) ∧
        IntegrableOn (fun t => exp (-p*t) * g t) (Ioi 0) ∧
        |price g p - price f p| < 1 / 1000000 := by
  let k : ℝ := π/2 + (1000000:ℕ) * (2*π)
  have hk : 1000000 < k := by
    unfold k
    push_cast
    linarith [Real.pi_gt_three]
  have hk0 : 0 < k := by linarith
  refine ⟨fun _ => 0,fun t => sin (k*t),continuous_const,by fun_prop,by simp,
    fun t => abs_sin_le_one _,rfl,?_,fun p hp => ?_⟩
  · unfold k
    rw [mul_one,sin_add_nat_mul_two_pi,sin_pi_div_two]
  · have pos : 0 < price (fun t => sin (k*t)) p := by rw [ripple k p hp]; positivity
    refine ⟨by simp, Integrable.of_integral_ne_zero pos.ne', ?_⟩
    rw [show price (fun _ => 0) p = 0 by simp [price], sub_zero, abs_of_pos pos, ripple k p hp]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [sq_pos_of_pos hp, mul_lt_mul_of_pos_left hk hk0]

end
end Arche.Lessons.Astra.ClaimsDevAnaLaplaceUniquePriceOfPromises2.Moment

