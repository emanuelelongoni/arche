import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevAnaRatesPushBreathAndHammer2.Puffs
open Complex Real
noncomputable section

/-- The phase arrow with velocity as the real axis and position as the
imaginary axis. Between puffs it rotates by θ, then the puff adds a. -/
def arrow (θ : ℝ) (a : ℂ) : ℕ → ℂ
  | 0 => 0
  | k+1 => Complex.exp (θ * I) * arrow θ a k + a

theorem chains (a : ℂ) (ha : ‖a‖ = 1) :
    ‖arrow (2*π) a 8‖ = 8 ∧ arrow (π/2) a 4 = 0 ∧
    ‖arrow (π/2) a 8‖ = 0 ∧ ‖arrow π a 7‖ = 1 := by
  have full : Complex.exp (((2*π : ℝ) : ℂ) * I) = 1 := by
    push_cast
    exact Complex.exp_two_pi_mul_I
  have quarter : Complex.exp (((π/2 : ℝ) : ℂ) * I) = I := by
    push_cast
    exact Complex.exp_pi_div_two_mul_I
  have eight : arrow (2*π) a 8 = 8*a := by
    simp only [arrow, full]
    ring
  have four : arrow (π/2) a 4 = 0 := by
    simp only [arrow, quarter]
    linear_combination (I*a+a) * Complex.I_sq
  have twice : arrow (π/2) a 8 = 0 := by
    rw [arrow, arrow, arrow, arrow, four, quarter]
    linear_combination (I*a+a) * Complex.I_sq
  have seven : arrow π a 7 = a := by
    simp only [arrow, Complex.exp_pi_mul_I]
    ring
  rw [eight, twice, seven, norm_mul, ha, norm_zero]
  norm_num [four]

end
end Arche.Lessons.Astra.ClaimsDevAnaRatesPushBreathAndHammer2.Puffs
