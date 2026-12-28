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

theorem three_in_a_turn (a : ℂ) (k : ℕ) : arrow (2*π/3) a (3*k) = 0 := by
  let r := Complex.exp (((2*π/3 : ℝ) : ℂ) * I)
  have cube : r^3 = 1 := by
    unfold r
    rw [← Complex.exp_natCast_mul]
    convert Complex.exp_two_pi_mul_I using 2
    push_cast
    ring
  have ne : r ≠ 1 := by
    have h := Real.sin_pos_of_pos_of_lt_pi (show 0 < 2*π/3 by positivity)
      (by linarith [Real.pi_pos])
    intro eq
    have him := congrArg Complex.im eq
    simp only [r, Complex.exp_ofReal_mul_I_im, Complex.one_im] at him
    exact h.ne' him
  have triangle : r^2+r+1=0 := by
    apply (mul_eq_zero.mp (show (r-1)*(r^2+r+1)=0 by linear_combination cube)).resolve_left
    exact sub_ne_zero.mpr ne
  induction k with
  | zero => simp [arrow]
  | succ k ih =>
    rw [Nat.mul_succ, arrow, arrow, arrow, ih]
    change r * (r * (r * 0 + a) + a) + a = 0
    linear_combination a*triangle

end
end Arche.Lessons.Astra.ClaimsDevAnaRatesPushBreathAndHammer2.Puffs
