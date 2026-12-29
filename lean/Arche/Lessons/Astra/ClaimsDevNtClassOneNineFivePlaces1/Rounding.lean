import Mathlib

open Real

namespace Arche.Lessons.Astra.ClaimsDevNtClassOneNineFivePlaces1.Rounding

noncomputable section

def e19 : ℝ := exp (π*sqrt 19)
def q19 : ℝ := -exp (-π*sqrt 19)

theorem by_rounding (j : ℤ)
    (h₁ : |e19 - 885479.78| ≤ 0.005)
    (h₂ : |(j : ℝ) - 1/q19 - 744| ≤ 492^2*|q19|) :
    j = -884736 := by
  have hp : 0 < e19 := Real.exp_pos _
  have hq : q19 = -e19⁻¹ := by
    unfold q19 e19
    rw [show -π * sqrt 19 = -(π*sqrt 19) by ring, exp_neg]
  have hmul : (492 : ℝ)^2 * |q19| = 492^2 / e19 := by
    rw [hq, abs_neg, abs_of_nonneg (inv_nonneg.mpr hp.le), div_eq_mul_inv]
  have hw : (1 : ℝ)/q19 = -e19 := by
    rw [hq]
    simp
  have hlow : (885479.775 : ℝ) ≤ e19 := by linarith [(abs_le.mp h₁).1]
  have hhi : e19 ≤ (885479.785 : ℝ) := by linarith [(abs_le.mp h₁).2]
  have hb : (492 : ℝ)^2/e19 < 0.274 := (div_lt_iff₀ hp).mpr (by linarith)
  rw [hw, hmul] at h₂
  have hi := abs_le.mp h₂
  have hlo : (-884737 : ℝ) < j := by linarith [hi.1]
  have hhi' : (j : ℝ) < -884735 := by linarith [hi.2]
  have hloz : (-884737 : ℤ) < j := by exact_mod_cast hlo
  have hhiz : j < (-884735 : ℤ) := by exact_mod_cast hhi'
  omega

end

end Arche.Lessons.Astra.ClaimsDevNtClassOneNineFivePlaces1.Rounding
