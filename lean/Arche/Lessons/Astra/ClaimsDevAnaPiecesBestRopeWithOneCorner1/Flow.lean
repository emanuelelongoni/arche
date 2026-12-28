import Mathlib

set_option autoImplicit false
namespace Arche.Lessons.Astra.ClaimsDevAnaPiecesBestRopeWithOneCorner1.Flow
noncomputable section

open Real

/-- The two solutions from ana.pieces.layer (a) and (b), specialised to
ten equal elements with diffusion 1/100. -/
def exactHeight (x : ℝ) := x - (exp (x/(1/100)) - 1)/(exp (1/(1/100)) - 1)
def q : ℝ := (2*(1/100)+1/10)/(2*(1/100)-1/10)
def gal (j : ℕ) : ℝ := j/10 - (q^j-1)/(q^10-1)

def rounded (x y : ℝ) := |x-y| < 1/200

lemma close (x : ℝ) (hx : 0 ≤ x) (hi : x ≤ 9/10) : rounded (exactHeight x) x := by
  have t : 200 < exp 10 := by
    have e : (2:ℝ) < exp 1 := by linarith [Real.exp_one_gt_d9]
    have h := pow_lt_pow_left₀ e (by norm_num) (by decide : 10 ≠ 0)
    rw [← Real.exp_natCast_mul] at h
    norm_num at h
    linarith
  have h : exp (x/(1/100)) * exp 10 ≤ exp (1/(1/100)) := by
    rw [← exp_add,exp_le_exp]
    linarith
  have l : 1 ≤ exp (x/(1/100)) := one_le_exp_iff.mpr (by positivity)
  have d : 0 < exp (1/(1/100)) - 1 := by linarith [one_lt_exp_iff.mpr (by norm_num : (0:ℝ) < 1/(1/100))]
  rw [rounded,exactHeight,sub_right_comm,sub_self,zero_sub,abs_neg,
    abs_of_nonneg (div_nonneg (sub_nonneg.mpr l) d.le),div_lt_div_iff₀ d (by norm_num)]
  nlinarith [mul_lt_mul_of_pos_left t (exp_pos (x/(1/100)))]

theorem certificate :
    rounded (gal 6) 0.42 ∧ rounded (gal 7) 1.02 ∧ rounded (gal 8) 0.37 ∧
    rounded (gal 9) 1.60 ∧
    rounded (exactHeight 0.6) 0.6 ∧ rounded (exactHeight 0.7) 0.7 ∧
    rounded (exactHeight 0.8) 0.8 ∧ rounded (exactHeight 0.9) 0.9 := by
  refine ⟨?_,?_,?_,?_,close _ (by norm_num) (by norm_num),close _ (by norm_num) (by norm_num),
    close _ (by norm_num) (by norm_num),close _ (by norm_num) (by norm_num)⟩ <;>
    norm_num [rounded,gal,q]

end
end Arche.Lessons.Astra.ClaimsDevAnaPiecesBestRopeWithOneCorner1.Flow
