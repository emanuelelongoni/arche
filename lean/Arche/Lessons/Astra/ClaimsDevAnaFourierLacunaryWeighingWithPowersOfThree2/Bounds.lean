import Mathlib
open Filter Topology Set Complex MeasureTheory
open scoped Real ContDiff
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaFourierLacunaryWeighingWithPowersOfThree2.Bounds

def e (n : ℕ) (t : ℝ) := exp (2*π*I*n*t)
def f (t : ℝ) := 2*e 1 t - 3*e 3 t + 4*I*e 9 t - 5*e 27 t

lemma period (n : ℕ) : Function.Periodic (e n) 1 := by
  intro x
  unfold e
  push_cast
  rw [mul_add,mul_one,exp_add,mul_comm _ (n:ℂ),exp_nat_mul_two_pi_mul_I,mul_one]

lemma quarter (n : ℕ) : e n (1/4) = I ^ n := by
  unfold e
  push_cast
  rw [show 2*(π:ℂ)*I*n*(1/4) = n*(π/2*I) by ring, exp_natCast_mul,exp_pi_div_two_mul_I]

lemma lower : 7 ≤ ‖f (1/4)‖ := by
  have h : (f (1/4)).im = 10 := by
    norm_num [f,quarter,show (9:ℕ) = 4*2+1 by decide,show (27:ℕ) = 4*6+3 by decide,
      pow_succ,Complex.I_sq]
  linarith [im_le_norm (f (1/4))]

lemma upper (x : ℝ) : ‖f x‖ ≤ 14 := by
  have he (n : ℕ) : ‖e n x‖ = 1 := by simp [e,norm_exp]
  unfold f
  refine (norm_sub_le _ _).trans ?_
  refine le_trans (add_le_add_left (norm_add_le _ _) _) ?_
  have b := norm_sub_le (2*e 1 x) (3*e 3 x)
  norm_num [norm_mul,he] at b ⊢
  linarith

theorem certificate :
    ∃ t : ℝ, (∀ x, ‖f x‖ ≤ ‖f t‖) ∧ 7 ≤ ‖f t‖ ∧ ‖f t‖ ≤ 14 ∧
      (2:ℝ) + 3 + 4 + 5 = 14 ∧ (∀ M : ℝ, 2+3+4+5 ≤ 2*M → 7 ≤ M) := by
  have c : Continuous f := by unfold f e; fun_prop
  have p : Function.Periodic f 1 := fun t => by simp only [f,period _ t]
  obtain ⟨t,_,h⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)) c.norm.continuousOn
  have m (x : ℝ) : ‖f x‖ ≤ ‖f t‖ := by
    have b : f (Int.fract x) = f x := by simpa only [Int.fract,mul_one] using (p.int_mul ⌊x⌋).sub_eq x
    rw [← b]
    exact h ⟨Int.fract_nonneg x,(Int.fract_lt_one x).le⟩
  exact ⟨t,m,lower.trans (m _),upper t,by norm_num,fun M hM => by linarith⟩
end Arche.Lessons.Astra.ClaimsDevAnaFourierLacunaryWeighingWithPowersOfThree2.Bounds
