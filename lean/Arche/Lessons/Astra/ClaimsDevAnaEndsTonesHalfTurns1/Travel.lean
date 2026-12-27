import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaEndsTonesHalfTurns1.Travel
open Real Set
noncomputable section

def tau : ℝ := ∫ x in (0 : ℝ)..1, 1 / √(1/7 + x)

lemma integral : tau = 2 * (√(8/7) - √(1/7)) := by
  have pos (x : ℝ) (hx : x ∈ uIcc (0 : ℝ) 1) : 0 < 1/7 + x := by
    rw [uIcc_of_le zero_le_one] at hx
    linarith [hx.1]
  have h : ContinuousOn (fun x : ℝ => 1 / √(1/7 + x)) (uIcc (0 : ℝ) 1) :=
    continuousOn_const.div (by fun_prop) (fun x hx => (sqrt_pos.2 (pos x hx)).ne')
  unfold tau
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x : ℝ => 2 * √(1/7 + x)) _ h.intervalIntegrable]
  · rw [add_zero, show (1:ℝ)/7 + 1 = 8/7 by norm_num, mul_sub]
  · intro x hx
    have d := (((hasDerivAt_id' x).const_add ((1:ℝ)/7)).sqrt (pos x hx).ne').const_mul 2
    convert d using 1
    ring

theorem travel : tau = 2 * (√(8/7) - √(1/7)) ∧
    1.3821 < tau ∧ tau < 1.3823 ∧ 2.272 < π / tau ∧ π / tau < 2.274 := by
  have a : 1.06904 < √(8/7) := lt_sqrt_of_sq_lt (by norm_num)
  have b : √(8/7) < 1.06905 := (sqrt_lt' (by norm_num)).2 (by norm_num)
  have c : 0.37796 < √(1/7) := lt_sqrt_of_sq_lt (by norm_num)
  have d : √(1/7) < 0.37797 := (sqrt_lt' (by norm_num)).2 (by norm_num)
  have l : 1.3821 < tau := by linarith [integral]
  have u : tau < 1.3823 := by linarith [integral]
  have p : 0 < tau := by linarith
  exact ⟨integral, l, u, (lt_div_iff₀ p).2 (by linarith [pi_gt_d4]),
    (div_lt_iff₀ p).2 (by linarith [pi_lt_d4])⟩

/-- The two frequency bounds conditional on the first and third rounding
intervals in m1. Endpoints are allowed, independently of tie breaking. -/
theorem frequencies {l₁ l₃ : ℝ} (first : l₁ ∈ Icc 5.0345 5.0355)
    (third : l₃ ∈ Icc 46.3455 46.3465) :
    2.243 < √l₁ ∧ √l₁ < 2.245 ∧ 2.269 < √l₃ / 3 ∧ √l₃ / 3 < 2.270 := by
  refine ⟨lt_sqrt_of_sq_lt (by linarith [first.1]), (sqrt_lt' (by norm_num)).2
    (by linarith [first.2]), (lt_div_iff₀ (by norm_num : (0:ℝ) < 3)).2 ?_,
    (div_lt_iff₀ (by norm_num : (0:ℝ) < 3)).2 ?_⟩
  · exact lt_sqrt_of_sq_lt (by linarith [third.1])
  · exact (sqrt_lt' (by norm_num)).2 (by linarith [third.2])

end
end Arche.Lessons.Astra.ClaimsDevAnaEndsTonesHalfTurns1.Travel
