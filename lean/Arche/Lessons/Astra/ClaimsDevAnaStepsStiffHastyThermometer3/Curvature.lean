import Arche.Lessons.Astra.ClaimsDevAnaStepsStiffHastyThermometer1.Solution

set_option autoImplicit false
namespace Arche.Lessons.Astra.ClaimsDevAnaStepsStiffHastyThermometer3.Curvature
noncomputable section

open Real Arche.Lessons.Astra.ClaimsDevAnaStepsStiffHastyThermometer1.Solution

lemma second (t : ℝ) :
    HasDerivAt (deriv y) (-a * cos t - b * sin t - 10^6 * a * exp (-1000*t)) t := by
  have v : deriv y = fun s => -1000 * (y s - cos s) :=
    funext fun s => (certificate.1 s).deriv
  rw [v]
  convert (((certificate.1 t).sub (hasDerivAt_cos t)).const_mul (-1000:ℝ)) using 1
  unfold y a b
  ring

theorem bounds :
    (∀ t : ℝ, 0.02 ≤ t → |deriv (deriv y) t| < 1.01) ∧
    deriv (deriv y) 0 < -900000 := by
  refine ⟨?_, by rw [(second 0).deriv]; norm_num [a,b]⟩
  intro t ht
  have h : 200000000 < exp (1000*t) := by
    calc
      (200000000:ℝ) < (2.7:ℝ)^20 := by norm_num
      _ ≤ exp 1 ^ 20 := pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _
      _ = exp ((20:ℕ) * (1:ℝ)) := (exp_natCast_mul _ _).symm
      _ ≤ exp (1000*t) := exp_le_exp.mpr (by norm_num; linarith)
  have he : exp (-1000*t) < 1/200000000 := by
    rw [neg_mul, exp_neg, ← one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) h
  rw [(second t).deriv, abs_lt]
  unfold a b
  constructor <;> linarith [cos_le_one t, neg_one_le_cos t, sin_le_one t,
    neg_one_le_sin t, exp_pos (-1000*t)]

end
end Arche.Lessons.Astra.ClaimsDevAnaStepsStiffHastyThermometer3.Curvature
