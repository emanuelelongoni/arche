import Arche.Lessons.Astra.AnaSpreadHeatWave1.Shared

namespace Arche.Lessons.Astra.AnaSpreadHeatWave1.Slope
open Real Shared

lemma derivative {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (K t) (-x/(2*t) * K t x) x := by
  unfold K
  convert (((((hasDerivAt_id' x).pow 2).neg.div_const (4*t)).exp).const_mul
    (1 / √(4*π*t))) using 1
  simp only [Pi.neg_apply,Pi.pow_apply]
  field_simp
  ring

/-- The squared comparison uses r ≤ exp (r - 1), with r = x²/(2t). -/
lemma maximum {t : ℝ} (ht : 0 < t) :
    (√(2*t) * exp (-((√(2*t))^2)/(4*t)) = √(2*t)*exp (-1/2)) ∧
    ∀ x : ℝ, 0 ≤ x → x * exp (-(x^2)/(4*t)) ≤ √(2*t)*exp (-1/2) := by
  constructor
  · rw [sq_sqrt (by positivity), show -(2*t)/(4*t) = -1/2 by field_simp; norm_num]
  intro x hx
  rw [← sq_le_sq₀ (by positivity) (by positivity),mul_pow,mul_pow,sq_sqrt (by positivity),
    sq (exp _),sq (exp _),← exp_add,← exp_add]
  have he : x^2/(2*t) ≤ exp (x^2/(2*t)-1) := by linarith [add_one_le_exp (x^2/(2*t)-1)]
  rw [div_le_iff₀ (by positivity)] at he
  refine (mul_le_mul_of_nonneg_right he (exp_pos _).le).trans ?_
  rw [mul_comm (exp _), mul_assoc, ← exp_add]
  apply le_of_eq
  congr 2
  ring

lemma constant {t : ℝ} (ht : 0 < t) :
    √(2*t)*exp (-1/2) / (2*t*√(4*π*t)) = 1/(t*√(8*π*exp 1)) := by
  rw [← sq_eq_sq₀ (by positivity) (by positivity),div_pow,div_pow,mul_pow,
    sq_sqrt (by positivity),sq (exp _),← exp_add,show (-1:ℝ)/2 + -1/2 = -1 by ring,exp_neg,
    mul_pow,mul_pow t,sq_sqrt (by positivity),sq_sqrt (by positivity)]
  field_simp
  ring

lemma abs_deriv {t : ℝ} (ht : 0 < t) (x : ℝ) :
    |deriv (K t) x| = |x| * exp (-(|x|^2)/(4*t)) / (2*t*√(4*π*t)) := by
  rw [(derivative ht x).deriv,abs_mul,abs_div,abs_neg,abs_of_pos (by positivity : 0 < 2*t),
    abs_of_pos (by unfold K; positivity : 0 < K t x),sq_abs]
  unfold K
  ring

lemma slope {t : ℝ} (ht : 0 < t) (x : ℝ) :
    |deriv (K t) x| ≤ 1/(t*√(8*π*exp 1)) := by
  rw [abs_deriv ht, ← constant ht]
  exact div_le_div_of_nonneg_right ((maximum ht).2 _ (abs_nonneg x)) (by positivity)

lemma attained {t : ℝ} (ht : 0 < t) :
    |deriv (K t) (√(2*t))| = 1/(t*√(8*π*exp 1)) := by
  rw [abs_deriv ht,abs_of_nonneg (sqrt_nonneg _),(maximum ht).1,constant ht]

lemma shift {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    |K t (x-y) - K t x| ≤ (1/(t*√(8*π*exp 1))) * |y| := by
  have h := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun z _ => (derivative ht z).differentiableAt)
    (fun z _ => by rw [Real.norm_eq_abs]; exact slope ht z)
    (Set.mem_univ x) (Set.mem_univ (x-y))
  simpa only [Real.norm_eq_abs, show x-y-x = -y by ring,abs_neg] using h

end Arche.Lessons.Astra.AnaSpreadHeatWave1.Slope
