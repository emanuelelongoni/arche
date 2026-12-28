import Arche.Lessons.Astra.ClaimsHeatWave1.Age
namespace Arche.Lessons.Astra.ClaimsHeatWave1.Forgotten
open MeasureTheory Real Age Set
noncomputable section

lemma envelope (s : ℝ) (hs : 0 ≤ s) : |2*s-1| * exp (-s) ≤ 1 := by
  rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _),one_mul]
  apply abs_le.mpr
  constructor
  · linarith [add_one_le_exp s]
  · have hp : (s/2+1)^2 ≤ exp (s/2)^2 := by
      gcongr
      exact add_one_le_exp _
    rw [sq (exp _),← exp_add,show s/2+s/2=s by ring] at hp
    nlinarith [sq_nonneg (s-2)]

variable {t : ℝ} {f : ℝ → ℝ}

lemma firstD (ht : 0 < t) (x : ℝ) :
    HasDerivAt (K t) (-x/(2*t)*K t x) x := by
  have hd := (((((hasDerivAt_id' x).pow 2).neg).div_const (4*t)).exp).const_mul (√(4*π*t))⁻¹
  convert hd using 1
  · rfl
  · simp [K,Pi.pow_apply]; ring

lemma secondD (ht : 0 < t) (x : ℝ) :
    |iteratedDeriv 2 (K t) x| ≤ K t 0 / (2*t) := by
  let s := x^2/(4*t)
  have hs : 0 ≤ s := by unfold s; positivity
  have hd := ((((hasDerivAt_id' x).neg).div_const (2*t)).mul (firstD ht x)).deriv
  have eq : deriv (K t) = fun y => -y/(2*t)*K t y := funext fun y => (firstD ht y).deriv
  have he : iteratedDeriv 2 (K t) x = K t 0 / (2*t) * (2*s-1) * exp (-s) := by
    rw [iteratedDeriv_succ,iteratedDeriv_one,eq]
    change deriv (fun y => -y/(2*t)*K t y) x = -1/(2*t)*K t x + -x/(2*t)*(-x/(2*t)*K t x) at hd
    rw [hd]
    unfold K s
    simp only [zero_pow (by decide : 2 ≠ 0),neg_zero,zero_div,exp_zero,mul_one,neg_div]
    field_simp
    ring
  have hp : 0 ≤ K t 0 / (2*t) := by unfold K; positivity
  rw [he,abs_mul,abs_mul,abs_of_nonneg hp,abs_of_pos (exp_pos _),mul_assoc]
  exact mul_le_of_le_one_right hp (envelope s hs)

lemma remainder (ht : 0 < t) (x c y : ℝ) :
    |K t (x-y) - (K t (x-c) + (c-y)*deriv (K t) (x-c))| ≤
    K t 0 / (4*t) * (y-c)^2 := by
  by_cases hy : c = y
  · subst y; simp
  have ne : x-c ≠ x-y := by intro h; apply hy; linarith
  have hf : ContDiff ℝ 2 (K t) := by unfold K; fun_prop
  obtain ⟨z,_,e⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) ne hf.contDiffOn
  have d := iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc ne)
    (show ContDiffAt ℝ 1 (K t) (x-c) from (hf.of_le (by norm_num)).contDiffAt) left_mem_uIcc
  rw [taylorWithinEval_succ _ 0,taylor_within_zero_eval,Nat.zero_add,d,iteratedDeriv_one] at e
  norm_num [Nat.factorial,smul_eq_mul] at e
  have eq : K t (x-y) - (K t (x-c) + (c-y)*deriv (K t) (x-c)) =
      iteratedDeriv 2 (K t) z * (y-c)^2 / 2 := by linarith
  rw [eq,abs_div,abs_mul,abs_of_nonneg (sq_nonneg (y-c)),abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (secondD ht z)
    (sq_nonneg _)) (by norm_num : (0:ℝ)≤2)).trans (le_of_eq (by ring))

theorem certificate (hf : Continuous f) (hs : HasCompactSupport f) (hn : ∀ x, 0 ≤ f x)
    (hm : 0 < mass f) (ht : 0 < t) (x : ℝ) :
    |heat f t x - mass f * K t (x-center f)| ≤ spread f / (4*t) * mass f * K t 0 := by
  let c := center f
  let A := K t (x-c)
  let B := deriv (K t) (x-c)
  let D := K t 0 / (4*t)
  let P (y : ℝ) := A + (c-y)*B
  have hi : Integrable f := hf.integrable_of_hasCompactSupport hs
  have hj := weighted hf hs (fun y => y) continuous_id
  have hp := weighted hf hs P (by unfold P; fun_prop)
  have hk := weighted hf hs (fun y => K t (x-y)) (by unfold K; fun_prop)
  have hq := weighted hf hs (fun y => (y-c)^2) (by fun_prop)
  have lin : (∫ y, P y * f y) = mass f * A := by
    have eq (y : ℝ) : P y * f y = (A+c*B)*f y - B*(y*f y) := by unfold P; ring
    simp_rw [eq]
    rw [integral_sub (hi.const_mul _) (hj.const_mul _),integral_const_mul,integral_const_mul]
    change (A+c*B)*mass f - B*(∫ y, y*f y) = _
    unfold c Age.center
    field_simp
    ring
  change |(∫ y, K t (x-y)*f y) - mass f * A| ≤ _
  rw [← lin,← integral_sub hk hp, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hR : Integrable (fun y => D*((y-c)^2*f y)) := hq.const_mul D
  have hL : Integrable (fun y => ‖K t (x-y)*f y - P y*f y‖) := (hk.sub hp).norm
  refine (integral_mono hL hR ?_).trans ?_
  · intro y
    dsimp only
    rw [← sub_mul,Real.norm_eq_abs,abs_mul,abs_of_nonneg (hn y),← mul_assoc]
    exact mul_le_mul_of_nonneg_right (remainder ht x c y) (hn y)
  · rw [integral_const_mul]
    unfold spread D c
    exact le_of_eq (by field_simp)

end
end Arche.Lessons.Astra.ClaimsHeatWave1.Forgotten
