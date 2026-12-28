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
  unfold K
  simp
  <;> ring

lemma secondD (ht : 0 < t) (x : ℝ) :
    |iteratedDeriv 2 (K t) x| ≤ K t 0 / (2*t) := by
  let s := x^2/(4*t)
  have hs : 0 ≤ s := by unfold s; positivity
  have hd := ((((hasDerivAt_id' x).neg).div_const (2*t)).mul (firstD ht x)).deriv
  have eq : deriv (K t) = fun y => -y/(2*t)*K t y := funext fun y => (firstD ht y).deriv
  have he : iteratedDeriv 2 (K t) x = K t 0 / (2*t) * (2*s-1) * exp (-s) := by
    rw [iteratedDeriv_succ,iteratedDeriv_one,eq]
    simp only [Pi.mul_apply] at hd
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
  rw [taylorWithinEval_succ _ 0,taylor_within_zero_eval,d,iteratedDeriv_one] at e
  norm_num [Nat.factorial,smul_eq_mul] at e
  have eq : K t (x-y) - (K t (x-c) + (c-y)*deriv (K t) (x-c)) =
      iteratedDeriv 2 (K t) z * (y-c)^2 / 2 := by linarith
  rw [eq,abs_div,abs_mul,abs_of_nonneg (sq_nonneg _),abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (secondD ht z)
    (sq_nonneg _)) (by norm_num : (0:ℝ)≤2)).trans (le_of_eq (by ring))
