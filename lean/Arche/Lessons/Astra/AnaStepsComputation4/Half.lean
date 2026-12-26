import Mathlib
namespace Arche.Lessons.Astra.AnaStepsComputation4.Half
open Real Asymptotics Filter Finset
noncomputable section

def z (n : ℕ) : ℝ := (1+1/(n:ℝ))^n

lemma logBound (n : ℕ) (hn : 4 ≤ n) :
    |log (z n) - (1-1/(2*(n:ℝ)))| ≤ 2*(1/(n:ℝ)^2) := by
  have hn' : 4 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  let x := 1/(n:ℝ)
  have hx : 0 ≤ x := by unfold x; positivity
  have hs : x ≤ 1/4 := one_div_le_one_div_of_le (by norm_num) hn'
  have r := abs_log_sub_add_sum_range_le (x := -x) (by rw [abs_neg,abs_of_nonneg hx]; linarith) 2
  norm_num [Finset.sum_range_succ,abs_of_nonneg hx] at r
  have d : x^3 / (1-x) ≤ 2*x^3 := by
    rw [div_le_iff₀ (by linarith : 0 < 1-x)]
    nlinarith [mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ x^3)]
  rw [z,Real.log_pow]
  convert mul_le_mul_of_nonneg_left (r.trans d) hp.le using 1
  · rw [← abs_of_nonneg hp.le,← abs_mul,abs_of_nonneg hp.le]
    congr 1
    unfold x
    field_simp
    ring
  · unfold x
    field_simp

lemma errorBound (n : ℕ) (hn : 4 ≤ n) :
    |z n - exp 1*(1-1/(2*(n:ℝ)))| ≤ 3*exp 1*(1/(n:ℝ)^2) := by
  have hn' : 4 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  let u := log (z n) - 1
  have d : |u| ≤ 1/(n:ℝ) := by
    have e : 2*(1/(n:ℝ)^2) ≤ 1/(2*(n:ℝ)) := by field_simp; linarith
    have r := abs_le.mp ((logBound n hn).trans e)
    have f : 1/(n:ℝ) = 2*(1/(2*(n:ℝ))) := by ring
    unfold u
    rw [f]
    exact abs_le.mpr ⟨by linarith, by linarith [show 0 < 1/(2*(n:ℝ)) by positivity]⟩
  have s := Real.abs_exp_sub_one_sub_id_le (d.trans (by rw [div_le_iff₀ hp]; linarith))
  rw [← sq_abs u] at s
  have p := s.trans (pow_le_pow_left₀ (abs_nonneg _) d 2 |>.trans_eq (by rw [div_pow,one_pow]))
  have eq : z n = exp 1 * exp u := by
    rw [← exp_add,show 1+u = log (z n) by unfold u; ring,exp_log (by unfold z; positivity)]
  calc
    _ = |exp 1*((exp u - 1 - u) + (log (z n) - (1-1/(2*(n:ℝ)))))| := by
      congr 1
      unfold u
      linear_combination eq
    _ ≤ _ := by
      rw [abs_mul,abs_of_pos (exp_pos 1)]
      exact (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add p (logBound n hn)))
        (exp_pos 1).le).trans_eq (by ring)

theorem logarithm :
    (fun n : ℕ => log (z n) - (1-1/(2*(n:ℝ)))) =O[atTop] (fun n => 1/(n:ℝ)^2) := by
  refine isBigO_iff.mpr ⟨2, ?_⟩
  filter_upwards [eventually_ge_atTop 4] with n hn
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity : 0 ≤ 1/(n:ℝ)^2)]
  exact logBound n hn

theorem expansion :
    (fun n : ℕ => z n - exp 1*(1-1/(2*(n:ℝ)))) =O[atTop] (fun n => 1/(n:ℝ)^2) := by
  refine isBigO_iff.mpr ⟨3*exp 1, ?_⟩
  filter_upwards [eventually_ge_atTop 4] with n hn
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity : 0 ≤ 1/(n:ℝ)^2)]
  exact errorBound n hn

theorem extrapolation :
    (fun n : ℕ => 2*z (2*n) - z n - exp 1) =O[atTop] (fun n => 1/(n:ℝ)^2) := by
  refine isBigO_iff.mpr ⟨9/2*exp 1, ?_⟩
  filter_upwards [eventually_ge_atTop 4] with n hn
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity : 0 ≤ 1/(n:ℝ)^2)]
  have e := errorBound (2*n) (by omega)
  rw [Nat.cast_mul,Nat.cast_ofNat] at e
  rw [show 2*z (2*n) - z n - exp 1 =
    2*(z (2*n)-exp 1*(1-1/(2*(2*(n:ℝ))))) - (z n-exp 1*(1-1/(2*(n:ℝ)))) by ring]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact (add_le_add (mul_le_mul_of_nonneg_left e (by norm_num : (0:ℝ) ≤ 2))
    (errorBound n hn)).trans_eq (by ring)

theorem numbers :
    z 1 = 2 ∧ z 2 = 9/4 ∧ z 4 = 625/256 ∧
    2*z 2-z 1 = 5/2 ∧ 2*z 4-z 2 = 337/128 ∧
    2.718 < exp 1 ∧ exp 1 < 2.719 ∧
    |2*z 4-z 2-exp 1| < |2*z 2-z 1-exp 1| ∧
    |2*z 2-z 1-exp 1| < |z 4-exp 1| ∧ (1+2:ℕ) < 4 := by
  have e := Real.exp_one_gt_d9
  norm_num [z]
  repeat' first | constructor | rw [abs_of_neg (by linarith)] | linarith [Real.exp_one_lt_d9]

theorem certificate : (type_of% logarithm) ∧ (type_of% expansion) ∧
    (type_of% extrapolation) ∧ (type_of% numbers) :=
  ⟨logarithm, expansion, extrapolation, numbers⟩

end
end Arche.Lessons.Astra.AnaStepsComputation4.Half
