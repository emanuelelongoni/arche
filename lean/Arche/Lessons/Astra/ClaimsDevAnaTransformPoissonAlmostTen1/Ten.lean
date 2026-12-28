import Arche.Lessons.GammaFunction.Theta


namespace Arche.Lessons.Astra.ClaimsDevAnaTransformPoissonAlmostTen1.Ten

open Real HurwitzKernelBounds Arche.Lessons.GammaFunction.Theta

set_option maxRecDepth 8192
set_option maxHeartbeats 800000
private lemma small :
    exp (-π * 100) / (1 - exp (-π * 100)) < (1:ℝ) / 10^135 / 20 := by
  have large : 20 * (10:ℝ)^135 + 1 < exp (π * 100) := by
    calc
      _ < (21990:ℝ)^31 * 54 := by norm_num
      _ ≤ (2.718:ℝ)^314 := by
        rw [show 314 = 10*31+4 by decide, pow_add, pow_mul]
        gcongr <;> norm_num
      _ ≤ exp 1 ^ 314 := by gcongr; linarith [exp_one_gt_d9]
      _ ≤ _ := by
        rw [← exp_natCast_mul, exp_le_exp]
        norm_num
        linarith [pi_gt_d2]
  have h : 0 < exp (π*100) - 1 := by linarith
  have he := exp_pos (π*100)
  rw [neg_mul, exp_neg, show (exp (π*100))⁻¹ / (1 - (exp (π*100))⁻¹) =
      1 / (exp (π*100) - 1) by
        rw [show 1 - (exp (π*100))⁻¹ = (exp (π*100)-1) / exp (π*100) by field_simp]
        field_simp, div_div] 
  field_simp
  linarith

private lemma bounds :
    1 < theta 100 ∧ 10 * theta 100 - 10 < (1:ℝ) / 10^135 := by
  have ht : (0:ℝ) < 100 := by norm_num
  have eq : theta 100 = F_nat 0 0 100 + F_nat 0 1 100 := by
    have e := F_int_eq_of_mem_Icc 0 (Set.left_mem_Icc.mpr zero_le_one) ht
    rw [sub_zero,F_int,Function.Periodic.lift_coe] at e
    rw [← e,theta]
    apply tsum_congr
    intro n
    simp [g,f_int]
    ring_nf
  have lb : 1 ≤ F_nat 0 0 100 := by
    have h := (summable_f_nat 0 0 ht).le_tsum 0 (fun n _ => by unfold f_nat; positivity)
    simpa [f_nat,F_nat] using h
  have pos : 0 < F_nat 0 1 100 :=
    (summable_f_nat 0 1 ht).tsum_pos (fun _ => by unfold f_nat; positivity) 0
      (by unfold f_nat; positivity)
  have h := (le_abs_self _).trans_lt ((F_nat_zero_zero_sub_le ht).trans_lt small)
  have h' := F_nat_zero_le zero_le_one ht
  rw [one_pow,mul_one] at h'
  have j := (le_abs_self _).trans_lt (h'.trans_lt small)
  constructor <;> linarith

theorem certificate :
    let S := ∑' n : ℤ, exp (-π * (n:ℝ)^2 / 100)
    S = 10 * (∑' k : ℤ, exp (-100 * π * (k:ℝ)^2)) ∧
    10 < S ∧ S - 10 < (1:ℝ) / 10^135 := by
  intro S
  have h : S = 10 * theta 100 := by
    have h1 : S = theta (1/100) := by
      apply tsum_congr
      intro n
      unfold g
      ring_nf
    have hs : √(1/100:ℝ) = 1/10 := by
      apply (Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)).2
      norm_num
    rw [h1,inversion (by norm_num),hs]
    norm_num
  have e : theta 100 = ∑' k : ℤ, exp (-100 * π * (k:ℝ)^2) := by
    apply tsum_congr
    intro n
    unfold g
    ring_nf
  rw [h,← e]
  exact ⟨rfl,by linarith [bounds.1],bounds.2⟩

end Arche.Lessons.Astra.ClaimsDevAnaTransformPoissonAlmostTen1.Ten
