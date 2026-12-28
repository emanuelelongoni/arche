import Mathlib
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevPhysForceTwoBodiesThrowTheRoadAway1.Bounds
open Real

lemma small (x : ℝ) (hx : 0 ≤ x) (h : x ≤ 1) :
    |exp x - (1+x+x^2/2+x^3/6+x^4/24)| ≤ x^5/100 := by
  have e := exp_bound (x:=x) (by rwa [abs_of_nonneg hx]) (n:=5) (by decide)
  rw [abs_of_nonneg hx] at e
  norm_num [Finset.sum_range_succ,Nat.factorial] at e
  convert e using 1; ring

theorem stages :
    (2.11 < log (100/12) ∧ log (100/12) < 2.13) ∧
    (3.21 < log 25 ∧ log 25 < 3.22) ∧ log 25 > 3/2 * log (100/12) := by
  have h0 : 2.11 < log (100/12) := by
    rw [lt_log_iff_exp_lt (by norm_num),show (2.11:ℝ) = ↑(2:ℕ)*1+0.11 by norm_num,
      exp_add,exp_natCast_mul]
    have b := abs_le.mp (small 0.11 (by norm_num) (by norm_num))
    grw [exp_one_lt_d9.le,sub_le_iff_le_add.mp b.2]
    norm_num
  have h1 : log (100/12) < 2.13 := by
    rw [log_lt_iff_lt_exp (by norm_num),show (2.13:ℝ) = ↑(2:ℕ)*1+0.13 by norm_num,
      exp_add,exp_natCast_mul]
    have b := abs_le.mp (small 0.13 (by norm_num) (by norm_num))
    grw [← exp_one_gt_d9.le,← le_sub_iff_add_le.mp b.1]
    norm_num
  have h2 : 3.21 < log (25) := by
    rw [lt_log_iff_exp_lt (by norm_num),show (3.21:ℝ) = ↑(3:ℕ)*1+0.21 by norm_num,
      exp_add,exp_natCast_mul]
    have b := abs_le.mp (small 0.21 (by norm_num) (by norm_num))
    grw [exp_one_lt_d9.le,sub_le_iff_le_add.mp b.2]
    norm_num
  have h3 : log (25) < 3.22 := by
    rw [log_lt_iff_lt_exp (by norm_num),show (3.22:ℝ) = ↑(3:ℕ)*1+0.22 by norm_num,
      exp_add,exp_natCast_mul]
    have b := abs_le.mp (small 0.22 (by norm_num) (by norm_num))
    grw [← exp_one_gt_d9.le,← le_sub_iff_add_le.mp b.1]
    norm_num
  exact ⟨⟨h0,h1⟩,⟨h2,h3⟩,by linarith⟩

theorem trip (u p : ℝ) (hu : 0 < u) (hp : 0 < p) (e : u * log (1/p) = 4*u) :
    p = exp (-4) ∧ 1/55 < p ∧ p < 1/54 := by
  have l : log (1/p) = 4 := mul_left_cancel₀ hu.ne' (by linarith)
  rw [one_div,log_inv] at l
  have eq : p = exp (-4) := by rw [← show log p = -4 by linarith,exp_log hp]
  refine ⟨eq,?_⟩
  rw [eq,exp_neg,← one_div,show (4:ℝ) = ↑(4:ℕ)*1 by norm_num,exp_natCast_mul]
  constructor
  · apply one_div_lt_one_div_of_lt (by positivity)
    grw [exp_one_lt_d9.le]
    norm_num
  · apply one_div_lt_one_div_of_lt (by norm_num)
    grw [← exp_one_gt_d9.le]
    norm_num
end Arche.Lessons.Astra.ClaimsDevPhysForceTwoBodiesThrowTheRoadAway1.Bounds
