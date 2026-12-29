import Mathlib
open Filter Topology
namespace Arche.Lessons.Astra.ClaimsDevAnaLaplaceAbelHillFromTimes1.Kernel
open Set Real MeasureTheory
theorem certificate {h : ℝ} (hp : 0 < h) :
    (∫ y in Ioo 0 h, 1 / Real.sqrt (h-y)) = 2 * Real.sqrt h := by
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hp.le,
    intervalIntegral.integral_comp_sub_left (fun x => 1 / Real.sqrt x), sub_self, sub_zero]
  have eq : (fun x : ℝ => 1 / Real.sqrt x) = fun x => x ^ (-(1/2:ℝ)) := by
    funext x
    rw [one_div,Real.rpow_neg_eq_inv_rpow,← Real.sqrt_eq_rpow,Real.sqrt_inv]
  rw [eq,integral_rpow (Or.inl (by norm_num : (-1:ℝ) < -(1/2))),
    show -(1/2:ℝ)+1 = 1/2 by norm_num, Real.zero_rpow (by norm_num),← Real.sqrt_eq_rpow]
  ring
end Arche.Lessons.Astra.ClaimsDevAnaLaplaceAbelHillFromTimes1.Kernel
