import Arche.Lessons.Astra.ClaimsDevAnaFourierGibbsGettingWorse1.Peak

open MeasureTheory Set
open scoped Real
open Arche.Lessons.FourierPointwise Shared Kernel Gibbs

namespace Arche.Lessons.Astra.ClaimsDevAnaFourierGibbsGettingWorse2.Peak

lemma slope (n : ℕ) (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t) (hu : t ≤ 1/(2*n+1)) :
    (t < 1/(2*((n:ℝ)+1)) → 0 < deriv (s n) t) ∧
    (1/(2*((n:ℝ)+1)) < t → deriv (s n) t < 0) := by
  have d : HasDerivAt (P n) (D n t) t :=
    intervalIntegral.integral_hasDerivAt_right ((D_cont n).intervalIntegrable 0 t)
      ((D_cont n).stronglyMeasurableAtFilter _ _) (D_cont n).continuousAt
  have ds : HasDerivAt (s n) (D n t - 1) t := by
    rw [show s n = fun x => P n x - x by funext x; exact s_eq n x]
    exact d.sub (hasDerivAt_id' t)
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  rw [le_div_iff₀ (by positivity)] at hu
  have half : t ≤ 1/2 := by nlinarith
  have sp := sin_pos ht half
  have tr := Real.sin_sub_sin ((2*n+1)*π*t) (π*t)
  rw [show ((2*(n:ℝ)+1)*π*t-π*t)/2 = n*π*t by ring,
    show ((2*(n:ℝ)+1)*π*t+π*t)/2 = (n+1)*π*t by ring] at tr
  have hπ := Real.pi_pos
  have hi : ((n:ℝ)+1)*π*t ≤ π := by
    nlinarith [mul_le_mul_of_nonneg_right hu hπ.le,show (0:ℝ) ≤ n*π*t by positivity]
  have a : 0 < 2*Real.sin (n*π*t) := mul_pos (by norm_num)
    (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith))
  rw [ds.deriv,sub_pos,sub_neg,D_quot n ht half,lt_div_iff₀ sp,div_lt_iff₀ sp,one_mul]
  constructor
  · intro h
    rw [lt_div_iff₀ (by positivity)] at h
    have b : 0 < Real.cos ((n+1)*π*t) := Real.cos_pos_of_mem_Ioo
      ⟨by nlinarith [show 0 ≤ ((n:ℝ)+1)*π*t by positivity],
      by linarith [mul_lt_mul_of_pos_right h hπ]⟩
    linarith [mul_pos a b]
  · intro h
    rw [div_lt_iff₀ (by positivity)] at h
    have b : Real.cos ((n+1)*π*t) < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt
      (by linarith [mul_lt_mul_of_pos_right h hπ]) (by linarith)
    linarith [mul_neg_of_pos_of_neg a b]

theorem peak (n : ℕ) (hn : 1 ≤ n) (hv : 1/2 ≤ s n (1/(2*((n:ℝ)+1)))) :
    IsGreatest (Set.range (s n)) (s n (1/(2*((n:ℝ)+1)))) ∧
    StrictMonoOn (s n) (Icc 0 (1/(2*((n:ℝ)+1)))) ∧
    StrictAntiOn (s n) (Icc (1/(2*((n:ℝ)+1))) (1/(2*n+1))) := by
  have c : Continuous (s n) := by unfold s sines; fun_prop
  have hb : 1/(2*((n:ℝ)+1)) ≤ 1/(2*n+1) := one_div_le_one_div_of_le (by positivity) (by linarith)
  refine ⟨ClaimsDevAnaFourierGibbsGettingWorse1.Peak.peak n hn hv, ?_, ?_⟩
  · refine strictMonoOn_of_deriv_pos (convex_Icc _ _) c.continuousOn fun t ht => ?_
    rw [interior_Icc] at ht
    exact (slope n hn ht.1 (ht.2.le.trans hb)).1 ht.2
  · refine strictAntiOn_of_deriv_neg (convex_Icc _ _) c.continuousOn fun t ht => ?_
    rw [interior_Icc] at ht
    exact (slope n hn (lt_trans (by positivity) ht.1) ht.2.le).2 ht.1

end Arche.Lessons.Astra.ClaimsDevAnaFourierGibbsGettingWorse2.Peak
