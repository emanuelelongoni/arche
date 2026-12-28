import Mathlib

namespace Arche.Lessons.Astra.ClaimsToAlgebra1.Settling
open Set Filter Topology MeasureTheory

theorem certificate (k g : ℝ → ℝ) (hc : ContinuousOn k (Ici 0))
    (hk : IntegrableOn k (Ici 0)) (hg : ContinuousOn g (Ici 0))
    (G : ℝ) (hl : Tendsto g atTop (𝓝 G)) :
    Tendsto (fun t => ∫ s in 0..t, k (t-s) * g s) atTop
      (𝓝 (G * ∫ s in Ici (0:ℝ), k s)) := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp (hl.norm.eventually (gt_mem_nhds (lt_add_one ‖G‖)))
  obtain ⟨A,hA⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hg.mono (Icc_subset_Ici_self : Icc (0:ℝ) T ⊆ Ici 0))
  let B := max A (‖G‖+1)
  have bound (x : ℝ) (hx : 0 ≤ x) : ‖g x‖ ≤ B := by
    rcases le_total x T with ht|ht
    · exact le_max_of_le_left (hA x ⟨hx,ht⟩)
    · exact le_max_of_le_right (hT x ht).le
  have hB : 0 ≤ B := (norm_nonneg _).trans (bound 0 le_rfl)
  let H (t s : ℝ) := k (max 0 s) * g (max 0 (t-s))
  let F (t : ℝ) := (Iic t).indicator (H t)
  have cont (t : ℝ) : Continuous (H t) :=
    (hc.comp_continuous (by fun_prop : Continuous (fun s : ℝ => max 0 s))
      (fun s => le_max_left 0 s)).mul
    (hg.comp_continuous (by fun_prop : Continuous (fun s : ℝ => max 0 (t-s)))
      (fun s => le_max_left 0 (t-s)))
  have lim : Tendsto (fun t => ∫ s in Ioi (0:ℝ), F t s) atTop
      (𝓝 (∫ s in Ioi (0:ℝ), G * k s)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun s => ‖k s‖ * B)
    · exact Eventually.of_forall fun t => ((cont t).aestronglyMeasurable.indicator measurableSet_Iic)
    · refine Eventually.of_forall fun t => ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      by_cases he : s ≤ t
      · rw [show F t s = H t s from indicator_of_mem he _]
        unfold H
        rw [norm_mul]
        simp only [max_eq_right (le_of_lt hs : 0 ≤ s)]
        exact mul_le_mul_of_nonneg_left (bound _ (le_max_left _ _)) (norm_nonneg _)
      · rw [show F t s = 0 from indicator_of_notMem he _, norm_zero]
        exact mul_nonneg (norm_nonneg _) hB
    · exact (hk.mono_set Ioi_subset_Ici_self).norm.mul_const B
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have ht : Tendsto (fun t : ℝ => t-s) atTop atTop := by
        simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-s) tendsto_id
      rw [mul_comm]
      refine ((hl.comp ht).const_mul (k s)).congr' ?_
      filter_upwards [eventually_ge_atTop s] with t h
      simp [F, H, h, max_eq_right (le_of_lt hs : 0 ≤ s)]
  rw [integral_const_mul, ← integral_Ici_eq_integral_Ioi] at lim
  refine lim.congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  have eq := intervalIntegral.integral_comp_sub_left (fun s => k (t-s)*g s) (a := 0) (b := t) t
  simp only [sub_sub_cancel, sub_self, sub_zero] at eq
  rw [← eq, intervalIntegral.integral_of_le ht]
  unfold F
  rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
    inter_comm, Ioi_inter_Iic]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  simp [H, max_eq_right hs.1.le, max_eq_right (sub_nonneg.mpr hs.2)]

end Arche.Lessons.Astra.ClaimsToAlgebra1.Settling
