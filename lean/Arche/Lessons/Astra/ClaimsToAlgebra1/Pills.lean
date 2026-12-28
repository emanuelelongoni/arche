import Mathlib

namespace Arche.Lessons.Astra.ClaimsToAlgebra1.Pills
open Set MeasureTheory Filter Topology

theorem certificate (k : ℝ → ℝ) (hc : ContinuousOn k (Ici 0))
    (hk : IntegrableOn k (Ici 0)) (hp : ∀ t ∈ Ici (0 : ℝ), 0 ≤ k t)
    (τ : ℝ) (ht : 0 < τ) :
    (∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) τ), Summable (fun n : ℕ => k (t+n*τ))) ∧
    (1 / τ) * (∫ t in (0:ℝ)..τ, ∑' n : ℕ, k (t+n*τ)) =
    (1 / τ) * ∫ t in Ici (0:ℝ), k t := by
  let F (n : ℕ) (t : ℝ) := k (t+n*τ)
  have hi (n : ℕ) : IntegrableOn (F n) (Ioc (0:ℝ) τ) := by
    have h : ContinuousOn (F n) (Icc (0:ℝ) τ) :=
      hc.comp (continuousOn_id.add continuousOn_const) (fun t h => add_nonneg h.1 (by positivity))
    exact h.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have he (n : ℕ) : (∫ t in Ioc (0:ℝ) τ, F n t) = ∫ t in n*τ..↑(n+1 : ℕ)*τ, k t := by
    rw [← intervalIntegral.integral_of_le ht.le]
    unfold F
    rw [intervalIntegral.integral_comp_add_right, zero_add]
    push_cast
    rw [add_mul, one_mul, add_comm τ]
  have hn (n : ℕ) : ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) τ), 0 ≤ F n t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact hp _ (add_nonneg ht.1.le (by positivity))
  have hs : HasSum (fun n => ∫ t in Ioc (0:ℝ) τ, F n t) (∫ t in Ici (0:ℝ), k t) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun n => integral_nonneg_of_ae (hn n)),
      integral_Ici_eq_integral_Ioi]
    have hl : Tendsto (fun n : ℕ => (n:ℝ)*τ) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const ht
    refine (intervalIntegral_tendsto_integral_Ioi 0 (hk.mono_set Ioi_subset_Ici_self) hl).congr ?_
    intro n
    simp_rw [he]
    have H := intervalIntegral.sum_integral_adjacent_intervals
      (a := fun j : ℕ => (j:ℝ)*τ) (n := n) (f := k) (μ := volume) (by
        intro j _
        apply ContinuousOn.intervalIntegrable_of_Icc (by push_cast; nlinarith)
        exact hc.mono fun t ht => le_trans (by positivity) ht.1)
    simpa using H.symm
  have sn : Summable (fun n => ∫ t in Ioc (0:ℝ) τ, ‖F n t‖) := by
    apply hs.summable.congr
    intro n
    apply integral_congr_ae
    filter_upwards [hn n] with t ht using (Real.norm_of_nonneg ht).symm
  constructor
  · have heq (n : ℕ) : eLpNorm (F n) 1 (volume.restrict (Ioc (0:ℝ) τ)) =
        ENNReal.ofReal (∫ t in Ioc (0:ℝ) τ, ‖F n t‖) := by
      rw [eLpNorm_one_eq_lintegral_eNorm (hi n).1, ofReal_integral_norm_eq_lintegral_eNorm (hi n)]
    have hae : ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) τ), Summable (fun n : ℕ => ‖F n t‖) := by
      apply summable_norm_of_tsum_eLpNorm_ne_top (p := 1) le_rfl
      simp_rw [heq]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => integral_nonneg fun t => norm_nonneg (F i t)) sn]
      exact ENNReal.ofReal_ne_top
    filter_upwards [hae] with t h using h.of_norm
  rw [intervalIntegral.integral_of_le ht.le]
  exact congrArg ((1/τ) * ·) ((integral_tsum_of_summable_integral_norm (F := F) hi sn).symm.trans hs.tsum_eq)

end Arche.Lessons.Astra.ClaimsToAlgebra1.Pills
