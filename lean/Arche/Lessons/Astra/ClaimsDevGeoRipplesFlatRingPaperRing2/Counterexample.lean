import Mathlib

open Filter Set
open scoped Topology

namespace Arche.Lessons.Astra.ClaimsDevGeoRipplesFlatRingPaperRing2.Counterexample

noncomputable section

def unit : Set ℝ := Icc 0 1

def wave (n : ℕ) (t : ℝ) : ℂ :=
  ((Real.sin ((n+1)*t)/(n+1) : ℝ) : ℂ)

def velocity (n : ℕ) (t : ℝ) : ℂ :=
  ((Real.cos ((n+1)*t) : ℝ) : ℂ)

private theorem maxima_tendsto (f : ℕ → ℝ → ℂ) (g : ℝ → ℂ)
    (hf : ∀ n, ContinuousOn (f n) unit) (hg : ContinuousOn g unit)
    (hu : TendstoUniformlyOn f g atTop unit) :
    ∃ d : ℕ → ℝ, (∀ n, IsGreatest ((fun t => dist (g t) (f n t)) '' unit) (d n)) ∧
      Tendsto d atTop (𝓝 0) := by
  have hc : IsCompact unit := isCompact_Icc
  have hn : unit.Nonempty := ⟨0, le_rfl, zero_le_one⟩
  have h (n : ℕ) := hc.exists_isMaxOn hn
    (show ContinuousOn (fun t => dist (g t) (f n t)) unit by
      simp only [dist_eq_norm]
      exact (hg.sub (hf n)).norm)
  choose p hp hmax using h
  let d (n : ℕ) := dist (g (p n)) (f n (p n))
  refine ⟨d, fun n => ⟨⟨p n, hp n, rfl⟩, ?_⟩, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact hmax n ht
  · apply Metric.tendsto_nhds.2
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu ε hε] with n hh
    simpa [Real.dist_eq, d, abs_of_nonneg dist_nonneg] using hh (p n) (hp n)

theorem lengths_of_near_curves :
    (∀ (f : ℕ → ℝ → ℂ) (g : ℝ → ℂ),
      (∀ n, ContinuousOn (f n) unit) → ContinuousOn g unit →
      TendstoUniformlyOn f g atTop unit →
      ∃ d : ℕ → ℝ, (∀ n, IsGreatest ((fun t => dist (g t) (f n t)) '' unit) (d n)) ∧
        Tendsto d atTop (𝓝 0)) ∧
    (∀ n t, HasDerivAt (wave n) (velocity n t) t) ∧
    (∀ n, Continuous (velocity n)) ∧
    TendstoUniformlyOn wave (fun _ => 0) atTop unit ∧
    ¬ TendstoUniformlyOn velocity (fun _ => 0) atTop unit := by
  refine ⟨maxima_tendsto, ?_, ?_, ?_, ?_⟩
  · intro n t
    have hN : (0 : ℝ) < (n : ℝ)+1 := by positivity
    have hd : HasDerivAt (fun x : ℝ => ((n : ℝ)+1)*x) ((n : ℝ)+1) t := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul ((n : ℝ)+1)
    unfold wave velocity
    simpa only [mul_div_cancel_right₀ _ (ne_of_gt hN)] using
      (hd.sin.div_const ((n : ℝ)+1)).ofReal_comp
  · intro n
    unfold velocity
    fun_prop
  · apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    have ht := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn t _
    rw [dist_comm, dist_eq_norm, sub_zero, wave, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < (n : ℝ)+1)]
    exact (div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)).trans_lt hn
  · intro h
    have ht := Metric.tendstoUniformlyOn_iff.mp h (1/2) (by norm_num)
    obtain ⟨n, hn⟩ := ht.exists
    have hbad := hn 0 (show (0 : ℝ) ∈ unit from ⟨le_rfl, zero_le_one⟩)
    rw [dist_comm, dist_eq_norm, sub_zero, velocity, mul_zero, Real.cos_zero, Complex.ofReal_one] at hbad
    norm_num at hbad

end

end Arche.Lessons.Astra.ClaimsDevGeoRipplesFlatRingPaperRing2.Counterexample
