import Mathlib

namespace Arche.Lessons.HilbertSpaces.Volterra
open MeasureTheory Set Filter Topology
open scoped Nat

noncomputable def K (n : ℕ) (s t : ℝ) : ℝ := (s-t)^n / n.factorial

private lemma integrateKernel (n : ℕ) (s t : ℝ) (h : t ≤ s) :
    (∫ u in Icc t s, K n u t) = K (n+1) s t := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h]
  unfold K
  rw [intervalIntegral.integral_div, intervalIntegral.integral_comp_sub_right
    (fun u => u^n), integral_pow, sub_self, zero_pow (Nat.succ_ne_zero _), sub_zero,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, div_div]

/-- x.ana.hilbert.volterra.solution, step 1. Uniform kernel bound on the triangle. -/
theorem bound (n : ℕ) {s t : ℝ} (ht : 0 ≤ t) (h : t ≤ s) (hs : s ≤ 1) :
    ‖K n s t‖ ≤ 1 / (n.factorial : ℝ) := by
  have p := sub_nonneg.mpr h
  unfold K
  rw [Real.norm_of_nonneg (by positivity)]
  exact div_le_div_of_nonneg_right (pow_le_one₀ p (by linarith)) (by positivity)

/-- x.ana.hilbert.volterra.solution, step 1. Exchange the triangular integrals. -/
theorem recurrence (n : ℕ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) {f : ℝ → ℂ}
    (hf : IntegrableOn f (Icc 0 s)) :
    (∫ u in Icc 0 s, ∫ t in Icc 0 u, (K n u t : ℂ) * f t) =
      ∫ t in Icc 0 s, (K (n+1) s t : ℂ) * f t := by
  let μ := volume.restrict (Icc 0 s)
  let F := fun u t => if t ≤ u then (K n u t : ℂ) * f t else 0
  have hi : Integrable (Function.uncurry F) (μ.prod μ) := by
    have hg : Integrable f μ := hf
    have major := ((integrable_const (μ := μ) (1 / (n.factorial : ℝ))).mul_prod hg.norm)
    apply major.mono'
    · have meas : Continuous (fun z : ℝ × ℝ => (K n z.1 z.2 : ℂ)) := by
        unfold K; fun_prop
      exact (meas.aestronglyMeasurable.mul (hg.comp_snd μ).aestronglyMeasurable).indicator
        (measurableSet_le measurable_snd measurable_fst)
    · filter_upwards [(Measure.ae_prod_iff_ae_ae (μ := μ) (ν := μ)
        (p := fun z => z.1 ∈ Icc 0 s ∧ z.2 ∈ Icc 0 s)
        (measurableSet_Icc.prod measurableSet_Icc)).mpr (by
          filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
          filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
          exact ⟨hx,hy⟩)] with z hz
      simp only [Function.uncurry, F]
      split
      · rename_i h
        rw [norm_mul, Complex.norm_real]
        exact mul_le_mul_of_nonneg_right (bound n hz.2.1 h (hz.1.2.trans hs.2)) (norm_nonneg _)
      · rw [norm_zero]; positivity
  calc
    _ = ∫ u, ∫ t, F u t ∂μ ∂μ := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro u hu
      change _ = ∫ t in Icc 0 s, (Iic u).indicator (fun t => (K n u t : ℂ) * f t) t
      rw [setIntegral_indicator measurableSet_Iic]
      rw [show Icc 0 s ∩ Iic u = Icc 0 u by
        ext t; simp only [mem_inter_iff, mem_Icc, mem_Iic]; grind]
    _ = ∫ t, ∫ u, F u t ∂μ ∂μ := integral_integral_swap hi
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro t ht
      change (∫ u in Icc 0 s, (Ici t).indicator (fun u => (K n u t : ℂ) * f t) u) = _
      rw [setIntegral_indicator measurableSet_Ici, show Icc 0 s ∩ Ici t = Icc t s by
        ext u; simp only [mem_inter_iff, mem_Icc, mem_Ici]; grind,
        integral_mul_const, integral_complex_ofReal, integrateKernel n s t ht.2]

/-- x.ana.hilbert.volterra.solution, step 2. The shifted factorial bound has vanishing roots. -/
theorem roots :
    Tendsto (fun n : ℕ => (1 / (n.factorial : ℝ)) ^ ((n:ℝ)+1)⁻¹) atTop (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    exact Eventually.of_forall fun n => ha.trans_le (by positivity)
  intro ε he
  filter_upwards [(Real.summable_pow_div_factorial ε⁻¹).tendsto_atTop_zero.eventually
    (gt_mem_nhds he)] with n hn
  rw [Real.rpow_inv_lt_iff_of_pos (by positivity) he.le (by positivity),
    Real.rpow_add he, Real.rpow_natCast, Real.rpow_one]
  rw [inv_pow, inv_eq_one_div, div_div] at hn
  field_simp at hn ⊢
  nlinarith
noncomputable abbrev m := volume.restrict (Icc (0:ℝ) 1)
noncomputable abbrev E := Lp ℂ 2 m

/-- x.ana.hilbert.volterra.solution. The defining integral is understood almost everywhere. -/
theorem singleton (V : E →L[ℂ] E)
    (hv : ∀ f : E, ∀ᵐ s ∂m, V f s = ∫ t in Icc 0 s, f t) :
    spectrum ℂ V = {0} := by
  let _ : IsProbabilityMeasure m := ⟨by simp [m, Real.volume_Icc]⟩
  have int (f : E) : Integrable f m := (Lp.memLp f).integrable (by norm_num)
  have incl {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : Icc 0 s ⊆ Icc (0:ℝ) 1 :=
    Icc_subset_Icc_right hs.2
  have formula (f : E) (n : ℕ) : ∀ᵐ s ∂m,
      (V^(n+1)) f s = ∫ t in Icc 0 s, (K n s t : ℂ) * f t := by
    induction n with
    | zero => simpa [K] using hv f
    | succ n ih =>
      rw [pow_succ' V (n+1)]
      filter_upwards [hv ((V^(n+1)) f), ae_restrict_mem measurableSet_Icc] with s h hs
      rw [← recurrence n hs (f := f) (IntegrableOn.mono_set (int f) (incl hs))]
      exact h.trans (integral_congr_ae (ae_restrict_of_ae_restrict_of_subset (incl hs) ih))
  have op (n : ℕ) : ‖V^(n+1)‖ ≤ 1 / (n.factorial : ℝ) := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro f
    have l1 : (∫ t, ‖f t‖ ∂m) ≤ ‖f‖ := by
      rw [Lp.norm_def, integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable f),
        ← eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable f)]
      exact ENNReal.toReal_mono (Lp.memLp f).eLpNorm_ne_top
        (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num))
    have pt : ∀ᵐ s ∂m, ‖(V^(n+1)) f s‖ ≤ 1 / (n.factorial : ℝ) * ‖f‖ := by
      filter_upwards [formula f n, ae_restrict_mem measurableSet_Icc] with s e hs
      rw [e]
      have fi := IntegrableOn.mono_set (int f) (incl hs)
      apply le_trans (norm_integral_le_of_norm_le
        (fi.norm.const_mul (1 / (n.factorial : ℝ))) ?_)
      · rw [integral_const_mul]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (setIntegral_mono_set (int f).norm (Eventually.of_forall fun _ => norm_nonneg _)
          (Eventually.of_forall fun _ => @incl s hs _)).trans l1
      · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        rw [norm_mul, Complex.norm_real]
        exact mul_le_mul_of_nonneg_right (bound n ht.1 ht.2 hs.2) (norm_nonneg _)
    simpa [measureUnivNNReal] using Lp.norm_le_of_ae_bound (by positivity) pt
  have only (z : ℂ) (hz : z ∈ spectrum ℂ V) : z = 0 := by
    apply norm_le_zero_iff.mp
    apply le_of_tendsto_of_tendsto tendsto_const_nhds roots
    apply Eventually.of_forall
    intro n
    rw [Real.le_rpow_inv_iff_of_pos (norm_nonneg _) (by positivity) (by positivity),
      Real.rpow_add_of_nonneg (norm_nonneg _) (by positivity) (by norm_num),
      Real.rpow_one, Real.rpow_natCast, ← pow_succ, ← norm_pow]
    exact (spectrum.norm_le_norm_of_mem (spectrum.pow_mem_pow V _ hz)).trans (op n)
  have nt : Nontrivial E := by
    let h := memLp_const (μ := m) (p := 2) (1 : ℂ)
    refine ⟨h.toLp _, 0, fun he => ?_⟩
    have e := h.coeFn_toLp
    rw [he] at e
    obtain ⟨x, hx⟩ := (e.and (Lp.coeFn_zero ℂ 2 m)).exists
    exact one_ne_zero (hx.1.symm.trans hx.2)
  obtain ⟨z, hz⟩ := spectrum.nonempty V
  exact Set.Subset.antisymm (fun x hx => only x hx)
    (singleton_subset_iff.mpr (only z hz ▸ hz))
end Arche.Lessons.HilbertSpaces.Volterra
