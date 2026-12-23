import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Topology
noncomputable section
namespace Arche.Lessons.LimitTheorems.FalseLevy

def law (n : ℕ) : Measure ℝ :=
  if n = 0 then Measure.dirac 0 else
    ENNReal.ofReal (2 * n : ℝ)⁻¹ • volume.restrict (Ioc (-(n : ℝ)) n)

instance (n : ℕ) : IsProbabilityMeasure (law n) where
  measure_univ := by
    unfold law
    split
    · simp
    next hn =>
      have h : 0 < (n : ℝ) := by positivity
      rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Ioc,
        show (n : ℝ) - -n = 2*n by ring, ← ENNReal.ofReal_mul (by positivity),
        inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one]

lemma transform (n : ℕ) (t : ℝ) :
    charFun (law n) t = (Real.sinc (t*n) : ℂ) := by
  by_cases hn : n = 0
  · simp [hn, law]
  by_cases ht : t = 0
  · simp [ht]
  have h : 0 < (n : ℝ) := by positivity
  rw [charFun_apply_real, law, ite_eq_right hn, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity), ← intervalIntegral.integral_of_le (by linarith)]
  simp_rw [← Complex.ofReal_mul]
  rw [intervalIntegral.integral_comp_mul_left (fun x : ℝ => Complex.exp (x * Complex.I)) ht,
    mul_neg, integral_exp_mul_I_eq_sinc]
  simp only [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_natCast]
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht
  field_simp

def spike (t : ℝ) : ℂ := if t = 0 then 1 else 0

lemma pointwise (t : ℝ) : Tendsto (fun n => charFun (law n) t) atTop (𝓝 (spike t)) := by
  by_cases ht : t = 0
  · simp [ht, spike]
  simp only [transform, spike, ite_eq_right ht]
  apply squeeze_zero_norm' (a := fun n : ℕ => 1 / (|t| * n))
  · filter_upwards [eventually_gt_atTop 0] with n hn
    rw [Complex.norm_real, Real.norm_eq_abs, Real.sinc_of_ne_zero (by positivity),
      abs_div, abs_mul, Nat.abs_cast]
    exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)
  exact tendsto_const_nhds.div_atTop
    (tendsto_natCast_atTop_atTop.const_mul_atTop (abs_pos.mpr ht))

lemma middle (t : ℝ) : Tendsto (fun n => cdf (law n) t) atTop (𝓝 (1/2)) := by
  have h : Tendsto (fun n : ℕ => t / (2 * n : ℝ) + 1/2) atTop (𝓝 (0 + 1/2)) :=
    (tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ) < 2))).add_const _
  rw [zero_add] at h
  apply h.congr'
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop |t|)]
    with n hn
  change |t| < (n : ℝ) at hn
  have hp : 0 < (n : ℝ) := lt_of_le_of_lt (abs_nonneg _) hn
  have hi : Iic t ∩ Ioc (-(n : ℝ)) n = Ioc (-(n : ℝ)) t := by
    ext x
    simp only [mem_inter_iff, mem_Iic, mem_Ioc]
    exact ⟨fun a => ⟨a.2.1,a.1⟩, fun a => ⟨a.2,a.1,a.2.trans (abs_lt.mp hn).2.le⟩⟩
  rw [cdf_eq_real, law, ite_eq_right (by exact_mod_cast hp.ne'), Measure.real,
    smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    Measure.restrict_apply measurableSet_Iic, hi, Real.volume_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (abs_lt.mp hn).1.le)]
  field_simp
  ring

/-- prob.limits.false-levy.witness — pointwise convergence without a limiting law. -/
theorem witness :
    (∀ t, Tendsto (fun n => charFun (law n) t) atTop (𝓝 (spike t))) ∧
    ¬ ContinuousAt spike 0 ∧
    ¬ ∃ μ : ProbabilityMeasure ℝ, ∀ t, ContinuousAt (cdf (μ : Measure ℝ)) t →
      Tendsto (fun n => cdf (law n) t) atTop (𝓝 (cdf (μ : Measure ℝ) t)) := by
  refine ⟨pointwise, ?_, ?_⟩
  · intro hc
    have hz : Tendsto spike (𝓝[>] 0) (𝓝 0) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with x hx
      simp [spike, (show 0 < x from hx).ne']
    simpa [spike] using tendsto_nhds_unique (hc.tendsto.mono_left nhdsWithin_le_nhds) hz
  rintro ⟨μ,hμ⟩
  obtain ⟨b,hb⟩ := eventually_atBot.1 ((tendsto_cdf_atBot (μ : Measure ℝ)).eventually
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)))
  obtain ⟨t,ht,ht'⟩ := ((monotone_cdf (μ : Measure ℝ)).countable_not_continuousAt.dense_compl ℝ
    ).exists_between (show b-1 < b by linarith)
  exact (hb t ht'.2.le).ne (tendsto_nhds_unique (hμ t (not_not.mp ht)) (middle t))

end Arche.Lessons.LimitTheorems.FalseLevy
