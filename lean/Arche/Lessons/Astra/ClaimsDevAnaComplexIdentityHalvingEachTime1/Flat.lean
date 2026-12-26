import Mathlib

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaComplexIdentityHalvingEachTime1.Flat
open Set Filter
open scoped ContDiff Topology

def wave (x : ℝ) : ℝ := if 0 < x then (2 : ℝ) ^ (-1 / x) else 0

theorem smooth : ContDiff ℝ ∞ wave := by
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have he : wave = expNegInvGlue ∘ (fun x => x / Real.log 2) := by
    funext x
    by_cases h : 0 < x
    · simp only [wave, h, ite_true, Function.comp_apply, expNegInvGlue,
        ite_eq_right (not_le.mpr (div_pos h hp)), Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
      congr 1
      field_simp
    · rw [wave, ite_eq_right h, Function.comp_apply, expNegInvGlue.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (not_lt.mp h) hp.le)]
  rw [he]
  exact expNegInvGlue.contDiff.comp (by fun_prop)

lemma flat (k : ℕ) : iteratedDeriv k wave 0 = 0 := by
  have e : EqOn (iteratedDeriv k wave) 0 (Iio (0:ℝ)) := by
    intro x hx
    have eq : wave =ᶠ[𝓝 x] 0 := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      exact ite_eq_right (not_lt.mpr (le_of_lt (mem_Iio.mp hy)))
    rw [eq.iteratedDeriv_eq k, iteratedDeriv_const_zero]
    rfl
  have c := e.closure (smooth.continuous_iteratedDeriv k (by simp)) continuous_const
  exact c (by simp : (0:ℝ) ∈ closure (Iio 0))

lemma values (n : ℕ) (hn : 1 ≤ n) : wave (1/n) = ((2:ℝ)⁻¹)^n := by
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [wave, ite_eq_left (by positivity), neg_div, one_div, one_div, inv_inv,
    Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), Real.rpow_natCast, inv_pow]

lemma impossible {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (h : ∀ᶠ n : ℕ in atTop, f (1/n) = ((2:ℂ)⁻¹)^n) : False := by
  have seq : Tendsto (fun n : ℕ => 1 / (n:ℂ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hn : ¬ ∀ᶠ z in 𝓝 (0:ℂ), f z = 0 := by
    intro hz
    obtain ⟨n, he, h0⟩ := (h.and (seq.eventually hz)).exists
    exact (by norm_num : ((2:ℂ)⁻¹)^n ≠ 0) (he.symm.trans h0)
  obtain ⟨k,g,hg,hg0,he⟩ := hf.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hn
  have lim : Tendsto (fun n : ℕ => (n:ℂ)^k * ((2:ℂ)⁻¹)^n) atTop (𝓝 0) := by
    simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_pow_const_mul_const_pow_of_lt_one k (by norm_num : 0 ≤ (2:ℝ)⁻¹) (by norm_num))
  have eq : (fun n : ℕ => (n:ℂ)^k * ((2:ℂ)⁻¹)^n) =ᶠ[atTop] fun n => g (1/n) := by
    filter_upwards [h,seq.eventually he,eventually_gt_atTop 0] with n hv hu hp
    change f (1/n) = _ at hu
    rw [← hv, hu, sub_zero, smul_eq_mul,one_div, inv_pow, ← mul_assoc, mul_inv_cancel₀
      (pow_ne_zero _ (by exact_mod_cast hp.ne')), one_mul]
  exact hg0 (tendsto_nhds_unique (hg.continuousAt.tendsto.comp seq) (lim.congr' eq))

theorem certificate :
    ContDiff ℝ ∞ wave ∧
    (∀ k : ℕ, iteratedDeriv k wave 0 = 0) ∧
    (∀ n : ℕ, 1 ≤ n → wave (1/n) = ((2:ℝ)⁻¹)^n) ∧
    ¬ ∃ (r : ℝ) (f : ℂ → ℂ), 0 < r ∧ DifferentiableOn ℂ f (Metric.ball 0 r) ∧
      ∀ᶠ n : ℕ in atTop, f (1/n) = ((2:ℂ)⁻¹)^n := by
  refine ⟨smooth,flat,values,?_⟩
  rintro ⟨r,f,hr,hf,h⟩
  exact impossible (hf.analyticOnNhd Metric.isOpen_ball 0 (Metric.mem_ball_self hr)) h

end Arche.Lessons.Astra.ClaimsDevAnaComplexIdentityHalvingEachTime1.Flat

