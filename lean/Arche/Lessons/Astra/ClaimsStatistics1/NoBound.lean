import Mathlib

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsStatistics1.NoBound

noncomputable section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

abbrev sample (n : ℕ) (μ : Measure ℝ≥0) : Measure (Fin n → ℝ≥0) :=
  Measure.pi (fun _ : Fin n => μ)

private theorem domination (n : ℕ) (μ ν : Measure ℝ≥0) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ s, ENNReal.ofReal c * μ s ≤ ν s)
    (E : Set (Fin n → ℝ≥0)) (hE : MeasurableSet E) :
    c ^ n * (sample n μ).real E ≤ (sample n ν).real E := by
  let ρ := ENNReal.ofReal c ^ n • sample n μ
  have H : ρ.toOuterMeasure ≤ OuterMeasure.pi
      (fun _ : Fin n => ν.toOuterMeasure) := by
    apply OuterMeasure.le_pi.mpr
    intro s _
    rw [Measure.toOuterMeasure_apply, smul_apply, smul_eq_mul,
      sample, Measure.pi_pi]
    simpa only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Measure.toOuterMeasure_apply] using
      Finset.prod_le_prod (s := Finset.univ) (fun i _ => h (s i))
  have hs : ρ E ≤ sample n ν E := by
    rw [sample, Measure.pi, toMeasure_apply _ _ hE]
    exact H E
  have hreal := ENNReal.toReal_mono (measure_ne_top (sample n ν) E) hs
  simpa only [ρ, smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hc, Measure.real_def] using hreal

private theorem perturb (μ : Measure ℝ≥0) [IsProbabilityMeasure μ]
    (hμ : Integrable (fun x : ℝ≥0 => (x : ℝ)) μ) (B η : ℝ) (hη : 0 < η) (h1 : η < 1) :
    ∃ ν : Measure ℝ≥0, IsProbabilityMeasure ν ∧
      Integrable (fun x : ℝ≥0 => (x : ℝ)) ν ∧ B ≤ (∫ x, (x : ℝ) ∂ν) ∧
      ∀ s, ENNReal.ofReal (1 - η) * μ s ≤ ν s := by
  let z := Real.toNNReal (B / η)
  let ν := ENNReal.ofReal (1 - η) • μ + ENNReal.ofReal η • Measure.dirac z
  have h0 := sub_nonneg.mpr h1.le
  have ha := hμ.smul_measure (ENNReal.ofReal_ne_top (r := 1 - η))
  have hd : Integrable (fun x : ℝ≥0 => (x : ℝ)) (Measure.dirac z) :=
    integrable_dirac (by finiteness)
  have hb := hd.smul_measure (ENNReal.ofReal_ne_top (r := η))
  refine ⟨ν, ⟨?_⟩, ha.add_measure hb, ?_, ?_⟩
  · simp [ν, ← ENNReal.ofReal_add h0 hη.le]
  · rw [integral_add_measure ha hb, integral_smul_measure,
      integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal h0, ENNReal.toReal_ofReal hη.le,
      smul_eq_mul, smul_eq_mul]
    have hn : 0 ≤ ∫ x, (x : ℝ) ∂μ := integral_nonneg fun x => x.coe_nonneg
    exact le_add_of_nonneg_of_le (mul_nonneg h0 hn) (by
      rw [mul_comm η]
      exact (div_le_iff₀ hη).mp (Real.le_coe_toNNReal _))
  · intro s
    simp only [ν, add_apply, smul_apply, smul_eq_mul]
    exact le_add_right le_rfl

/-- The common law is arbitrary. Its finite product is the joint law of the independent draws. -/
theorem noBoundForTheMean (n : ℕ) (_hn : 1 ≤ n)
    (U : (Fin n → ℝ≥0) → EReal) (hU : Measurable U)
    (coverage : ∀ μ : Measure ℝ≥0, IsProbabilityMeasure μ →
      Integrable (fun x : ℝ≥0 => (x : ℝ)) μ →
      0.95 ≤ (sample n μ).real {v | ↑(∫ x, (x : ℝ) ∂μ) ≤ U v})
    (μ : Measure ℝ≥0) [IsProbabilityMeasure μ]
    (hμ : Integrable (fun x : ℝ≥0 => (x : ℝ)) μ) (B : ℝ) :
    0.95 ≤ (sample n μ).real {v | (B : EReal) ≤ U v} := by
  let E := {v | (B : EReal) ≤ U v}
  have hE : MeasurableSet E := measurableSet_le measurable_const hU
  have lim : Tendsto (fun η : ℝ => (1 - η) ^ n * (sample n μ).real Eᶜ)
      (𝓝[>] 0) (𝓝 ((sample n μ).real Eᶜ)) := by
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub
      (show Tendsto (fun η : ℝ => η) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds)).pow n).mul_const ((sample n μ).real Eᶜ)
  have bound : (sample n μ).real Eᶜ ≤ 1 - 0.95 := by
    apply le_of_tendsto lim
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with η hη
    obtain ⟨ν, hν, hi, hB, h⟩ := perturb μ hμ B η hη.1 hη.2
    apply (domination n μ ν (1 - η) (sub_nonneg.mpr hη.2.le) h Eᶜ hE.compl).trans
    rw [measureReal_compl hE, probReal_univ]
    exact sub_le_sub_left ((coverage ν hν hi).trans (measureReal_mono
      fun _ hv => (EReal.coe_le_coe_iff.mpr hB).trans hv)) _
  rw [measureReal_compl hE, probReal_univ] at bound
  exact (sub_le_sub_iff_left 1).mp bound

end
end Arche.Lessons.Astra.ClaimsStatistics1.NoBound

