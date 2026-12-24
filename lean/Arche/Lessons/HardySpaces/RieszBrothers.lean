import Arche.Lessons.HardySpaces.Boundary
import Mathlib.MeasureTheory.VectorMeasure.WithDensity

/-! # The theorem of F. and M. Riesz on analytic measures -/

open MeasureTheory Filter Topology Set Metric Complex ComplexConjugate
open scoped ENNReal NNReal Real

namespace Arche.Lessons.HardySpaces.RieszBrothers
noncomputable section
open Series Kernel Approach Blaschke Boundary

variable {μ : ComplexMeasure Circle}

lemma cint_mon (n : ℤ) : cint μ (mon n) = cint μ fun ζ => (ζ : ℂ) ^ n := rfl

lemma dom {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    ∫ ζ, ∫ ξ, P (r * ζ) ξ ∂μ.variation ∂m = μ.variation.real univ := by
  have i : Integrable (Function.uncurry fun ζ ξ : Circle => P (r * ζ) ξ) (m.prod μ.variation) :=
    (joint hr).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_integral_swap i]
  have : ∀ ξ : Circle, ∫ ζ, P (r * ζ) ξ ∂m = 1 := fun ξ => by
    simp_rw [P_symm r _ ξ]; exact total (rcirc hr ξ)
  simp [this]

/-- Step 1. `P[μ] ∈ H^1`. -/
lemma mem (h : ∀ n : ℕ, 1 ≤ n → cint μ (fun ζ => (ζ : ℂ) ^ n) = 0) : MemH 1 (PM μ) := by
  have neg : ∀ n : ℤ, n < 0 → cint μ (mon (-n)) = 0 := fun n hn => by
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -n by omega)
    rw [cint_mon, hk]
    simpa using h k (by omega)
  have S : ∀ z ∈ D, HasSum (fun n : ℕ => cint μ (mon (-n)) * z ^ n) (PM μ z) := fun z hz => by
    have := (up_sum fun n hn => by rw [neg n hn, mul_zero]).mpr (series_meas μ hz)
    simpa [kn_nat, mul_comm] using this
  have d := ps_diff S
  refine ⟨d, lt_of_le_of_lt (b := ENNReal.ofReal (μ.variation.real univ))
    (iSup₂_le fun r hr => ?_) ENNReal.ofReal_lt_top⟩
  have c := cont_dil d.continuousOn hr
  rw [eLpNorm_one_eq_lintegral_eNorm c.aestronglyMeasurable, ← dom (μ := μ) hr,
    ← ofReal_integral_norm_eq_lintegral_eNorm (cont_int c)]
  refine ENNReal.ofReal_le_ofReal ?_
  have i : Integrable (Function.uncurry fun ζ ξ : Circle => P (r * ζ) ξ) (m.prod μ.variation) :=
    (joint hr).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine integral_mono (cont_int c).norm i.integral_prod_left fun ζ => ?_
  refine (cint_le μ _).trans (le_of_eq (integral_congr_ae (ae_of_all _ fun ξ => ?_)))
  simp only [norm_real]
  exact Real.norm_of_nonneg (P_pos (rcirc hr ζ) ξ).le

/-- Step 2. `∫ h dμ = ∫ h f^* dm` for continuous `h`. -/
lemma same {fs : Circle → ℂ} (hf : MemH 1 (PM μ)) (bf : IsBdry (PM μ) fs) (h : C) :
    cint μ h = ∫ ζ, h ζ * fs ζ ∂m := by
  obtain ⟨ifs, lim⟩ := L1_lim hf bf
  have cf := hf.1.continuousOn
  have im : ∀ {u : Circle → ℂ}, Integrable u m → Integrable (fun ζ => h ζ * u ζ) m := fun hu =>
    hu.bdd_mul (c := ‖h‖) h.continuous.aestronglyMeasurable (ae_of_all _ h.norm_coe_le_norm)
  refine tendsto_nhds_unique (Poisson.weak μ h) ?_
  have t := ENNReal.Tendsto.const_mul (a := ‖h‖ₑ) lim (Or.inr eNorm_ne_top)
  rw [mul_zero] at t
  refine tendsto_integral_of_L1 _ (im ifs).aestronglyMeasurable
    (near.mono fun r hr => im (cont_int (cont_dil cf hr))) ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t (fun _ => zero_le) fun r => ?_
  rw [← lintegral_const_mul' _ _ eNorm_ne_top]
  refine lintegral_mono fun ζ => ?_
  rw [← mul_sub, eNorm_mul]
  gcongr
  rw [← ofReal_norm, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (h.norm_coe_le_norm ζ)

/-- A complex measure with the same integrals of continuous functions as `g dm` is `g dm`. -/
lemma density {g : Circle → ℂ} (hg : Integrable g m)
    (h : ∀ h : C, cint μ h = ∫ ζ, h ζ * g ζ ∂m) : μ = m.withDensityᵥ g := by
  suffices closed : ∀ F : Set Circle, IsClosed F → μ F = m.withDensityᵥ g F from
    VectorMeasure.ext_of_generateFrom {F | IsClosed F} closed
      (by rw [BorelSpace.measurable_eq (α := Circle), borel_eq_generateFrom_isClosed])
      isPiSystem_isClosed (closed _ isClosed_univ)
  intro F hF
  rw [withDensityᵥ_apply hg (IsClosed.measurableSet hF)]
  refine tendsto_nhds_unique (Poisson.of_closed μ hF) ?_
  refine Tendsto.congr (fun n => (h ⟨fun ζ => ((IsClosed.apprSeq hF n ζ : ℝ) : ℂ), by fun_prop⟩).symm) ?_
  rw [← integral_indicator (IsClosed.measurableSet hF)]
  refine tendsto_integral_of_dominated_convergence (fun ζ => ‖g ζ‖) (fun n => ?_) hg.norm
    (fun n => ae_of_all _ fun ζ => ?_) (ae_of_all _ fun ζ => ?_)
  · have : Continuous fun ζ => ((IsClosed.apprSeq hF n ζ : ℝ) : ℂ) := by fun_prop
    exact this.aestronglyMeasurable.mul hg.aestronglyMeasurable
  · rw [norm_mul]
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    simp only [ContinuousMap.coe_mk, norm_real, NNReal.norm_eq]
    exact_mod_cast HasOuterApproxClosed.apprSeq_apply_le_one hF n ζ
  · have h1 := (tendsto_pi_nhds.mp (HasOuterApproxClosed.tendsto_apprSeq hF)) ζ
    have c : Continuous fun x : ℝ≥0 => ((x : ℝ) : ℂ) * g ζ := by fun_prop
    have h2 := (c.tendsto _).comp h1
    have e : (((F.indicator (fun _ => (1 : ℝ≥0)) ζ : ℝ≥0) : ℝ) : ℂ) * g ζ = F.indicator g ζ := by
      by_cases k : ζ ∈ F <;> simp [k]
    rw [← e]; exact h2

/-- `ana.hardy.riesz.proof`. A complex measure on the circle with `∫ ζ^n dμ = 0` for all `n ≥ 1`
is `f^* dm` with `f ∈ H^1`; in particular it vanishes on the null sets. If also `μ(𝕋) = 0`, then
`f(0) = 0`. -/
theorem riesz (μ : ComplexMeasure Circle)
    (h : ∀ n : ℕ, 1 ≤ n → cint μ (fun ζ => (ζ : ℂ) ^ n) = 0) :
    (∃ f fs, MemH 1 f ∧ IsBdry f fs ∧ Integrable fs m ∧
      (∀ E, MeasurableSet E → μ E = ∫ ζ in E, fs ζ ∂m) ∧
      ((∀ n : ℕ, cint μ (fun ζ => (ζ : ℂ) ^ n) = 0) → f 0 = 0)) ∧
    ∀ E, MeasurableSet E → m E = 0 → μ E = 0 := by
  have H := mem h
  obtain ⟨fs, bf⟩ := exists_bdry one_ne_zero H
  have ifs := (L1_lim H bf).1
  have e : ∀ E, MeasurableSet E → μ E = ∫ ζ in E, fs ζ ∂m := fun E hE => by
    conv_lhs => rw [density ifs (same H bf)]
    exact withDensityᵥ_apply ifs hE
  refine ⟨⟨PM μ, fs, H, bf, ifs, e, fun h0 => ?_⟩, fun E hE h0 => ?_⟩
  · have := h0 0
    simpa [PM, P] using this
  · rw [e E hE, Measure.restrict_eq_zero.mpr h0, integral_zero_measure]

end
end Arche.Lessons.HardySpaces.RieszBrothers
