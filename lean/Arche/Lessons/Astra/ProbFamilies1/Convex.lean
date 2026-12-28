import Arche.Lessons.Astra.ProbFamilies1.Shared

namespace Arche.Lessons.Astra.ProbFamilies1.Convex
open MeasureTheory Real Arche.Lessons.Astra.ProbFamilies1.Shared

variable {X : Type*} [MeasurableSpace X] {d : ℕ} {μ : Measure X} {T : X → Fin d → ℝ}

private lemma wmeas (hT : Measurable T) (η : Fin d → ℝ) :
    Measurable (weight T η) := by
  unfold weight dotProduct
  fun_prop

private lemma total {η : Fin d → ℝ} (h : η ∈ H μ T) :
    (∫⁻ x, ENNReal.ofReal (weight T η x) ∂μ) = ENNReal.ofReal (Z μ T η) :=
  (ofReal_integral_eq_lintegral_ofReal (show Integrable (weight T η) μ from h)
    (.of_forall fun _ => (exp_pos _).le)).symm

/-- Hölder in its weighted form, including zero coefficients. The nonnegative
integral makes finiteness at the interpolated parameter a conclusion. -/
private lemma holder (hμ : 0 < μ Set.univ) (hT : Measurable T)
    {η ξ : Fin d → ℝ} (he : η ∈ H μ T) (hx : ξ ∈ H μ T)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a • η + b • ξ ∈ H μ T ∧
    Z μ T (a • η + b • ξ) ≤ Z μ T η ^ a * Z μ T ξ ^ b := by
  have pos := Z_pos hμ he
  have pos' := Z_pos hμ hx
  have split (x : X) :
      ENNReal.ofReal (weight T (a • η + b • ξ) x) =
        ENNReal.ofReal (weight T η x) ^ a * ENNReal.ofReal (weight T ξ x) ^ b := by
    rw [weight, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul,
      exp_add, ENNReal.ofReal_mul (exp_pos _).le, weight, weight,
      ENNReal.ofReal_rpow_of_pos (exp_pos _), ENNReal.ofReal_rpow_of_pos (exp_pos _),
      ← Real.exp_mul, ← Real.exp_mul, mul_comm a, mul_comm b]
  have bound := ENNReal.lintegral_mul_norm_pow_le (μ := μ)
    (wmeas hT η).ennreal_ofReal.aemeasurable (wmeas hT ξ).ennreal_ofReal.aemeasurable ha hb hab
  simp_rw [← split] at bound
  rw [total he, total hx, ENNReal.ofReal_rpow_of_pos pos, ENNReal.ofReal_rpow_of_pos pos',
    ← ENNReal.ofReal_mul (rpow_pos_of_pos pos a).le] at bound
  have mem : a • η + b • ξ ∈ H μ T := by
    refine ⟨(wmeas hT _).aestronglyMeasurable, ?_⟩
    exact (hasFiniteIntegral_iff_ofReal (.of_forall fun _ => (exp_pos _).le)).mpr
      (bound.trans_lt ENNReal.ofReal_lt_top)
  rw [total mem] at bound
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top bound
  rw [ENNReal.toReal_ofReal (Z_pos hμ mem).le,
    ENNReal.toReal_ofReal (mul_nonneg (rpow_pos_of_pos pos a).le (rpow_pos_of_pos pos' b).le)] at h
  exact ⟨mem, h⟩

/-- Part (a). Taking logarithms of Hölder's inequality gives convexity of A on H. -/
theorem convexity [SigmaFinite μ] (hμ : 0 < μ Set.univ) (hT : Measurable T) :
    Convex ℝ (H μ T) ∧ ConvexOn ℝ (H μ T) (A μ T) := by
  have domain : Convex ℝ (H μ T) := by
    intro η he ξ hx a b ha hb hab
    exact (holder hμ hT he hx ha hb hab).1
  refine ⟨domain, domain, ?_⟩
  intro η he ξ hx a b ha hb hab
  obtain ⟨mem, bound⟩ := holder hμ hT he hx ha hb hab
  have h := log_le_log (Z_pos hμ mem) bound
  rw [log_mul (rpow_pos_of_pos (Z_pos hμ he) a).ne' (rpow_pos_of_pos (Z_pos hμ hx) b).ne',
    log_rpow (Z_pos hμ he), log_rpow (Z_pos hμ hx)] at h
  exact h

end Arche.Lessons.Astra.ProbFamilies1.Convex
