import Mathlib

open MeasureTheory MeasureTheory.SimpleFunc ENNReal
open scoped ENNReal ComplexConjugate
namespace Arche.Lessons.Astra.AnaIntegrateAnalysis1.Linear

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

-- Monotone step approximations, following Mathlib's Lebesgue/Add.
-- SimpleFunc.add_lintegral computes the sum on the fibers of the pair.
private theorem stepsAdd {f g : α → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    ∫⁻ a, f a + g a ∂μ = ∫⁻ a, f a ∂μ + ∫⁻ a, g a ∂μ :=
  calc
    ∫⁻ a, f a + g a ∂μ =
        ∫⁻ a, (⨆ n, (eapprox f n : α → ℝ≥0∞) a) + ⨆ n, (eapprox g n : α → ℝ≥0∞) a ∂μ := by
      simp only [iSup_eapprox_apply, hf, hg]
    _ = ∫⁻ a, ⨆ n, (eapprox f n + eapprox g n : α → ℝ≥0∞) a ∂μ := by
      congr; funext a
      rw [ENNReal.iSup_add_iSup_of_monotone]
      · simp only [Pi.add_apply]
      · intro i j h
        exact monotone_eapprox _ h a
      · intro i j h
        exact monotone_eapprox _ h a
    _ = ⨆ n, (eapprox f n).lintegral μ + (eapprox g n).lintegral μ := by
      rw [lintegral_iSup]
      · congr
        funext n
        rw [← SimpleFunc.add_lintegral, ← SimpleFunc.lintegral_eq_lintegral]
        simp only [Pi.add_apply, FunLike.coe_add]
      · fun_prop
      · intro i j h a
        dsimp
        gcongr <;> exact monotone_eapprox _ h _
    _ = (⨆ n, (eapprox f n).lintegral μ) + ⨆ n, (eapprox g n).lintegral μ := by
      refine (ENNReal.iSup_add_iSup_of_monotone ?_ ?_).symm
      all_goals
        intro i j h
        exact SimpleFunc.lintegral_mono (monotone_eapprox _ h) le_rfl
    _ = ∫⁻ a, f a ∂μ + ∫⁻ a, g a ∂μ := by
      rw [lintegral_eq_iSup_eapprox_lintegral hf, lintegral_eq_iSup_eapprox_lintegral hg]
private theorem stepsMul (r : ℝ≥0∞) {f : α → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ a, r * f a ∂μ = r * ∫⁻ a, f a ∂μ :=
  calc
    ∫⁻ a, r * f a ∂μ = ∫⁻ a, ⨆ n, (const α r * eapprox f n) a ∂μ := by
      congr
      funext a
      rw [← iSup_eapprox_apply hf, ENNReal.mul_iSup]
      simp
    _ = ⨆ n, r * (eapprox f n).lintegral μ := by
      rw [lintegral_iSup]
      · congr
        funext n
        rw [← SimpleFunc.const_mul_lintegral, ← SimpleFunc.lintegral_eq_lintegral]
      · intro n
        exact SimpleFunc.measurable _
      · intro i j h a
        simp only [mul_apply, coe_const, Function.const_apply]
        gcongr
        exact monotone_eapprox _ h _
    _ = r * ∫⁻ a, f a ∂μ := by rw [← ENNReal.mul_iSup, lintegral_eq_iSup_eapprox_lintegral hf]

private noncomputable def P (μ : Measure α) (f : α → ℝ) :=
  (∫⁻ x, ENNReal.ofReal (f x) ∂μ).toReal

private lemma finiteP {f : α → ℝ} (hf : Integrable f μ) :
    (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≠ ∞ :=
  (lt_of_le_of_lt (lintegral_ofReal_le_lintegral_eNorm f) hf.hasFiniteIntegral).ne

private lemma triple {f g h : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hh : Integrable h μ) :
    (∫⁻ x, ENNReal.ofReal (f x) + ENNReal.ofReal (g x) + ENNReal.ofReal (h x) ∂μ).toReal =
      P μ f + P μ g + P μ h := by
  have a := hf.aemeasurable.ennreal_ofReal
  have b := hg.aemeasurable.ennreal_ofReal
  erw [lintegral_add_left' (a.add b), lintegral_add_left' a,
    ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨finiteP hf, finiteP hg⟩) (finiteP hh),
    ENNReal.toReal_add (finiteP hf) (finiteP hg)]
  rfl

private lemma signed {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    (∫ x, f x + g x ∂μ) = (∫ x, f x ∂μ) + ∫ x, g x ∂μ := by
  have e : P μ (f+g) + P μ (-f) + P μ (-g) = P μ (-(f+g)) + P μ f + P μ g := by
    rw [← triple (hf.add hg) hf.neg hg.neg, ← triple (hf.add hg).neg hf hg]
    congr 1
    apply MeasureTheory.lintegral_congr
    intro x
    simp only [Pi.add_apply, Pi.neg_apply]
    apply ENNReal.toReal_eq_toReal_iff' (by simp) (by simp) |>.mp
    simp [ENNReal.toReal_add, ENNReal.toReal_ofReal']
    grind
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part (hf.add hg),
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hg]
  change P μ (f+g) - P μ (-(f+g)) = P μ f - P μ (-f) + (P μ g - P μ (-g))
  linarith

private lemma scaled {f : α → ℝ} (hf : Integrable f μ) (c : ℝ) :
    (∫ x, c * f x ∂μ) = c * ∫ x, f x ∂μ := by
  have pos : ∀ a : ℝ, 0 ≤ a → (∫ x, a * f x ∂μ) = a * ∫ x, f x ∂μ := by
    intro a ha
    rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part (hf.const_mul a),
      integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf]
    simp_rw [← mul_neg, ENNReal.ofReal_mul ha, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal ha, mul_sub]
  rcases le_total 0 c with h|h
  · exact pos c h
  · simpa [MeasureTheory.integral_neg] using pos (-c) (neg_nonneg.mpr h)

