import Arche.Lessons.SobolevSpaces.HilbertTransformDef
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Real ContDiff
noncomputable section
namespace Arche.Lessons.SobolevSpaces.FalseL1
open HilbertTransformDef

/-- A bump: smooth, nonnegative, zero for `|y| ≥ 1`, with the integral one. -/
structure IsBump (φ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ φ
  nonneg : ∀ y, 0 ≤ φ y
  zero : ∀ y, 1 ≤ |y| → φ y = 0
  integral : ∫ y, φ y = 1

lemma IsBump.compact {φ : ℝ → ℝ} (h : IsBump φ) : HasCompactSupport φ :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) fun y hy =>
    abs_le.mp (not_lt.mp fun k => hy (h.zero y k.le))

/-- Such a bump exists. -/
lemma exists_bump : ∃ φ, IsBump φ := by
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  refine ⟨b.normed volume, b.contDiff_normed, b.nonneg_normed, fun y hy => ?_, b.integral_normed⟩
  have : y ∉ Function.support (b.normed volume) := by
    rw [b.support_normed_eq]; simpa [b] using hy
  exact Function.notMem_support.mp this

/-- ana.sobolev.false-l1.witness. For `x > 1` the transform is at least `1/(π(x+1))`, so it is
not integrable. -/
theorem witness {φ : ℝ → ℝ} (h : IsBump φ) :
    (∀ x : ℝ, 1 < x → hilbert (fun y => (φ y : ℂ)) x = ((1 / π * ∫ y, φ y / (x - y) : ℝ) : ℂ) ∧
      1 / (π * (x + 1)) ≤ 1 / π * ∫ y, φ y / (x - y)) ∧
    ∫⁻ x in Ioi (1 : ℝ), ‖hilbert (fun y => (φ y : ℂ)) x‖ₑ = ⊤ := by
  have first (x : ℝ) (hx : 1 < x) :
      hilbert (fun y => (φ y : ℂ)) x = ((1 / π * ∫ y, φ y / (x - y) : ℝ) : ℂ) ∧
      1 / (π * (x + 1)) ≤ 1 / π * ∫ y, φ y / (x - y) := by
    constructor
    · rw [(far (δ := x - 1) (by linarith) fun y hy => ?_).2]
      · push_cast
        rw [← integral_complex_ofReal]
        simp only [Complex.ofReal_div, Complex.ofReal_sub]
      · rw [h.zero y, Complex.ofReal_zero]
        have := abs_lt.mp hy
        exact (by linarith : 1 ≤ y).trans (le_abs_self y)
    · -- `0 < x - y ≤ x + 1` where the bump is not zero
      have ip : Integrable φ := h.smooth.continuous.integrable_of_hasCompactSupport h.compact
      have pt (y : ℝ) (hy : |y| < 1) : φ y * (x + 1)⁻¹ ≤ φ y / (x - y) ∧ 0 < x - y ∧ x - 1 ≤ x - y := by
        have hy := abs_lt.mp hy
        have p : 0 < x - y := by linarith
        exact ⟨by rw [div_eq_mul_inv]
                  exact mul_le_mul_of_nonneg_left (inv_anti₀ p (by linarith)) (h.nonneg y), p, by linarith⟩
      have ii : Integrable fun y => φ y / (x - y) := by
        refine (ip.mul_const (x - 1)⁻¹).mono' (h.smooth.continuous.measurable.div
          (measurable_const.sub measurable_id)).aestronglyMeasurable (.of_forall fun y => ?_)
        rcases lt_or_ge |y| 1 with hy | hy
        · rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (h.nonneg y) (pt y hy).2.1.le), div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left (inv_anti₀ (by linarith) (pt y hy).2.2) (h.nonneg y)
        · simp [h.zero y hy]
      have low : (x + 1)⁻¹ ≤ ∫ y, φ y / (x - y) := by
        calc (x + 1)⁻¹ = ∫ y, φ y * (x + 1)⁻¹ := by rw [integral_mul_const, h.integral, one_mul]
          _ ≤ _ := integral_mono (ip.mul_const _) ii fun y => by
            rcases lt_or_ge |y| 1 with hy | hy
            · exact (pt y hy).1
            · simp [h.zero y hy]
      rw [show 1 / (π * (x + 1)) = 1 / π * (x + 1)⁻¹ by rw [one_div, one_div, mul_inv]]
      exact mul_le_mul_of_nonneg_left low (by positivity)
  refine ⟨first, ?_⟩
  by_contra hfin
  -- otherwise `1/(x+1)` would be integrable
  have : ∫⁻ x in Ioi (1 : ℝ), ENNReal.ofReal (1 / (π * (x + 1))) < ⊤ := by
    refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioi fun x hx => ?_) (lt_top_iff_ne_top.mpr hfin)
    rw [(first x hx).1, ← ofReal_norm, Complex.norm_real]
    exact ENNReal.ofReal_le_ofReal ((first x hx).2.trans (le_abs_self _))
  have i : IntegrableOn (fun x : ℝ => 1 / (π * (x + 1))) (Ioi 1) := by
    refine ⟨Measurable.aestronglyMeasurable (by fun_prop), ?_⟩
    rw [hasFiniteIntegral_iff_ofReal]
    · exact this
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have : (1:ℝ) < x := hx
      positivity
  have j : IntegrableOn (fun x : ℝ => (x + 1)⁻¹) (Ioi 1) := by
    refine (i.const_mul π).congr (.of_forall fun x => ?_)
    simp only [one_div, mul_inv]
    rw [← mul_assoc, mul_inv_cancel₀ Real.pi_ne_zero, one_mul]
  have k : IntegrableOn (fun x : ℝ => x⁻¹) (Ioi 1) := by
    refine (j.const_mul 2).mono' measurable_inv.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have : (1:ℝ) < x := hx
    rw [Real.norm_eq_abs, abs_of_pos (by positivity), ← div_eq_mul_inv, le_div_iff₀ (by positivity),
      inv_mul_le_iff₀ (by positivity)]
    linarith
  exact not_integrableOn_Ioi_inv k

/-- The refuted claim: there is no constant for the exponent one. -/
theorem refuted : ¬ ∃ C : ℝ≥0, ∀ f, IsTest f → ∫⁻ x, ‖hilbert f x‖ₑ ≤ C * ∫⁻ x, ‖f x‖ₑ := by
  rintro ⟨C, hC⟩
  obtain ⟨φ, h⟩ := exists_bump
  have t : IsTest fun y => (φ y : ℂ) :=
    ⟨Complex.ofRealCLM.contDiff.comp h.smooth, h.compact.comp_left Complex.ofReal_zero⟩
  have fin : ∫⁻ x, ‖(φ x : ℂ)‖ₑ < ⊤ :=
 
    (t.smooth.continuous.integrable_of_hasCompactSupport t.compact).2
  have := (setLIntegral_le_lintegral (Ioi 1) _).trans (hC _ t)
  rw [(witness h).2, top_le_iff] at this
  exact ENNReal.mul_ne_top ENNReal.coe_ne_top fin.ne this

end Arche.Lessons.SobolevSpaces.FalseL1
