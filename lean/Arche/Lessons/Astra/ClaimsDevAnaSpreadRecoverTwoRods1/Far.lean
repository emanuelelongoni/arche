import Mathlib

open Real MeasureTheory
open scoped ENNReal

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaSpreadRecoverTwoRods1.Far

def f (t y : ℝ) := exp (y^2/4) * exp (-(y^2)/(4*t)) / √(4*π*t)

lemma combine {t : ℝ} (ht : 0 < t) :
    f t = fun y => exp (-((1-t)/(4*t)) * y^2) / √(4*π*t) := by
  funext y
  rw [f, ← exp_add]
  congr 2
  field_simp
  ring

theorem certificate :
    (∀ t : ℝ, 0 < t → t < 1 → Integrable (f t) ∧ (∫ y, f t y) = 1 / √(1-t)) ∧
    (∀ t : ℝ, 1 ≤ t → (∫⁻ y, ENNReal.ofReal (f t y)) = ∞) := by
  constructor
  · intro t ht h1
    have b : 0 < (1-t)/(4*t) := div_pos (by linarith) (by positivity)
    rw [combine ht]
    refine ⟨(integrable_exp_neg_mul_sq b).div_const _, ?_⟩
    rw [integral_div, integral_gaussian, ← sqrt_div (by positivity),
      show π / ((1-t)/(4*t)) / (4*π*t) = 1 / (1-t) by field_simp,
      sqrt_div (by norm_num), sqrt_one]
  · intro t ht
    have ht' : 0 < t := by linarith
    have pos : 0 < 1 / √(4*π*t) := by positivity
    have lower (y : ℝ) : 1 / √(4*π*t) ≤ f t y := by
      rw [combine ht']
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact Real.one_le_exp_iff.mpr (mul_nonneg
        (neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)))
        (sq_nonneg y))
    apply top_unique
    calc
      ∞ = ∫⁻ _ : ℝ, ENNReal.ofReal (1 / √(4*π*t)) := by
        rw [lintegral_const,Real.volume_univ,ENNReal.mul_top (ENNReal.ofReal_pos.mpr pos).ne']
      _ ≤ _ := lintegral_mono fun y => ENNReal.ofReal_le_ofReal (lower y)

end Arche.Lessons.Astra.ClaimsDevAnaSpreadRecoverTwoRods1.Far
