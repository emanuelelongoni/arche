import Arche.Lessons.LebesgueMeasure.Maximal
namespace Arche.Lessons.Astra.ClaimsDevAnaLebesgueDifferentiationGrainUnderTheGlass2.Bounds
open MeasureTheory Metric Arche.Lessons.LebesgueMeasure.Maximal
open scoped ENNReal

noncomputable def estimate (n : ℕ) : ℝ := (3:ℝ)^n / (1/2) * (1/100)

theorem bounds :
    (∀ (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℂ), Integrable f volume →
      (∫⁻ x, ‖f x‖ₑ) = ENNReal.ofReal (1/100) →
      volume {x | ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal (1/2) * volume (ball x r) <
        ∫⁻ y in ball x r, ‖f y‖ₑ} ≤ ENNReal.ofReal (estimate n)) ∧
    100 * estimate 1 = 6 ∧ 100 * estimate 2 = 18 ∧ 100 * estimate 3 = 54 := by
  refine ⟨?_, by norm_num [estimate], by norm_num [estimate], by norm_num [estimate]⟩
  intro n f hf h
  have w := (maximal_inequality volume hf (ENNReal.ofReal_pos.mpr (by norm_num : (0:ℝ)<1/2))
    ENNReal.ofReal_ne_top).2
  rw [h] at w
  refine (measure_mono ?_).trans (w.trans_eq ?_)
  · rintro x ⟨r,hr,he⟩
    simp only [Set.mem_ofPred_eq, lt_iSup_iff]
    exact ⟨r, ⟨hr,
      ((ENNReal.lt_div_iff_mul_lt (.inl (measure_ball_pos volume x hr).ne')
        (.inl measure_ball_lt_top.ne)).mpr he)⟩⟩
  · simp only [factor, finrank_euclideanSpace_fin, estimate]
    rw [← ENNReal.ofReal_div_of_pos (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring

end Arche.Lessons.Astra.ClaimsDevAnaLebesgueDifferentiationGrainUnderTheGlass2.Bounds
