import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevAnaSpreadSpaceThunder2.Sphere
open Real Set MeasureTheory Metric
noncomputable section

abbrev Space := EuclideanSpace ℝ (Fin 3)
abbrev Dir := ↥(sphere (0 : Space) 1)

def sound (μ : Measure Dir) (g : Space → ℝ) (x : Space) (t : ℝ) :=
  t * ∫ d : Dir, g (x + t • d.val) ∂μ

lemma radius (t : ℝ) (ht : 0 ≤ t) (d : Dir) : ‖t • d.val‖ = t := by
  have hd : ‖d.val‖ = 1 := by simp
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht,hd,mul_one]

theorem hollow_source (μ : Measure Dir) [IsProbabilityMeasure μ] (g : Space → ℝ)
    (inside : ∀ y, 2 < ‖y‖ → ‖y‖ < 3 → 0 < g y)
    (outside : ∀ y, ¬ (2 < ‖y‖ ∧ ‖y‖ < 3) → g y = 0)
    (avg : ∀ t : ℝ, 2 < t → t < 3 → Integrable (fun d : Dir => g (t • d.val)) μ)
    (t : ℝ) (ht : 0 ≤ t) : sound μ g 0 t ≠ 0 ↔ 2 < t ∧ t < 3 := by
  simp only [sound, zero_add]
  by_cases h : 2 < t ∧ t < 3
  · have pos (d : Dir) : 0 < g (t • d.val) :=
      inside _ (by rw [radius t ht]; exact h.1) (by rw [radius t ht]; exact h.2)
    have hp : 0 < ∫ d : Dir, g (t • d.val) ∂μ := by
      rw [integral_pos_iff_support_of_nonneg (fun d => (pos d).le) (avg t h.1 h.2)]
      rw [show Function.support (fun d : Dir => g (t • d.val)) = univ from eq_univ_of_forall fun d => (pos d).ne']
      simp
    exact iff_of_true (mul_pos (by linarith [h.1]) hp).ne' h
  · have hz (d : Dir) : g (t • d.val) = 0 := outside _ (by rwa [radius t ht])
    simp [hz,h]
end
end Arche.Lessons.Astra.ClaimsDevAnaSpreadSpaceThunder2.Sphere
