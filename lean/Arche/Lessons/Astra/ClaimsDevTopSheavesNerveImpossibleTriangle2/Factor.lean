import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsDevTopSheavesNerveImpossibleTriangle2.Factor

/-- On overlap ij, the ratio of distances is multiplied by the scale at j divided
by the scale at i. Around the ring each scale cancels exactly once. -/
theorem invariant (a b c d u v w t : ℝ)
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (ht : 0 < t) :
    (a * (v / u)) * (b * (w / v)) * (c * (t / w)) * (d * (u / t)) = a * b * c * d := by
  field_simp

/-- The four scaled ratios of distances are all one. -/
def Fits (d u v w t : ℝ) : Prop :=
  2 * (v / u) = 1 ∧ 3 * (w / v) = 1 ∧ (1 / 12) * (t / w) = 1 ∧ d * (u / t) = 1

/-- The last ratio is forced, and even four strict enlargements suffice. -/
theorem last_factor (d : ℝ) :
    (2 : ℝ) * 3 * (1 / 12) = 1 / 2 ∧
    ((∃ u v w t : ℝ, 0 < u ∧ 0 < v ∧ 0 < w ∧ 0 < t ∧ Fits d u v w t) ↔ d = 2) ∧
    Fits 2 12 6 2 24 := by
  have fit : Fits 2 12 6 2 24 := by norm_num [Fits]
  refine ⟨by norm_num, ⟨?_, ?_⟩, fit⟩
  · rintro ⟨u, v, w, t, hu, hv, hw, ht, h₁, h₂, h₃, h₄⟩
    have prod := invariant 2 3 (1 / 12) d u v w t hu hv hw ht
    rw [h₁, h₂, h₃, h₄] at prod
    linarith
  · rintro rfl
    exact ⟨12, 6, 2, 24, by norm_num, by norm_num, by norm_num, by norm_num, fit⟩

end Arche.Lessons.Astra.ClaimsDevTopSheavesNerveImpossibleTriangle2.Factor
