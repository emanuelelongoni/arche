import Arche.Lessons.RootSystems.Angles

noncomputable section
open scoped RealInnerProductSpace
open Arche.Lessons.RootSystems.Shared InnerProductGeometry Real
namespace Arche.Lessons.RootSystems.FalseAngle

/-- The angle of `72` degrees. -/
def seventyTwo : ℝ := 72 / 180 * π

/-- `0 < 4 cos² 72° < 1`, because `60° < 72° < 90°`. -/
lemma cos_range : 0 < 4 * cos seventyTwo ^ 2 ∧ 4 * cos seventyTwo ^ 2 < 1 := by
  have hp := pi_pos
  have h1 : 0 < cos seventyTwo :=
    cos_pos_of_mem_Ioo ⟨by unfold seventyTwo; linarith, by unfold seventyTwo; linarith⟩
  have h2 : cos seventyTwo < 1 / 2 := by
    rw [← cos_pi_div_three]
    exact cos_lt_cos_of_nonneg_of_le_pi_div_two (by linarith)
      (by unfold seventyTwo; linarith) (by unfold seventyTwo; linarith)
  exact ⟨by positivity, by nlinarith⟩

/-- Step 1: no root system contains two roots with the angle `72°`. -/
theorem no_seventy_two {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Φ : Set E}
    (h : IsRootSystem Φ) {α β : E} (hα : α ∈ Φ) (hβ : β ∈ Φ) : angle α β ≠ seventyTwo := by
  intro h1
  obtain ⟨h2, h3⟩ := cos_range
  obtain ⟨p, hp⟩ := h.int β hβ α hα
  obtain ⟨q, hq⟩ := h.int α hα β hβ
  have h4 := Angles.product (h.ne_zero hα) (h.ne_zero hβ)
  rw [hp, hq, h1] at h4
  rw [← h4] at h2 h3
  have h5 : 0 < p * q := by exact_mod_cast h2
  have h6 : p * q < 1 := by exact_mod_cast h3
  omega

/-- Certifies grp.root-systems.false-angle.witness: the claim that every angle between
`0` and `180` degrees occurs in a root system is false. -/
theorem false_angle : ¬ ∀ θ : ℝ, 0 < θ → θ < π →
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E) (Φ : Set E),
      IsRootSystem Φ ∧ ∃ α ∈ Φ, ∃ β ∈ Φ, angle α β = θ := by
  intro hc
  have hp := pi_pos
  obtain ⟨E, _, _, Φ, h, α, hα, β, hβ, h1⟩ :=
    hc seventyTwo (by unfold seventyTwo; linarith) (by unfold seventyTwo; linarith)
  exact no_seventy_two h hα hβ h1

end Arche.Lessons.RootSystems.FalseAngle
