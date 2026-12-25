import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.FromABoat.Claim1

/-- Claim m1. `R v₁ v₂` is the pair of the velocities after the collision. If the rule is the same from
every boat, and two bodies with the velocities `v, -v` turn back, then the velocities are exchanged in
every collision. There is such a rule, namely the exchange. -/
theorem certificate :
    (∀ R : ℝ → ℝ → ℝ × ℝ, (∀ v₁ v₂ u : ℝ, R (v₁ + u) (v₂ + u) = R v₁ v₂ + (u, u)) →
      (∀ v : ℝ, R v (-v) = (-v, v)) → ∀ v₁ v₂ : ℝ, R v₁ v₂ = (v₂, v₁)) ∧
    (∃ R : ℝ → ℝ → ℝ × ℝ, (∀ v₁ v₂ u : ℝ, R (v₁ + u) (v₂ + u) = R v₁ v₂ + (u, u)) ∧
      ∀ v : ℝ, R v (-v) = (-v, v)) := by
  refine ⟨fun R boat turn v₁ v₂ => ?_, fun v₁ v₂ => (v₂, v₁), fun _ _ _ => rfl, fun _ => rfl⟩
  have h := boat ((v₁ - v₂) / 2) (-((v₁ - v₂) / 2)) ((v₁ + v₂) / 2)
  rw [turn, show (v₁ - v₂) / 2 + (v₁ + v₂) / 2 = v₁ by ring,
    show -((v₁ - v₂) / 2) + (v₁ + v₂) / 2 = v₂ by ring] at h
  rw [h]
  exact Prod.ext (by simp only [Prod.fst_add]; ring) (by simp only [Prod.snd_add]; ring)

end Arche.Developments.FromABoat.Claim1
