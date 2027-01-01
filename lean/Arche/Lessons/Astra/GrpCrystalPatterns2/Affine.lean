import Arche.Lessons.Astra.GrpCrystalPatterns2.Average
import Arche.Lessons.Astra.GrpCrystalPatterns2.Bricks

/-! Bieberbach’s second theorem and the comparison of the two grids. -/

namespace Arche.Lessons.Astra.GrpCrystalPatterns2.Affine

open Arche.Lessons.Crystals.Bieberbach Frames
open scoped Classical
noncomputable section

/-- The order F(x+s) realizes the given isomorphism. The equivalence uses the
alternate notation F x+c. The same proof also covers dimension zero. -/
theorem certificate :
    (∀ {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
      {Γ Δ : Subgroup (V ≃ᵃⁱ[ℝ] V)}, IsCrystallographic Γ → IsCrystallographic Δ →
      (∀ φ : Γ ≃* Δ, ∃ (F : V ≃ₗ[ℝ] V) (s : V), ∀ (g : Γ) (y : V),
        (φ g : V ≃ᵃⁱ[ℝ] V) y = F ((g : V ≃ᵃⁱ[ℝ] V) (F.symm y - s) + s)) ∧
      (Nonempty (Γ ≃* Δ) ↔ AffineConjugate Γ Δ)) ∧ Bricks.Comparison := by
  refine ⟨?_, Bricks.comparison⟩
  intro V _ _ _ Γ Δ h k
  exact ⟨Average.realize h k, Average.affine_iff h k⟩

end

end Arche.Lessons.Astra.GrpCrystalPatterns2.Affine
