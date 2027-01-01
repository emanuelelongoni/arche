import Arche.Lessons.Astra.GrpCrystalPatterns2.Representatives
import Arche.Lessons.Astra.GrpCrystalPatterns2.MatrixGroups

/-! Bieberbach’s third theorem, retaining the fractional-lattice description and the finite count. -/

namespace Arche.Lessons.Astra.GrpCrystalPatterns2.Third

open Arche.Lessons.Crystals.Bieberbach Frames Shared Codes Representatives
open scoped Classical
noncomputable section

/-- The order N in the normal form is the actual order of the point group.
The elements of Code H prescribe one residue class for every linear part.
Only crystallographic groups are used as representatives in R. -/
theorem certificate {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {n : ℕ} (hn : 1 ≤ n) (dim : Module.finrank ℝ V = n) :
    (∃ R : Set (Subgroup (V ≃ᵃⁱ[ℝ] V)), R.Finite ∧
      (∀ Γ ∈ R, IsCrystallographic Γ) ∧
      ∀ Γ, IsCrystallographic Γ →
        ∃ Δ ∈ R, Nonempty (Γ ≃* Δ) ∧ AffineConjugate Γ Δ) ∧
    (∀ Γ Δ : Subgroup (V ≃ᵃⁱ[ℝ] V), IsCrystallographic Γ → IsCrystallographic Δ →
      (Nonempty (Γ ≃* Δ) ↔ AffineConjugate Γ Δ)) ∧
    ∃ S : Set (Subgroup (IntGL n)), Catalogue S ∧
      (∀ H ∈ S, Finite (Code H) ∧ Nat.card (Fin n → ZMod (Nat.card H)) = Nat.card H ^ n ∧
        Nat.card (Code H) = (Nat.card H ^ n) ^ Nat.card H ∧
        (Set.range (decode H)).ncard ≤ (Nat.card H ^ n) ^ Nat.card H) ∧
      ∀ Γ : Subgroup (V ≃ᵃⁱ[ℝ] V), IsCrystallographic Γ → ∃ H ∈ S,
        ∃ (E : Integral.Frame Γ H) (s : V) (c : Code H),
          Nat.card H = Nat.card (pointGroup Γ) ∧
          (∀ g : Γ, Nat.card H • Normal.shift E s g ∈ Set.range embedZ) ∧
          (∀ a, action 1 a ∈ image (Normal.chart E.F s) Γ ↔ a ∈ Set.range embedZ) ∧
          image (Normal.chart E.F s) Γ = decode H c := by
  have cat := MatrixGroups.catalogue hn
  refine ⟨finite_reps dim cat,fun _ _ => Average.affine_iff,_,cat,fun H m => ?_,
    fun _ h => Normal.normal_form dim h cat⟩
  have hf := (cat.2.1 H m).1
  obtain ⟨a,b,c⟩ := sizes H hf
  exact ⟨a,b,c,bound H hf⟩

end

end Arche.Lessons.Astra.GrpCrystalPatterns2.Third
