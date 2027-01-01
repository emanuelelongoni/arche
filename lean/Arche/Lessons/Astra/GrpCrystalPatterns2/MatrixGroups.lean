import Arche.Lessons.Astra.GrpCrystalPatterns2.Boxes
import Arche.Lessons.Astra.GrpCrystalPatterns2.Involutions
import Arche.Lessons.Astra.GrpCrystalPatterns2.Jordan
import Arche.Lessons.Astra.GrpCrystalPatterns2.Round

/-! Integral conjugacy of finite matrix groups, with the explicit simultaneous bound. -/

namespace Arche.Lessons.Astra.GrpCrystalPatterns2.MatrixGroups

open Matrix Shared Arche.Lessons.Linear.FiniteOrderIntegerMatrices
open scoped Classical
noncomputable section

theorem catalogue {n : ℕ} (hn : 1 ≤ n) : Catalogue (Boxes.groups n) := by
  apply Boxes.catalogue
  intro G hf
  obtain ⟨T,hT⟩ := Round.round hn G hf
  exact Jordan.bounded hn G T hT

/-- S consists of finite subgroups whose every entry meets the bound.
The same U works for all elements of G. The final example distinguishes
integral conjugacy from abstract group isomorphism. -/
theorem certificate :
    (∀ n : ℕ, 1 ≤ n → ∃ S : Set (Subgroup (IntGL n)), S.Finite ∧
      (∀ H ∈ S, Finite H ∧ ∀ g ∈ H, ∀ i j,
        |((g : Matrix (Fin n) (Fin n) ℤ) i j : ℝ)| ≤
          (n.factorial : ℝ) * (n : ℝ) ^ ((3 : ℝ) * n / 2)) ∧
      (∀ G : Subgroup (IntGL n), Finite G → ∃ H ∈ S, ∃ U : IntGL n,
        (∀ g, g ∈ G ↔ U⁻¹ * g * U ∈ H) ∧ Nonempty (G ≃* H)) ∧
      ∀ G : Subgroup (IntGL n), Finite G → Nat.card G ≤ Nat.card (GL (Fin n) (ZMod 3))) ∧
    Involutions.Comparison := by
  refine ⟨fun n hn => ?_, Involutions.comparison⟩
  have cat := catalogue hn
  refine ⟨_,cat.1,cat.2.1,?_,fun G hG => ?_⟩
  · intro G hG
    obtain ⟨H,m,U,hu⟩ := cat.2.2 G hG
    exact ⟨H,m,U,hu,Boxes.abstract_iso hu⟩
  · exact (finiteOrderIntegerMatrices (n := n)).2.2.2.2.2 G

end

end Arche.Lessons.Astra.GrpCrystalPatterns2.MatrixGroups
