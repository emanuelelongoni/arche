import Arche.Lessons.Astra.AnaLengthAnalysis3.Dust
open Filter Topology
namespace Arche.Lessons.Astra.ClaimsDevAnaLengthNoLengthInsideNumberedPieces2.Converse
open Set _root_.MeasureTheory Arche.Lessons.MeasureTheory.CantorSet
open Arche.Lessons.Astra.AnaLengthAnalysis3.Dust

theorem certificate :
    IsClosed (range value) ∧ range value ⊆ Icc (0:ℝ) 1 ∧ volume (range value) = 0 ∧
    (∀ x ∈ Icc (0:ℝ) 2, ∃ a ∈ range value, ∃ b ∈ range value, x = a + b) ∧
    ∀ x ∈ Icc (0:ℝ) 1, ∃ a ∈ range value, ∃ b ∈ range value, dist a b = x := by
  refine ⟨cantor.2.2.1.isClosed, ?_, cantor.2.1, two_dusts.1, ?_⟩
  · rintro _ ⟨u,rfl⟩
    simpa [cell,left,r] using inside u 0
  intro x hx
  obtain ⟨a,ha,b,hb,h⟩ := two_dusts.2.1 x ⟨by linarith [hx.1],hx.2⟩
  exact ⟨a,ha,b,hb,by rw [Real.dist_eq,← h,abs_of_nonneg hx.1]⟩
end Arche.Lessons.Astra.ClaimsDevAnaLengthNoLengthInsideNumberedPieces2.Converse
