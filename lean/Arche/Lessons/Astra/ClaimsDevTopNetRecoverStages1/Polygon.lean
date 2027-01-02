import Arche.Lessons.Astra.ClaimsDevTopNetRecoverStages1.Arc
import Arche.Lessons.Astra.ClaimsDevTopNetRecoverStages1.Split
import Arche.Lessons.Astra.ClaimsDevTopNetRecoverStages1.Parts

namespace Arche.Lessons.Astra.ClaimsDevTopNetRecoverStages1.Polygon
open Arche.Developments.Stages.Claim1 Real Parts
noncomputable section

/-- Add successive oriented arc lengths on the unit circle from a to π.
The subdivision angles in the application increase strictly between 0 and π. -/
def arcs (a : ℝ) : List ℝ → ℝ
  | [] => π - a
  | t :: l => (t-a) + arcs t l

lemma telescope (a : ℝ) (l : List ℝ) : arcs a l = π - a := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih => rw [arcs, ih]; ring

/-- The two ends are included once in each half, independently of membership in F. -/
def mixed (F : Finset Circle) :=
  arcs 0 (inside F 0 π) +
    way ((π :: (inside F π (2*π) ++ [2 * π])).map fun t => (Circle.exp t : ℂ))

lemma sharpen (F G : Finset Circle) (new : ∀ z ∈ G, z ∉ F → angle z ≤ π) :
    len G < mixed F := by
  have h := insertEnds F G new
  rw [Split.split] at h
  rw [mixed, telescope, sub_zero]
  exact h.trans_lt (add_lt_add_of_lt_of_le (Arc.upper _ (sorted _ _ _) (bounds _ _ _)) le_rfl)

theorem certificate (F G : Finset Circle) (_hF : F.Nonempty) (sub : F ⊆ G) :
    len F ≤ len G ∧ len G < 2 * π ∧
    ((∀ z ∈ G, z ∉ F → angle z ≤ π) → len G < mixed F) := by
  refine ⟨len_mono sub, ?_, sharpen F G⟩
  have h := sharpen G G (fun _ hz e => (e hz).elim)
  rw [mixed, telescope, sub_zero] at h
  linarith [Split.lower (inside G π (2*π)) (sorted _ _ _) (bounds _ _ _)]

end
end Arche.Lessons.Astra.ClaimsDevTopNetRecoverStages1.Polygon
