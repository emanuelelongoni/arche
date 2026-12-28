import Mathlib

open Real MeasureTheory Set Filter Topology Finset
noncomputable section
namespace Arche.Lessons.Astra.ClaimsShareSecret1.Five

abbrev Row := Fin 5 → Bool

/-- True denotes a club, and the middle card is a heart. -/
def row (a b : Bool) : Row := ![a,!a,false,!b,b]

def turn (r : Row) (k : Fin 5) : Row := fun i => r (i+k)

def adjacent (r : Row) := ∃ i : Fin 5, r i = true ∧ r (i+1) = true

open Classical in
def probability (r : Row) (S : Set Row) : ℝ :=
  (∑ k : Fin 5, if turn r k ∈ S then (1:ℝ) else 0) / 5

theorem five_cards :
    (∀ a b k, adjacent (turn (row a b) k) ↔ a = true ∧ b = true) ∧
    (∀ a b c d, ¬(a = true ∧ b = true) → ¬(c = true ∧ d = true) →
      (∃ k, turn (row a b) k = row c d) ∧
      ∀ S, probability (row a b) S = probability (row c d) S) := by
  classical
  constructor
  · unfold adjacent
    decide
  have rotations : ∀ a b c d, ¬(a = true ∧ b = true) → ¬(c = true ∧ d = true) →
      ∃ k, ∀ i, turn (row a b) k i = row c d i := by decide
  intro a b c d hab hcd
  obtain ⟨k,hk⟩ := rotations a b c d hab hcd
  refine ⟨⟨k,funext hk⟩,fun S => ?_⟩
  have eq (j) : turn (row a b) (j+k) = turn (row c d) j := by
    funext i
    simpa only [turn,add_assoc] using hk (i+j)
  unfold probability
  rw [← Equiv.sum_comp (Equiv.addRight k) (fun j => if turn (row a b) j ∈ S then (1:ℝ) else 0)]
  simp only [Equiv.coe_addRight,eq]

end Arche.Lessons.Astra.ClaimsShareSecret1.Five
