import Mathlib

namespace Arche.Lessons.Matroids.FalseStable
open Finset
def Stable {V : Type} (edge : V → V → Prop) (s : Finset V) :=
  ∀ a ∈ s, ∀ b ∈ s, ¬ edge a b

def pathEdge (a b : Fin 3) : Prop :=
  (a = 1 ∧ b ≠ 1) ∨ (a ≠ 1 ∧ b = 1)

instance (a b : Fin 3) : Decidable (pathEdge a b) := by unfold pathEdge; infer_instance

abbrev middle : Finset (Fin 3) := {1}
abbrev ends : Finset (Fin 3) := {0, 2}

/-- comb.matroids.false-stable.witness -/
theorem obstruction :
    (∀ {V : Type} (edge : V → V → Prop), Stable edge ∅ ∧
      ∀ S T, S ⊆ T → Stable edge T → Stable edge S) ∧
    Stable pathEdge middle ∧ Stable pathEdge ends ∧ middle.card < ends.card ∧
    ¬ ∃ x ∈ ends \ middle, Stable pathEdge (insert x middle) := by
  constructor
  · intro V edge
    exact ⟨by simp [Stable], fun _ _ h st a ha b hb => st a (h ha) b (h hb)⟩
  · simp [Stable, middle, ends, pathEdge]

end Arche.Lessons.Matroids.FalseStable
