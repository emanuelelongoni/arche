import Mathlib
open Filter Topology
namespace Arche.Lessons.Astra.LogicQuantifiers2.Equal
abbrev E := ↥({1,2} : Set ℕ)
def a : E := ⟨1,by simp⟩
def b : E := ⟨2,by simp⟩
def Q (A B : Set E) := A.ncard = B.ncard

theorem certificate :
    (∀ (h : E → E), Function.Bijective h → ∀ A B : Set E,
      Q A B ↔ Q (h '' A) (h '' B)) ∧
    Q {a} {b} ∧ ({a} : Set E) ∩ {b} = ∅ ∧ ¬ Q {a} ∅ ∧
    ¬ (∀ A B, Q A B ↔ Q A (A ∩ B)) := by
  have ne : a ≠ b := fun h => absurd (congrArg Subtype.val h) (by decide)
  have dis : ({a} : Set E) ∩ {b} = ∅ := by simp [ne]
  have eq : Q {a} {b} := by simp [Q]
  have no : ¬ Q {a} ∅ := by simp [Q]
  refine ⟨?_,eq,dis,no,fun h => no (dis ▸ (h {a} {b}).mp eq)⟩
  intro h hh A B
  simp [Q,Set.ncard_image_of_injective _ hh.1]
end Arche.Lessons.Astra.LogicQuantifiers2.Equal
