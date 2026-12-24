import Mathlib

namespace Arche.Lessons.Cosets.Statements.CosetEquality

open MulOpposite
open scoped Pointwise

variable {G : Type*} [Group G]

/-- Source: grp.cosets.coset-equality. Equality and the three equivalent criteria on each side. -/
theorem cosetEquality (H : Subgroup G) (a b : G) :
    (a • (H : Set G) = b • (H : Set G) ↔ a⁻¹ * b ∈ H) ∧
    (a • (H : Set G) = b • (H : Set G) ↔ b ∈ a • (H : Set G)) ∧
    (a • (H : Set G) = b • (H : Set G) ↔ a ∈ b • (H : Set G)) ∧
    (op a • (H : Set G) = op b • (H : Set G) ↔ a * b⁻¹ ∈ H) ∧
    (op a • (H : Set G) = op b • (H : Set G) ↔ b ∈ op a • (H : Set G)) ∧
    (op a • (H : Set G) = op b • (H : Set G) ↔ a ∈ op b • (H : Set G)) := by
  have left := leftCoset_eq_iff H (x := a) (y := b)
  have leftSwapped := eq_comm.trans (leftCoset_eq_iff H (x := b) (y := a))
  have right := rightCoset_eq_iff H (x := a) (y := b)
  have rightSwapped := eq_comm.trans (rightCoset_eq_iff H (x := b) (y := a))
  exact ⟨left, left.trans (mem_leftCoset_iff a).symm,
    leftSwapped.trans (mem_leftCoset_iff b).symm, rightSwapped,
    right.trans (mem_rightCoset_iff a).symm, rightSwapped.trans (mem_rightCoset_iff b).symm⟩

end Arche.Lessons.Cosets.Statements.CosetEquality
