import Arche.Lessons.Astra.LogicQuantifiers1.Shared
namespace Arche.Lessons.Astra.LogicQuantifiers1.Copied
open Arche.Lessons.Astra.LogicQuantifiers1.Shared

variable {E : Type*}

def copy (Q : Set E → Set E → Prop) (A B : Set E) := Q A (A ∩ B)

lemma passes (Q : Set E → Set E → Prop) : Conservative (copy Q) := by
  intro A B
  unfold copy
  rw [← Set.inter_assoc, Set.inter_self]

lemma fixed (Q : Set E → Set E → Prop) : copy Q = Q ↔ Conservative Q := by
  constructor
  · intro eq A B
    exact iff_of_eq (congrFun (congrFun eq A) B).symm
  · intro h
    funext A B
    exact propext (h A B).symm

theorem copied (Q : Set E → Set E → Prop) :
    Conservative (copy Q) ∧
    (copy Q = Q ↔ Conservative Q) ∧
    copy (copy Q) = copy Q ∧
    (Conservative Q ↔ ∃ P, copy P = Q) ∧
    (∀ A B : Set E, A.Finite →
      (copy (fun X Y => X = Y) A B ↔ A ⊆ B) ∧
      (copy (fun X Y => X.ncard = Y.ncard) A B ↔ A ⊆ B) ∧
      copy (fun X Y => Y ⊆ X) A B ∧
      ¬ copy (fun X Y => ¬ Y ⊆ X) A B ∧
      (copy (fun X Y => X.ncard = Y.ncard + 1) A B ↔ (A \ B).ncard = 1)) := by
  refine ⟨passes Q, fixed Q, (fixed _).mpr (passes Q),
    ⟨fun h => ⟨Q,(fixed _).mpr h⟩, ?_⟩, ?_⟩
  · rintro ⟨P, rfl⟩
    exact passes P
  · intro A B ha
    have eq : A = A ∩ B ↔ A ⊆ B :=
      ⟨fun h => Set.Subset.trans (subset_of_eq h) Set.inter_subset_right, fun h =>
        (Set.inter_eq_self_of_subset_left h).symm⟩
    refine ⟨eq, ?_, Set.inter_subset_left, fun hn => hn Set.inter_subset_left, ?_⟩
    · exact ⟨fun h => eq.mp (Set.eq_of_subset_of_ncard_le Set.inter_subset_left
        (le_of_eq h) ha).symm, fun h => congrArg Set.ncard (eq.mpr h)⟩
    · change A.ncard = (A ∩ B).ncard + 1 ↔ _
      have := Set.ncard_inter_add_ncard_sdiff_eq_ncard A B ha
      omega

end Arche.Lessons.Astra.LogicQuantifiers1.Copied
