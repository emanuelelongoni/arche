import Mathlib

namespace Arche.Lessons.Astra.ClaimsForgetting1.Film
noncomputable section

open Set
abbrev State (J : Type*) [PartialOrder J] := {S : Set J // IsLowerSet S}

variable {J : Type*} [PartialOrder J]

lemma flip (S : Set J) : IsLowerSet S ↔ IsLowerSet (Sᶜ : Set Jᵒᵈ) := by
  change IsLowerSet S ↔ IsUpperSet Sᶜ
  exact isUpperSet_compl.symm

def backwards (J : Type*) [PartialOrder J] : State J ≃ State Jᵒᵈ where
  toFun S := ⟨S.valᶜ,(flip S.val).mp S.property⟩
  invFun S := ⟨S.valᶜ,(flip S.val).mp S.property⟩
  left_inv S := Subtype.ext (compl_compl _)
  right_inv S := Subtype.ext (compl_compl _)

theorem film (J : Type*) [PartialOrder J] [Finite J] :
    (∀ S : Set J, IsLowerSet S ↔ IsLowerSet (Sᶜ : Set Jᵒᵈ)) ∧
    Nat.card (State J) = Nat.card (State Jᵒᵈ) :=
  ⟨flip,Nat.card_congr (backwards J)⟩

abbrev Has (j : J) := {S : State J // j ∈ S.val}
abbrev Lacks (j : J) := {S : State J // j ∉ S.val}

lemma large (J : Type*) [PartialOrder J] [Finite J] [Nonempty J] :
    ∃ j : J, Nat.card (Lacks j) ≤ Nat.card (Has j) := by
  obtain ⟨j,_,hj⟩ := (Set.toFinite (univ : Set J)).exists_minimal univ_nonempty
  have closed (S : State J) : IsLowerSet (insert j S.val) := by
    intro a b h hb
    rcases hb with rfl|hb
    · exact Or.inl (le_antisymm h (hj trivial h))
    exact Or.inr (S.property h hb)
  let f : Lacks j → Has j := fun S => ⟨⟨_,closed S.val⟩,mem_insert _ _⟩
  refine ⟨j,Nat.card_le_card_of_injective f ?_⟩
  intro A B e
  have eq : insert j A.val.val = insert j B.val.val := congrArg (fun T : Has j => T.val.val) e
  apply Subtype.ext
  apply Subtype.ext
  ext x
  by_cases h : x = j
  · simp [h,A.property,B.property]
  simpa [h] using Set.ext_iff.mp eq x

lemma split [Finite J] (j : J) : Nat.card (Has j) + Nat.card (Lacks j) = Nat.card (State J) := by
  classical
  letI := Fintype.ofFinite (State J)
  simp only [Nat.card_eq_fintype_card,Has,Lacks,Fintype.card_subtype_compl]
  exact Nat.add_sub_of_le (Fintype.card_subtype_le _)

theorem half (J : Type*) [PartialOrder J] [Finite J] [Nonempty J] :
    (∃ j : J, Nat.card (State J) ≤ 2 * Nat.card (Has j)) ∧
    (∃ j : J, 2 * Nat.card (Has j) ≤ Nat.card (State J)) := by
  obtain ⟨j,h⟩ := large J
  obtain ⟨k,hk⟩ := large Jᵒᵈ
  have e : Nat.card (Has (OrderDual.ofDual k)) = Nat.card (Lacks k) := by
    apply Nat.card_congr
    exact (backwards J).subtypeEquiv (fun S => by simp [backwards])
  have eq := (film J).2
  have sj := split j
  have sk := split k
  exact ⟨⟨j,by omega⟩,⟨OrderDual.ofDual k,by omega⟩⟩
end
end Arche.Lessons.Astra.ClaimsForgetting1.Film
