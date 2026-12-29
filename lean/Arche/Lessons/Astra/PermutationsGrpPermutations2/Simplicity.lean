import Arche.Lessons.Astra.PermutationsGrpPermutations2.Reduce

/-! The precise range of simplicity. The large degrees use the cycle-type argument.
The small degrees use their orders and the normal Klein four subgroup. -/

noncomputable section
namespace Arche.Lessons.Astra.PermutationsGrpPermutations2.Simplicity

open Equiv Equiv.Perm Subgroup Arche.Lessons.PermutationGroups.Jordan
open Shared Reduce
variable {α : Type*} [Fintype α] [DecidableEq α]


open Arche.Lessons.Permutations.AlternatingSimple (notSimpleThroughTwo simpleAtThree)
abbrev A (n : ℕ) := alternatingGroup (Fin n)

lemma by_triple {n : ℕ} (size : 5 ≤ n) : Nontrivial (A n) := by
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  let c : Fin n := ⟨2,by omega⟩
  have t := triple (a := a) (b := b) (c := c) (by simp [a,b]) (by simp [a,c]) (by simp [b,c])
  exact ⟨⟨⟨_,mem_alternatingGroup.mpr t.sign⟩,1,fun e => t.ne_one (congrArg Subtype.val e)⟩⟩

lemma from_five {n : ℕ} (size : 5 ≤ n) : IsSimpleGroup (A n) := by
  have := by_triple size
  refine IsSimpleGroup.mk ?_
  intro N hN
  exact or_iff_not_imp_left.mpr (whole size N)

lemma klein : ∃ K : Subgroup (A 4), K.Normal ∧ Nat.card K = 4 ∧ K ≠ ⊥ ∧ K ≠ ⊤ := by
  have n := Nat.card_fin 4
  have m := alternatingGroup.kleinFour_card_of_card_eq_four n
  refine ⟨_,alternatingGroup.normal_kleinFour n,m,?_,?_⟩
  · intro h
    rw [h,Subgroup.card_bot] at m
    omega
  · intro h
    rw [h,Subgroup.card_top,nat_card_alternatingGroup,n] at m
    norm_num at m

lemma range_exact (n : ℕ) : IsSimpleGroup (A n) ↔ n = 3 ∨ 5 ≤ n := by
  constructor
  · intro h
    by_cases large : 5 ≤ n
    · exact .inr large
    rcases (show n ≤ 2 ∨ n = 3 ∨ n = 4 by omega) with low | rfl | rfl
    · exact (notSimpleThroughTwo low h).elim
    · exact .inl rfl
    obtain ⟨K,hK,_,hb,ht⟩ := klein
    exact ((IsSimpleGroup.eq_bot_or_eq_top_of_normal K).elim hb ht).elim
  · rintro (rfl | size)
    · exact simpleAtThree
    · exact from_five size

/-- **grp.permutations.an-simple.proof-cases-on-cycle-type-down-to-a-3-cycle**.
All normal subgroups in degrees at least five, the low-degree orders, the
Klein four obstruction and the exact simplicity range. -/
theorem by_cycle_type :
    (∀ n, 5 ≤ n → IsSimpleGroup (A n)) ∧
    (∀ n, 5 ≤ n → ∀ N : Subgroup (A n), N.Normal → N ≠ ⊥ → N = ⊤) ∧
    Nat.card (A 1) = 1 ∧ Nat.card (A 2) = 1 ∧ Nat.card (A 3) = 3 ∧ Nat.card (A 4) = 12 ∧
    (∃ K : Subgroup (A 4), K.Normal ∧ Nat.card K = 4 ∧ K ≠ ⊥ ∧ K ≠ ⊤) ∧
    (∀ n, IsSimpleGroup (A n) ↔ n = 3 ∨ 5 ≤ n) := by
  refine ⟨fun _ h => from_five h,fun _ h N _ => whole h N,?_,?_,?_,?_,klein,range_exact⟩
  · rw [A,alternatingGroup.eq_bot_of_card_le_two (by simp), Subgroup.card_bot]
  all_goals rw [A,nat_card_alternatingGroup,Nat.card_fin]; decide

end Arche.Lessons.Astra.PermutationsGrpPermutations2.Simplicity
