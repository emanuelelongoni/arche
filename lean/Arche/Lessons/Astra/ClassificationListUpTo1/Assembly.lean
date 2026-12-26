import Arche.Lessons.Astra.ClassificationListUpTo1.Cover
import Arche.Lessons.Astra.ClassificationListUpTo1.Rows


namespace Arche.Lessons.Astra.ClassificationListUpTo1.Assembly

open Arche.Drills.Items TwentyAndTwentyEight TwentyEightGroups TwoRunsPSquaredQ Subgroup
open Shared Arche.Lessons.Astra.ZooPlan1.Statistics

def gnu : Fin 15 → ℕ := ![1,1,1,2,1,2,1,5,2,2,1,5,1,2,1]

lemma distinct {i j : Fin 28} (e : M i ≃* M j) : i = j := by
  by_contra ne
  obtain ⟨k,h⟩ := Rows.certificate i j ne (Nat.card_congr e.toEquiv)
  exact h (count_congr e k)

theorem certificate :
    (∀ i, Nat.card (M i) = size i ∧ 1 ≤ size i ∧ size i ≤ 15) ∧
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G ≤ 15 → ∃! i, Nonempty (G ≃* M i)) ∧
    (∀ i j, i ≠ j → ¬ Nonempty (M i ≃* M j)) ∧
    (∀ k : Fin 15, Nat.card {i // Nat.card (M i) = k.val + 1} = gnu k) ∧
    (∑ k, gnu k) = 28 ∧ Nat.card (Fin 28) = 28 := by
  refine ⟨fun i => ⟨card i,(by decide +kernel : ∀ i, 1 ≤ size i ∧ size i ≤ 15) i⟩,?_,
    fun i j ne ⟨e⟩ => ne (distinct e),?_,by decide +kernel,Nat.card_fin _⟩
  · intro G _ _ n
    obtain ⟨i,⟨e⟩⟩ := Cover.cover n
    exact ⟨i,⟨e⟩,fun j ⟨f⟩ => distinct (f.symm.trans e)⟩
  · simp only [card,Nat.card_eq_fintype_card,Fintype.card_subtype]
    decide +kernel

end Arche.Lessons.Astra.ClassificationListUpTo1.Assembly
