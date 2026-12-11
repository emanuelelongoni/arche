import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic

namespace Arche.Lessons.Permutations.AlternatingSimple

theorem simpleFromFive {n : ℕ} (h : 5 ≤ n) : IsSimpleGroup (alternatingGroup (Fin n)) :=
  alternatingGroup.isSimpleGroup (by simpa using h)

theorem simpleAtThree : IsSimpleGroup (alternatingGroup (Fin 3)) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  apply isSimpleGroup_of_prime_card (p := 3)
  rw [nat_card_alternatingGroup, Nat.card_fin]
  decide

theorem notSimpleAtFour : ¬ IsSimpleGroup (alternatingGroup (Fin 4)) := by
  intro h
  have : IsSimpleGroup (alternatingGroup (Fin 4)) := h
  let V := alternatingGroup.kleinFour (Fin 4)
  have hn : Nat.card (Fin 4) = 4 := Nat.card_fin 4
  have : V.Normal := alternatingGroup.normal_kleinFour hn
  have hc : Nat.card V = 4 := alternatingGroup.kleinFour_card_of_card_eq_four hn
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal V with heq | heq
  · rw [heq, Subgroup.card_bot] at hc
    omega
  · rw [heq, Subgroup.card_top, nat_card_alternatingGroup, hn] at hc
    norm_num at hc

theorem notSimpleThroughTwo {n : ℕ} (h : n ≤ 2) :
    ¬ IsSimpleGroup (alternatingGroup (Fin n)) := by
  intro hs
  have : IsSimpleGroup (alternatingGroup (Fin n)) := hs
  have heq : alternatingGroup (Fin n) = ⊥ :=
    alternatingGroup.eq_bot_of_card_le_two (by simpa using h)
  have hcard : Nat.card (alternatingGroup (Fin n)) = 1 := by
    rw [heq, Subgroup.card_bot]
  have hnon : 1 < Nat.card (alternatingGroup (Fin n)) := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  omega

theorem simpleIffDegree (n : ℕ) :
    IsSimpleGroup (alternatingGroup (Fin n)) ↔ n = 3 ∨ 5 ≤ n := by
  constructor
  · intro hs
    by_cases h : 5 ≤ n
    · exact Or.inr h
    · have hsmall : n ≤ 2 ∨ n = 3 ∨ n = 4 := by omega
      rcases hsmall with hsmall | rfl | rfl
      · exact False.elim (notSimpleThroughTwo hsmall hs)
      · exact Or.inl rfl
      · exact False.elim (notSimpleAtFour hs)
  · rintro (rfl | h)
    · exact simpleAtThree
    · exact simpleFromFive h

end Arche.Lessons.Permutations.AlternatingSimple
