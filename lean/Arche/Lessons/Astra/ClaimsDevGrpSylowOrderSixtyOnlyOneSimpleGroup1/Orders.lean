import Arche.Lessons.Astra.ClaimsDevGrpSylowOrderSixtyOnlyOneSimpleGroup1.Dihedral
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.GroupTheory.GroupAction.MultipleTransitivity

namespace Arche.Lessons.Astra.ClaimsDevGrpSylowOrderSixtyOnlyOneSimpleGroup1.Orders
open Subgroup MulAction
abbrev A := alternatingGroup (Fin 5)

theorem certificate (n : ℕ) :
    (∃ H : Subgroup A, Nat.card H = n) ↔
      n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 10 ∨ n = 12 ∨ n = 60 := by
  have c : Nat.card A = 60 := Arche.Drills.Items.BackInside.orders.2.2
  constructor
  · rintro ⟨H, rfl⟩
    by_cases h : H = ⊤
    · rw [h, card_top, c]; decide
    let : IsSimpleGroup A := alternatingGroup.isSimpleGroup (by simp)
    have core : H.normalCore = ⊥ := by
      apply (Subgroup.Normal.eq_bot_or_eq_top H.normalCore).resolve_right
      intro e
      exact h (top_unique (e ▸ H.normalCore_le))
    have bound := H.index_normalCore_le_factorial_index
    rw [core, index_bot, c] at bound
    have low : 5 ≤ H.index := by
      by_contra! lt
      generalize H.index = k at *
      interval_cases k <;> exact absurd bound (by decide)
    have prod := H.card_mul_index
    rw [c] at prod
    have max := Nat.mul_le_mul_left (Nat.card H) low
    have dvd : Nat.card H ∣ 60 := ⟨_, prod.symm⟩
    have lim : Nat.card H ≤ 12 := by omega
    generalize Nat.card H = k at *
    interval_cases k <;> omega
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨⊥, card_bot⟩
    · exact Sylow.exists_subgroup_card_pow_prime 2 (n := 1) (by rw [c]; decide)
    · exact Sylow.exists_subgroup_card_pow_prime 3 (n := 1) (by rw [c]; decide)
    · exact Sylow.exists_subgroup_card_pow_prime 2 (n := 2) (by rw [c]; decide)
    · have : Fact (Nat.Prime 5) := ⟨by decide⟩
      exact Sylow.exists_subgroup_card_pow_prime 5 (n := 1) (by rw [c]; decide)
    · exact Dihedral.six
    · exact Dihedral.ten
    · have := alternatingGroup.isPretransitive_of_three_le_card (Fin 5) (by simp)
      have i : (stabilizer A (0 : Fin 5)).index = 5 := by
        rw [index_stabilizer_of_transitive, Nat.card_fin]
      have m := (stabilizer A (0 : Fin 5)).card_mul_index
      rw [i, c] at m
      exact ⟨stabilizer A (0 : Fin 5), by omega⟩
    · exact ⟨⊤, card_top.trans c⟩

end Arche.Lessons.Astra.ClaimsDevGrpSylowOrderSixtyOnlyOneSimpleGroup1.Orders
