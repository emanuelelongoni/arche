import Mathlib

namespace Arche.Lessons.Astra.PermutationsAlternatingGroup1.IndexTwo
open Equiv Equiv.Perm

lemma no_two {n : ℕ} (K : Subgroup (alternatingGroup (Fin n))) : K.index ≠ 2 := by
  intro hi
  by_cases small : n ≤ 2
  · have h : alternatingGroup (Fin n) = ⊥ :=
      alternatingGroup.eq_bot_of_card_le_two (by simpa)
    have card := K.index_mul_card
    rw [hi, show Nat.card (alternatingGroup (Fin n)) = 1 by rw [h]; simp] at card
    omega
  let : K.Normal := Subgroup.normal_of_index_eq_two hi
  have squares (g : alternatingGroup (Fin n)) : g ^ 2 ∈ K := by
    rw [← hi]
    exact K.pow_index_mem g
  have all : ⊤ ≤ K := by
    rw [← alternatingGroup.closure_isThreeCycles_eq_top, Subgroup.closure_le]
    intro g hg
    change IsThreeCycle (g : Perm (Fin n)) at hg
    have cube : g ^ 3 = 1 := by
      apply Subtype.ext
      rw [Subgroup.coe_pow, Subgroup.coe_one, ← hg.orderOf]
      exact pow_orderOf_eq_one _
    have inv : (g⁻¹)^2 = g := by
      rw [inv_pow, inv_eq_iff_mul_eq_one]
      exact (pow_succ g 2).symm.trans cube
    exact inv ▸ squares g⁻¹
  rw [top_unique all, Subgroup.index_top] at hi
  contradiction

theorem certificate :
    (∀ n : ℕ, ∀ K : Subgroup (alternatingGroup (Fin n)), K.index ≠ 2) ∧
    Nat.card (alternatingGroup (Fin 4)) = 12 ∧
    ∀ K : Subgroup (alternatingGroup (Fin 4)), Nat.card K ≠ 6 := by
  have h : Nat.card (alternatingGroup (Fin 4)) = 12 := by
    rw [nat_card_alternatingGroup, Nat.card_fin]
    decide
  refine ⟨fun _ => no_two, h, fun K eq => no_two K ?_⟩
  have card := K.index_mul_card
  rw [eq,h] at card
  omega

end Arche.Lessons.Astra.PermutationsAlternatingGroup1.IndexTwo
