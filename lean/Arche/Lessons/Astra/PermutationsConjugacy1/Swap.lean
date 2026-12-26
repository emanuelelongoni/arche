import Mathlib


namespace Arche.Lessons.Astra.PermutationsConjugacy1.Swap

open Equiv
theorem certificate (n : ℕ) :
    (3 ≤ n → Subgroup.center (Perm (Fin n)) = ⊥) ∧
    (n ≤ 2 → (∀ a b : Perm (Fin n), a * b = b * a) ∧
      Subgroup.center (Perm (Fin n)) = ⊤) := by
  constructor
  · intro hn
    apply bot_unique
    intro p hp
    apply Subgroup.mem_bot.mpr
    ext a : 1
    change p a = a
    by_contra ha
    obtain ⟨c, _, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := ({a,p a} : Finset (Fin n))) (t := Finset.univ) (by
        rw [Finset.card_univ, Fintype.card_fin]
        exact lt_of_le_of_lt (Finset.card_insert_le _ _) (by simp; omega))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
    let r := swap (p a) c
    have e : (r * p * r⁻¹) a = p a := by
      rw [Subgroup.mem_center_iff.mp hp r, mul_assoc, mul_inv_cancel, mul_one]
    change r (p (r.symm a)) = p a at e
    unfold r at e
    rw [symm_swap, swap_apply_of_ne_of_ne (Ne.symm ha) (Ne.symm hc.1), swap_apply_left] at e
    exact hc.2 e
  · intro hn
    have small : Nat.card (Perm (Fin n)) ≤ 2 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
      exact (Nat.factorial_le hn).trans (by decide)
    have comm (a b : Perm (Fin n)) : a * b = b * a := by
      by_cases ha : a = 1
      · simp [ha]
      by_cases hb : b = 1
      · simp [hb]
      by_cases hab : a = b
      · rw [hab]
      exfalso
      apply (not_lt_of_ge small)
      rw [← Set.ncard_univ, Set.two_lt_ncard_iff]
      exact ⟨a,b,1,Set.mem_univ _,Set.mem_univ _,Set.mem_univ _,hab,ha,hb⟩
    exact ⟨comm, top_unique fun p _ => Subgroup.mem_center_iff.mpr fun q => comm q p⟩

end Arche.Lessons.Astra.PermutationsConjugacy1.Swap
