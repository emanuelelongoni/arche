import Mathlib

namespace Arche.Lessons.Astra.PermutationsGrpPermutations1.Prime

open Equiv Equiv.Perm MulAction
open scoped Classical

section

theorem certificate {X : Type*} [Fintype X] (prime : (Fintype.card X).Prime)
    (H : Subgroup (Perm X)) (trans : ∀ x y : X, ∃ g ∈ H, g x = y)
    (swap : ∃ t ∈ H, IsSwap t) : H = ⊤ := by
  classical
  have : Fact (Fintype.card X).Prime := ⟨prime⟩
  let x := Classical.choice (Fintype.card_pos_iff.mp prime.pos)
  have full : orbit H x = Set.univ := by
    apply Set.eq_univ_iff_forall.mpr
    intro y
    obtain ⟨g,hg,e⟩ := trans x y
    exact ⟨⟨g,hg⟩,e⟩
  have div : Fintype.card X ∣ Nat.card H := by
    have eq := Nat.card_congr (orbitProdStabilizerEquivGroup H x)
    rw [Nat.card_prod,full,Nat.card_coe_set_eq,Set.ncard_univ,Nat.card_eq_fintype_card] at eq
    exact ⟨_,eq.symm⟩
  obtain ⟨s,hs⟩ := exists_prime_orderOf_dvd_card' (G := H) (Fintype.card X) div
  have order : orderOf s.val = Fintype.card X := (Subgroup.orderOf_coe s).trans hs
  have cycle := isCycle_of_prime_order'' prime order
  have supp : s.val.supportFinset = Finset.univ :=
    Finset.eq_univ_of_card _ (cycle.orderOf.symm.trans order)
  obtain ⟨t,ht,ht'⟩ := swap
  apply top_unique
  rw [← closure_prime_cycle_swap prime cycle supp ht',Subgroup.closure_le]
  exact Set.insert_subset s.property (Set.singleton_subset_iff.mpr ht)


end
end Arche.Lessons.Astra.PermutationsGrpPermutations1.Prime
