import Mathlib

namespace Arche.Lessons.Astra.PermutationsAlternatingGroup1.Pair
open Equiv Equiv.Perm Subgroup
variable {n : ℕ}

private def generated (n : ℕ) := closure {g : Perm (Fin n) | IsThreeCycle g}

private lemma sharing {a b c : Fin n} (ab : a ≠ b) (ac : a ≠ c) :
    swap a b * swap a c ∈ generated n := by
  by_cases bc : b = c
  · subst c
    simp
  exact subset_closure (isThreeCycle_swap_mul_swap_same ab ac bc)

private lemma pair {s t : Perm (Fin n)} (hs : s.IsSwap) (ht : t.IsSwap) :
    s * t ∈ generated n := by
  obtain ⟨a,b,ab,rfl⟩ := hs
  obtain ⟨c,d,cd,rfl⟩ := ht
  by_cases ac : a = c
  · subst c; exact sharing ab cd
  by_cases ad : a = d
  · subst d; rw [swap_comm c a]; exact sharing ab cd.symm
  by_cases bc : b = c
  · subst c; rw [swap_comm a b]; exact sharing ab.symm cd
  by_cases bd : b = d
  · subst d; rw [swap_comm a b, swap_comm c b]; exact sharing ab.symm cd.symm
  -- Disjoint: (a c b)(a c d).
  have split : swap a b * swap c d = (swap a b * swap a c) * (swap c a * swap c d) := by
    simp [swap_comm c a, mul_assoc]
  rw [split]
  exact (generated n).mul_mem (sharing ab ac) (sharing (Ne.symm ac) cd)

private lemma pairs (L : List (Perm (Fin n))) (hs : ∀ s ∈ L, IsSwap s) (he : Even L.length) :
    L.prod ∈ generated n := by
  match L with
  | [] => exact (generated n).one_mem
  | [s] => simp at he
  | s :: t :: tail =>
    rw [List.prod_cons, List.prod_cons, ← mul_assoc]
    refine (generated n).mul_mem (pair (hs s (by simp)) (hs t (by simp))) ?_
    exact pairs tail (fun u hu => hs u (by simp [hu])) (by simpa [Nat.even_add_one] using he)

theorem pairing (n : ℕ) :
    closure {g : Perm (Fin n) | IsThreeCycle g} = alternatingGroup (Fin n) := by
  apply le_antisymm
  · rw [Subgroup.closure_le]
    exact fun _ hg => IsThreeCycle.mem_alternatingGroup hg
  intro g hg
  obtain ⟨L,e,hs⟩ := swapFactors g
  rw [← e] at hg ⊢
  have even : Even L.length := by
    rw [mem_alternatingGroup, sign_prod_list_swap hs, neg_one_pow_eq_one_iff_even] at hg
    · exact hg
    · decide
  exact pairs L hs even

end Arche.Lessons.Astra.PermutationsAlternatingGroup1.Pair
