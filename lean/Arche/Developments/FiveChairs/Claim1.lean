import Mathlib.GroupTheory.Perm.Closure
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Cycle.Concrete

set_option autoImplicit false

namespace Arche.Developments.FiveChairs.Claim1

/-!
Certificate for the claim `m1` of `dev.grp.permutations.transposition-graph.five-chairs`, stated in
the opening and in the section "The four who sit opposite".

The points are written `0, 1, 2, ...` in place of `1, 2, 3, ...`.
-/

open Equiv Subgroup

/-- The set of the two pairs `{1, 3}` and `{2, 4}`, written with the points `0, 1, 2, 3`. -/
def pairs : Finset (Finset (Fin 4)) := {{0, 2}, {1, 3}}

/-- The permutation `σ` maps the set of the two pairs onto itself. -/
def KeepsPairs (σ : Perm (Fin 4)) : Prop := pairs.image (fun P => P.image σ) = pairs

instance : DecidablePred KeepsPairs := fun _ => inferInstanceAs (Decidable (_ = _))

/-- The cycle through all five points, as Mathlib's rotation. -/
theorem five_eq : (c[0, 1, 2, 3, 4] : Perm (Fin 5)) = finRotate 5 := by decide

/-- The exchange of the first two of five points and the cycle generate everything. -/
theorem closure_neighbours :
    closure ({swap 0 1, c[0, 1, 2, 3, 4]} : Set (Perm (Fin 5))) = ⊤ := by
  rw [five_eq, Set.pair_comm]
  exact Perm.closure_cycle_adjacent_swap isCycle_finRotate supportFinset_finRotate 0

/-- The exchange of the first and the third of five points and the cycle generate everything. -/
theorem closure_two_apart :
    closure ({swap 0 2, c[0, 1, 2, 3, 4]} : Set (Perm (Fin 5))) = ⊤ := by
  rw [five_eq, Set.pair_comm]
  exact Perm.closure_cycle_coprime_swap (n := 2) (by decide) isCycle_finRotate
    supportFinset_finRotate 0

/-- The products and inverses of permutations that keep the two pairs keep them too. -/
def pairGroup : Subgroup (Perm (Fin 4)) where
  carrier := {σ | KeepsPairs σ}
  one_mem' := by change KeepsPairs 1; decide
  mul_mem' := by
    have : ∀ σ τ, KeepsPairs σ → KeepsPairs τ → KeepsPairs (σ * τ) := by decide +kernel
    exact fun {σ τ} => this σ τ
  inv_mem' := by
    have : ∀ σ, KeepsPairs σ → KeepsPairs σ⁻¹ := by decide +kernel
    exact fun {σ} => this σ

/-- With four points the group consists of the permutations that keep the two pairs. -/
theorem mem_closure_iff (σ : Perm (Fin 4)) :
    σ ∈ closure ({swap 0 2, c[0, 1, 2, 3]} : Set (Perm (Fin 4))) ↔ KeepsPairs σ := by
  constructor
  · have h : closure ({swap 0 2, c[0, 1, 2, 3]} : Set (Perm (Fin 4))) ≤ pairGroup := by
      rw [closure_le]
      rintro τ (rfl | rfl)
      · change KeepsPairs _
        decide
      · change KeepsPairs _
        decide
    exact fun hσ => h hσ
  · have key : ∀ σ : Perm (Fin 4), KeepsPairs σ → ∃ i : Fin 4, ∃ j : Fin 2,
        σ = c[0, 1, 2, 3] ^ (i : ℕ) * swap 0 2 ^ (j : ℕ) := by decide +kernel
    intro hσ
    obtain ⟨i, j, rfl⟩ := key σ hσ
    exact mul_mem (pow_mem (subset_closure (by simp)) _) (pow_mem (subset_closure (by simp)) _)

/-- The claim `m1`. -/
theorem certificate :
    -- five points: `(1 2)` and `(1 2 3 4 5)` generate all permutations, and so do `(1 3)` and
    -- `(1 2 3 4 5)`; there are 120
    closure ({swap 0 1, c[0, 1, 2, 3, 4]} : Set (Perm (Fin 5))) = ⊤ ∧
    closure ({swap 0 2, c[0, 1, 2, 3, 4]} : Set (Perm (Fin 5))) = ⊤ ∧
    Nat.card (Perm (Fin 5)) = 120 ∧
    -- four points: `(1 3)` and `(1 2 3 4)` generate a group with 8 elements, the permutations that
    -- map the set of the pairs `{1, 3}` and `{2, 4}` onto itself
    Nat.card (closure ({swap 0 2, c[0, 1, 2, 3]} : Set (Perm (Fin 4)))) = 8 ∧
    ∀ σ : Perm (Fin 4),
      σ ∈ closure ({swap 0 2, c[0, 1, 2, 3]} : Set (Perm (Fin 4))) ↔ KeepsPairs σ := by
  refine ⟨closure_neighbours, closure_two_apart, ?_, ?_, mem_closure_iff⟩
  · rw [Nat.card_perm, Nat.card_fin]
    rfl
  · rw [Nat.card_congr (Equiv.subtypeEquivRight mem_closure_iff), Nat.card_eq_fintype_card]
    decide +kernel

end Arche.Developments.FiveChairs.Claim1
