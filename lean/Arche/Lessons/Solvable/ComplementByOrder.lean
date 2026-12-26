import Mathlib.GroupTheory.Complement
import Mathlib.Tactic

/-!
# Complements of a normal Hall subgroup, by their order

`grp.solvable.complement-of-normal-hall-subgroup-by-order`: a subgroup `H` is a complement of the
normal Hall subgroup `N` if and only if `|H| = [G : N]`.
-/

namespace Arche.Lessons.Solvable.ComplementByOrder

open Subgroup
open scoped Pointwise

variable {G : Type*} [Group G]

/-- `grp.products.complement`: `N H = G` and `N ∩ H = 1`. -/
def IsComplementOf (N H : Subgroup G) : Prop := (N : Set G) * (H : Set G) = Set.univ ∧ N ⊓ H = ⊥

/-- The product formula when the intersection is trivial: `|N H| = |N| |H|`. -/
theorem card_mul_of_inf_eq_bot {N H : Subgroup G} (h : N ⊓ H = ⊥) :
    Nat.card ((N : Set G) * (H : Set G) : Set G) = Nat.card N * Nat.card H := by
  let f : N × H → ((N : Set G) * (H : Set G) : Set G) :=
    fun x => ⟨x.1 * x.2, Set.mul_mem_mul x.1.2 x.2.2⟩
  have hf : Function.Bijective f := by
    constructor
    · intro x y e
      exact mul_injective_of_disjoint (disjoint_iff.2 h) (congrArg Subtype.val e)
    · rintro ⟨_, n, hn, k, hk, rfl⟩
      exact ⟨(⟨n, hn⟩, ⟨k, hk⟩), rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_prod]

/-- A complement has order `[G : N]`, for every normal subgroup `N` of a finite group. -/
theorem card_of_complement [Finite G] {N H : Subgroup G} (h : IsComplementOf N H) :
    Nat.card H = N.index := by
  have e := card_mul_of_inf_eq_bot h.2
  rw [h.1, Nat.card_congr (Equiv.Set.univ G), ← N.card_mul_index] at e
  exact (Nat.eq_of_mul_eq_mul_left Nat.card_pos e).symm

/-- `grp.solvable.complement-of-normal-hall-subgroup-by-order.proof-squeeze-the-intersection`. The
second clause is the remark that one direction needs no coprimality. -/
theorem complement_iff_card (G : Type*) [Group G] [Finite G] :
    (∀ N : Subgroup G, N.Normal → (Nat.card N).Coprime N.index →
      ∀ H : Subgroup G, IsComplementOf N H ↔ Nat.card H = N.index) ∧
    (∀ N : Subgroup G, N.Normal → ∀ H : Subgroup G, IsComplementOf N H → Nat.card H = N.index) := by
  refine ⟨fun N _ hc H => ⟨card_of_complement, fun hH => ?_⟩, fun N _ H => card_of_complement⟩
  -- Lagrange: `|N ∩ H|` divides `|N|` and `|H|`
  have h1 : Nat.card (N ⊓ H : Subgroup G) = 1 := Nat.eq_one_of_dvd_coprimes hc
    (card_dvd_of_le inf_le_left) (hH ▸ card_dvd_of_le inf_le_right)
  have h2 : N ⊓ H = ⊥ := card_eq_one.1 h1
  refine ⟨?_, h2⟩
  -- `|N H| = |N| |H| = |G|`
  have e := card_mul_of_inf_eq_bot h2
  rw [hH, N.card_mul_index] at e
  refine Set.eq_of_subset_of_ncard_le (Set.subset_univ _) ?_
  rw [Set.ncard_univ, ← Nat.card_coe_set_eq, e]

end Arche.Lessons.Solvable.ComplementByOrder
