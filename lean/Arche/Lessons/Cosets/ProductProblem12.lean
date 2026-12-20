import Arche.Lessons.Cosets.SubgroupProducts

set_option autoImplicit false

namespace Arche.Lessons.Cosets.ProductProblem12

/-!
Certificate for `x.grp.cosets.product-of-subgroups.12.solution`.

Parts (a) and (b) bound `|H ∩ K|` below by the intersection lower bound (the product formula
with `|HK| ≤ |G|`) and above by Lagrange divisibility of `gcd(|H|, |K|)`, then read `|HK| = |G|`
off the product formula. In `S₄` the intersection `H ∩ A₄` has order 4, so its elements are
even permutations whose fourth power is trivial, and a finite check shows these are the four
elements of `V₄`. The existence remark is certified with `Multiplicative (ZMod 36)` and a
Sylow 2-subgroup of `S₄`.
-/

open Arche.Lessons.Cosets.SubgroupProducts
open scoped Pointwise

/-- Part (a): in a group of order 36, subgroups of orders 12 and 18 meet in a subgroup of
order 6, and their product is the whole group. -/
theorem partA (G : Type) [Group G] [Finite G] (H K : Subgroup G)
    (hg : Nat.card G = 36) (hh : Nat.card H = 12) (hk : Nat.card K = 18) :
    Nat.card (H ⊓ K : Subgroup G) = 6 ∧ (H : Set G) * (K : Set G) = Set.univ :=
  exercise12Order36 H K hg hh hk

/-- Part (b): in a group of order 24, subgroups of orders 8 and 12 meet in a subgroup of
order 4, and their product is the whole group. -/
theorem partB (G : Type) [Group G] [Finite G] (H K : Subgroup G)
    (hg : Nat.card G = 24) (hh : Nat.card H = 8) (hk : Nat.card K = 12) :
    Nat.card (H ⊓ K : Subgroup G) = 4 ∧ (H : Set G) * (K : Set G) = Set.univ :=
  exercise12Order24 H K hg hh hk

/-- Part (b), the case `S₄`, `K = A₄`: for every subgroup `H` of order 8,
`H ∩ A₄ = V₄ = {e, (1 2)(3 4), (1 3)(2 4), (1 4)(2 3)}`. -/
theorem partBSymmetricFour (H : Subgroup (Equiv.Perm (Fin 4))) (hh : Nat.card H = 8) :
    ((H ⊓ alternatingGroup (Fin 4) : Subgroup (Equiv.Perm (Fin 4))) : Set (Equiv.Perm (Fin 4))) =
      {1, Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.swap 0 2 * Equiv.swap 1 3,
        Equiv.swap 0 3 * Equiv.swap 1 2} := by
  let A := alternatingGroup (Fin 4)
  let V : Finset (Equiv.Perm (Fin 4)) :=
    {1, Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.swap 0 2 * Equiv.swap 1 3,
      Equiv.swap 0 3 * Equiv.swap 1 2}
  have whole : Nat.card (Equiv.Perm (Fin 4)) = 24 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; decide
  have twelve : Nat.card A = 12 := by
    change Nat.card (alternatingGroup (Fin 4)) = 12
    rw [nat_card_alternatingGroup, Nat.card_eq_fintype_card, Fintype.card_fin]
    decide
  -- From part (b): `H ∩ A₄` has order 4.
  obtain ⟨four, _⟩ := partB _ H A whole hh twelve
  rw [show ({1, Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.swap 0 2 * Equiv.swap 1 3,
      Equiv.swap 0 3 * Equiv.swap 1 2} : Set (Equiv.Perm (Fin 4))) = (V : Set _) by simp [V]]
  apply Set.eq_of_subset_of_ncard_le (ht := Set.toFinite _)
  · -- Each element is even and its order divides 4 (so it is not a 3-cycle):
    -- the only such permutations are the four of `V₄`.
    intro x hx
    let y : ↥(H ⊓ A) := ⟨x, hx⟩
    have order := orderOf_dvd_natCard y
    rw [four, orderOf_dvd_iff_pow_eq_one] at order
    have power : x ^ 4 = 1 := congrArg Subtype.val order
    have sign := Equiv.Perm.mem_alternatingGroup.mp (show x ∈ A from hx.2)
    exact Finset.mem_coe.mpr
      ((by decide : ∀ s : Equiv.Perm (Fin 4), Equiv.Perm.sign s = 1 → s ^ 4 = 1 → s ∈ V)
        x sign power)
  · change (V : Set (Equiv.Perm (Fin 4))).ncard ≤ Nat.card (H ⊓ A : Subgroup (Equiv.Perm (Fin 4)))
    rw [Set.ncard_coe_finset, four]
    decide

/-- The existence remark: both situations occur. The cyclic group of order 36 has subgroups of
orders 12 and 18, and `S₄` has a subgroup of order 8. -/
theorem bothOccur :
    Nat.card (Multiplicative (ZMod 36)) = 36 ∧
      (∃ H K : Subgroup (Multiplicative (ZMod 36)), Nat.card H = 12 ∧ Nat.card K = 18) ∧
      ∃ H : Subgroup (Equiv.Perm (Fin 4)), Nat.card H = 8 := by
  obtain ⟨c, H, K, hH, hK⟩ := exercise12Cyclic36Exists
  refine ⟨c, ⟨AddSubgroup.toSubgroup H, AddSubgroup.toSubgroup K, hH, hK⟩,
    exercise12OrderEightSubgroupExists⟩

/-- Exercise 12, all parts together. -/
theorem solution :
    (∀ (G : Type) [Group G] [Finite G] (H K : Subgroup G),
      Nat.card G = 36 → Nat.card H = 12 → Nat.card K = 18 →
        Nat.card (H ⊓ K : Subgroup G) = 6 ∧ (H : Set G) * (K : Set G) = Set.univ) ∧
    (∀ (G : Type) [Group G] [Finite G] (H K : Subgroup G),
      Nat.card G = 24 → Nat.card H = 8 → Nat.card K = 12 →
        Nat.card (H ⊓ K : Subgroup G) = 4 ∧ (H : Set G) * (K : Set G) = Set.univ) ∧
    (∀ H : Subgroup (Equiv.Perm (Fin 4)), Nat.card H = 8 →
      ((H ⊓ alternatingGroup (Fin 4) : Subgroup (Equiv.Perm (Fin 4))) : Set (Equiv.Perm (Fin 4))) =
        {1, Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.swap 0 2 * Equiv.swap 1 3,
          Equiv.swap 0 3 * Equiv.swap 1 2}) ∧
    (Nat.card (Multiplicative (ZMod 36)) = 36 ∧
      (∃ H K : Subgroup (Multiplicative (ZMod 36)), Nat.card H = 12 ∧ Nat.card K = 18) ∧
      ∃ H : Subgroup (Equiv.Perm (Fin 4)), Nat.card H = 8) :=
  ⟨fun G _ _ H K => partA G H K, fun G _ _ H K => partB G H K, partBSymmetricFour, bothOccur⟩

end Arche.Lessons.Cosets.ProductProblem12
