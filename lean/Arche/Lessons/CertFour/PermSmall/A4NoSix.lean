import Mathlib
import Arche.Lessons.CertFour.PermSmall.Shared
import Arche.Lessons.Cosets.Statements.ProductFormula
import Arche.Lessons.Foundations.MixedSheet

/-! Four proofs that `A₄` has no subgroup of order `6`. -/

set_option autoImplicit false

namespace Arche.Lessons.CertFour.PermSmall.A4NoSix

open Equiv Equiv.Perm Shared
open scoped Pointwise

/-- The claim: `A₄` has order `12`, no subgroup of order `6`, equivalently none of index `2`, and
the converse of Lagrange's theorem is false. -/
def Claim : Prop :=
  Nat.card (A 4) = 12 ∧ (∀ H : Subgroup (A 4), Nat.card H ≠ 6) ∧
  (∀ H : Subgroup (A 4), Nat.card H = 6 ↔ H.index = 2) ∧ (∀ H : Subgroup (A 4), H.index ≠ 2) ∧
  ¬ ∀ (G : Type) [Group G] [Finite G] (d : ℕ), d ∣ Nat.card G → ∃ H : Subgroup G, Nat.card H = d

theorem six_iff (H : Subgroup (A 4)) : Nat.card H = 6 ↔ H.index = 2 := by
  have := H.index_mul_card
  rw [card_A4] at this
  constructor <;> intro h <;> rw [h] at this <;> omega

/-- The remaining sentences of the claim follow from the one about order `6`. -/
theorem claim_of (h : ∀ H : Subgroup (A 4), Nat.card H ≠ 6) : Claim := by
  refine ⟨card_A4, h, six_iff, fun H q => h H ((six_iff H).mpr q), fun all => ?_⟩
  obtain ⟨H, hH⟩ := all (A 4) 6 (by rw [card_A4]; decide)
  exact h H hH

theorem normal_of_six {H : Subgroup (A 4)} (h : Nat.card H = 6) : H.Normal :=
  Subgroup.normal_of_index_eq_two ((six_iff H).mp h)

/-- Certifies `grp.permutations.a4-no-subgroup-of-order-6.proof-index-two-contains-every-square`. -/
theorem bySquares : Claim := by
  refine claim_of fun H h => ?_
  have hN := normal_of_six h
  have square (g : A 4) : g ^ 2 ∈ H := by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, ← (six_iff H).mp h, Subgroup.index]
    exact pow_card_eq_one'
  -- `(a b c) = (a c b)²`, where `(a c b) = (a b c)⁻¹`
  have root (c : A 4) (hc : typeA c = {3}) : c ∈ H := by
    have o : c ^ 3 = 1 := by
      apply Subtype.ext
      have := IsThreeCycle.orderOf (g := c.1) hc
      exact this ▸ pow_orderOf_eq_one c.1
    have : c = (c⁻¹) ^ 2 := by
      rw [inv_pow, eq_inv_iff_mul_eq_one, ← pow_succ', o]
    exact this ▸ square c⁻¹
  -- eight `3`-cycles and `e`
  have eight : (Finset.univ.filter fun c : A 4 => typeA c = {3}).card = 8 := by
    have := AlternatingGroup.card_of_cycleType_singleton (α := Fin 4) (n := 3) (by omega) (by simp)
    exact this.trans (by decide)
  have nine : (insert 1 (Finset.univ.filter fun c : A 4 => typeA c = {3})).card = 9 := by
    rw [Finset.card_insert_of_notMem (by simp [typeA]), eight]
  have sub : ((insert 1 (Finset.univ.filter fun c : A 4 => typeA c = {3}) : Finset (A 4)) :
      Set (A 4)) ⊆ H := by
    intro x hx
    simp only [Finset.coe_insert, Finset.coe_filter, Finset.mem_univ, true_and,
      Set.mem_insert_iff, Set.mem_ofPred_eq] at hx
    rcases hx with rfl | hx
    · exact H.one_mem
    · exact root x hx
  have := Set.ncard_le_ncard sub
  rw [Set.ncard_coe_finset, nine] at this
  change 9 ≤ Nat.card H at this
  omega

/-- Certifies `grp.permutations.a4-no-subgroup-of-order-6.proof-add-up-class-sizes`. -/
theorem byClassSizes : Claim := by
  classical
  refine claim_of fun H h => ?_
  have hN := normal_of_six h
  obtain ⟨L, f, -, -, sum⟩ := normal_sum (τ := (typeA : A 4 → Multiset ℕ))
    (T := [({2, 2}, 3), ({3}, 4), ({3}, 4)]) (by simpa [typeA] using tableA4)
    (by simp [typeA])
  have := sum H
  obtain ⟨C1, L1, h1, f1, rfl⟩ := List.forall₂_cons_right_iff.mp f
  obtain ⟨C2, L2, h2, f2, rfl⟩ := List.forall₂_cons_right_iff.mp f1
  obtain ⟨C3, L3, h3, f3, rfl⟩ := List.forall₂_cons_right_iff.mp f2
  obtain rfl := List.forall₂_nil_right_iff.mp f3
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h1.2, h2.2, h3.2, h] at this
  split_ifs at this <;> omega

/-- `(1 2 3)` moves each of `d₁, d₂, d₃` to another one. -/
def c123 : A 4 := ⟨swap 0 1 * swap 1 2, by rw [mem_alternatingGroup]; decide⟩

theorem moves (d : A 4) (h : d ∈ VA) (h1 : d ≠ 1) : c123 * d * c123⁻¹ ≠ d := by
  revert d
  decide +kernel

theorem VA_normal : VA.Normal :=
  ⟨by decide +kernel⟩

/-- Certifies `grp.permutations.a4-no-subgroup-of-order-6.proof-intersect-with-the-klein-four-group`.
-/
theorem byKleinFour : Claim := by
  refine claim_of fun H h => ?_
  have hN := normal_of_six h
  have hV := VA_normal
  -- `HV` is a subgroup, so it has at most twelve elements
  have le : ((H : Set (A 4)) * (VA : Set (A 4))).ncard ≤ 12 := by
    rw [← Subgroup.mul_normal]
    exact (Subgroup.card_le_card_group (H ⊔ VA)).trans card_A4.le
  have formula :=
    ((Cosets.Statements.ProductFormula.productFormula H VA).2.2.2 inferInstance inferInstance).1
  rw [formula, h, card_VA] at le
  have d1 : Nat.card (H ⊓ VA : Subgroup (A 4)) ∣ 6 := by
    rw [← h]; exact Subgroup.card_dvd_of_le inf_le_left
  have d2 : Nat.card (H ⊓ VA : Subgroup (A 4)) ∣ 4 := 
    (Subgroup.card_dvd_of_le inf_le_right).trans card_VA.dvd
  have d : Nat.card (H ⊓ VA : Subgroup (A 4)) ∣ 2 := by
    simpa using Nat.dvd_gcd d1 d2
  have two : Nat.card (H ⊓ VA : Subgroup (A 4)) = 2 := by
    rcases (Nat.dvd_prime Nat.prime_two).mp d with q | q
    · rw [q] at le; omega
    · exact q
  -- so it is `{e, d}`, and it is normal
  obtain ⟨d, hd, d1, fixed⟩ := fixed_of_two (N := H ⊓ VA) inferInstance two
  exact moves d hd.2 d1 (fixed c123)

/-- The elements of `A₄`: `e`, the three `dᵢ` and `3`-cycles. -/
theorem orders (g : A 4) : g ∈ VA ∨ orderOf g = 3 := by
  have t : g ∈ VA ∨ typeA g = {3} := by revert g; decide +kernel
  refine t.imp_right fun h => ?_
  rw [← Subgroup.orderOf_coe, ← lcm_cycleType]
  change (typeA g).lcm = 3
  rw [h]; rfl

theorem VA_square {g : A 4} (h : g ∈ VA) : g ^ 2 = 1 := by revert g; decide +kernel

theorem VA_comm {g k : A 4} (h : g ∈ VA) (h' : k ∈ VA) : g * k = k * g := by
  revert g k; decide +kernel

/-- Certifies `grp.permutations.a4-no-subgroup-of-order-6.proof-neither-group-of-order-6-fits`. -/
theorem byGroupsOfOrderSix : Claim := by
  refine claim_of fun H h => ?_
  rcases Foundations.MixedSheet.exerciseGroupsOfOrderSix h with cyc | ⟨⟨e⟩⟩
  · obtain ⟨g, hg⟩ := cyc.exists_ofOrder_eq_natCard
    rw [h, ← Subgroup.orderOf_coe] at hg
    rcases orders g.1 with q | q
    · have := orderOf_dvd_of_pow_eq_one (VA_square q)
      rw [hg] at this
      revert this; decide
    · omega
  · -- the images of `(1 2)` and `(1 3)` have order `2` and do not commute
    have inV (s : Perm (Fin 3)) (hs : orderOf s = 2) : (e.symm s).1 ∈ VA := by
      refine (orders _).resolve_right fun q => ?_
      rw [Subgroup.orderOf_coe, MulEquiv.orderOf_eq, hs] at q
      omega
    have a := inV (swap 0 1) (orderOf_eq_prime (by decide) (by decide))
    have b := inV (swap 0 2) (orderOf_eq_prime (by decide) (by decide))
    have comm : e.symm (swap 0 1) * e.symm (swap 0 2) = e.symm (swap 0 2) * e.symm (swap 0 1) :=
      Subtype.ext (VA_comm a b)
    rw [← map_mul, ← map_mul] at comm
    exact absurd (e.symm.injective comm) (by decide)

end Arche.Lessons.CertFour.PermSmall.A4NoSix
