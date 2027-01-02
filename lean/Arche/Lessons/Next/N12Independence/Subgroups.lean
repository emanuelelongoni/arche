import Arche.Lessons.Next.N12Independence.FiniteShared
import Arche.Lessons.Cosets.Statements.ProductFormula
import Arche.Lessons.Cosets.Statements.IndexMultiplicative

/-! When two subgroups of a finite group are independent events. -/

noncomputable section
namespace Arche.Lessons.Next.N12Independence.Subgroups
open Finset Arche.Lessons.FiniteChance.Space Arche.Lessons.Next.N12Independence.FiniteShared
open scoped Classical Pointwise

variable {G : Type} [Group G] [Fintype G] (H K : Subgroup G)

/-- The product formula, without a quotient. -/
lemma product_count :
    ((H : Set G) * (K : Set G)).ncard * Nat.card (H ⊓ K : Subgroup G) =
      Nat.card H * Nat.card K := by
  rw [((Cosets.Statements.ProductFormula.productFormula H K).2.2.2 inferInstance inferInstance).1]
  exact Nat.div_mul_cancel ((Subgroup.card_dvd_of_le inf_le_left).mul_right _)

/-- Independence as an equation between the sizes of the subgroups. -/
lemma equation : IndepEvents (uniform G) (· ∈ H) (· ∈ K) ↔
    Nat.card G * Nat.card (H ⊓ K : Subgroup G) = Nat.card H * Nat.card K := by
  have size (L : Subgroup G) : #{g | g ∈ L} = Nat.card L := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [indep_uniform, ← size H, ← size K, ← size (H ⊓ K), Nat.card_eq_fintype_card]
  simp only [Subgroup.mem_inf]

/-- Step 1. The events are independent if and only if `HK = G`. -/
theorem fills : IndepEvents (uniform G) (· ∈ H) (· ∈ K) ↔
    (H : Set G) * (K : Set G) = Set.univ := by
  rw [equation, ← product_count]
  -- a subset of `G` is equal to `G` exactly if it has as many elements
  rw [Nat.mul_left_inj Nat.card_pos.ne', ← Set.ncard_univ]
  constructor
  · intro h
    exact Set.eq_of_subset_of_ncard_le (Set.subset_univ _) h.le
  · intro h
    rw [h]

/-- Step 2. Indices without a common divisor. -/
theorem coprime_indices (h : Nat.Coprime H.index K.index) :
    IndepEvents (uniform G) (· ∈ H) (· ∈ K) := by
  -- the index of the intersection is a multiple of both indices, and so of their product
  have multiple (L : Subgroup G) (le : H ⊓ K ≤ L) : L.index ∣ (H ⊓ K).index :=
    ⟨_, ((Cosets.Statements.IndexMultiplicative.indexMultiplicative L (H ⊓ K) le).2.2.1
      inferInstance).2.2.2⟩
  have pos : 0 < (H ⊓ K).index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  have le : H.index * K.index ≤ (H ⊓ K).index :=
    Nat.le_of_dvd pos (h.mul_dvd_of_dvd_of_dvd (multiple H inf_le_left) (multiple K inf_le_right))
  -- so the chance of both is at most the product of the chances
  have small : Nat.card G * Nat.card (H ⊓ K : Subgroup G) ≤ Nat.card H * Nat.card K := by
    have a := H.card_mul_index
    have b := K.card_mul_index
    have c := (H ⊓ K).card_mul_index
    have ab : 0 < H.index * K.index := Nat.mul_pos
      (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite)
      (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite)
    refine Nat.le_of_mul_le_mul_right ?_ ab
    calc Nat.card G * Nat.card (H ⊓ K : Subgroup G) * (H.index * K.index)
        ≤ Nat.card G * Nat.card (H ⊓ K : Subgroup G) * (H ⊓ K).index := Nat.mul_le_mul_left _ le
      _ = Nat.card G * Nat.card G := by rw [mul_assoc, c]
      _ = (Nat.card H * H.index) * (Nat.card K * K.index) := by rw [a, b]
      _ = Nat.card H * Nat.card K * (H.index * K.index) := by ring
  -- which means `|HK| ≥ |G|`
  rw [← product_count] at small
  have big := Nat.le_of_mul_le_mul_right small Nat.card_pos
  rw [← Set.ncard_univ] at big
  exact (fills H K).mpr (Set.eq_of_subset_of_ncard_le (Set.subset_univ _) big)

/-- prob.independence.subgroups.proof. Parts (a) and (b). -/
theorem subgroups :
    (IndepEvents (uniform G) (· ∈ H) (· ∈ K) ↔ (H : Set G) * (K : Set G) = Set.univ) ∧
    (Nat.Coprime H.index K.index → IndepEvents (uniform G) (· ∈ H) (· ∈ K)) :=
  ⟨fills H K, coprime_indices H K⟩

end Arche.Lessons.Next.N12Independence.Subgroups
