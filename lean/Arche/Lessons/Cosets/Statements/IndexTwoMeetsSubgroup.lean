import Mathlib

namespace Arche.Lessons.Cosets.Statements.IndexTwoMeetsSubgroup

open Subgroup MulOpposite
open scoped Pointwise

variable {G : Type*} [Group G]

private theorem twoPointExhaustion {X : Type*} [Finite X] (two : Nat.card X = 2)
    {a b : X} (different : a ≠ b) (x : X) : x = a ∨ x = b := by
  classical
  let : Fintype X := Fintype.ofFinite _
  have full : ({a,b} : Finset X) = Finset.univ := by
    apply Finset.eq_univ_of_card
    simp [different, ← Nat.card_eq_fintype_card, two]
  have m : x ∈ ({a,b} : Finset X) := full.symm ▸ Finset.mem_univ _
  simpa only [Finset.mem_insert, Finset.mem_singleton] using m

private theorem indexTwoLeftExhaustion (H : Subgroup G) (idx : H.index = 2) {a : G}
    (outside : a ∉ H) (x : G ⧸ H) : x = ((1 : G) : G ⧸ H) ∨ x = (a : G ⧸ H) := by
  let : Finite (G ⧸ H) := index_ne_zero_iff_finite.mp (by rw [idx]; decide)
  have ne : ((1 : G) : G ⧸ H) ≠ (a : G ⧸ H) := fun eq => outside (by simpa using QuotientGroup.eq.mp eq)
  exact twoPointExhaustion (H.index_eq_card.symm.trans idx) ne x

private theorem indexTwoLeftCosetIsComplement (H : Subgroup G) (idx : H.index = 2) {a : G}
    (outside : a ∉ H) : a • (H : Set G) = (H : Set G)ᶜ := by
  ext x
  change x ∈ a • (H : Set G) ↔ x ∉ H
  constructor
  · intro hm hx
    have ax := (mem_leftCoset_iff a).mp hm
    exact outside (by simpa [mul_assoc] using H.mul_mem hx (H.inv_mem ax))
  · intro hx
    rcases indexTwoLeftExhaustion H idx outside (x : G ⧸ H) with equal | equal
    · exact (hx (by simpa using QuotientGroup.eq.mp equal.symm)).elim
    · exact (mem_leftCoset_iff a).mpr (QuotientGroup.eq.mp equal.symm)

private theorem indexTwoRightCosetIsComplement (H : Subgroup G) (idx : H.index = 2) {a : G}
    (outside : a ∉ H) : op a • (H : Set G) = (H : Set G)ᶜ := by
  let : Finite (G ⧸ H) := index_ne_zero_iff_finite.mp (by rw [idx]; decide)
  let right := Quotient (QuotientGroup.rightRel H)
  let e := QuotientGroup.quotientRightRelEquivQuotientLeftRel H
  let : Finite right := Finite.of_injective _ e.injective
  have two : Nat.card right = 2 := (Nat.card_congr e).trans idx
  have distinct : (⟦(1 : G)⟧ : right) ≠ ⟦a⟧ := fun eq => outside (by
    simpa using (QuotientGroup.rightRel_apply (s := H)).mp (Quotient.exact eq))
  ext x
  change x ∈ op a • (H : Set G) ↔ x ∉ H
  constructor
  · intro hm hx
    have ax := (mem_rightCoset_iff a).mp hm
    have tmp := H.mul_mem (H.inv_mem ax) hx
    have eq : (x * a⁻¹)⁻¹ * x = a := by group
    exact outside (eq ▸ tmp)
  · intro hx
    rcases twoPointExhaustion two distinct (⟦x⟧ : right) with equal | equal
    · exact (hx (by simpa using (QuotientGroup.rightRel_apply (s := H)).mp (Quotient.exact equal.symm))).elim
    · exact (mem_rightCoset_iff a).mpr
        ((QuotientGroup.rightRel_apply (s := H)).mp (Quotient.exact equal.symm))

private theorem productWithIndexTwoOutside (H K : Subgroup G) (idx : H.index = 2)
    {k : G} (mem : k ∈ K) (outside : k ∉ H) :
    (K : Set G) * (H : Set G) = Set.univ ∧ (H : Set G) * (K : Set G) = Set.univ := by
  constructor
  · apply Set.eq_univ_of_forall
    intro g
    by_cases inside : g ∈ H
    · exact Set.mem_mul.mpr ⟨1, K.one_mem, g, inside, one_mul _⟩
    · have h : g ∈ k • (H : Set G) := (indexTwoLeftCosetIsComplement H idx outside).symm ▸ inside
      obtain ⟨x, hx, e⟩ := Set.mem_smul_set.mp h
      exact Set.mem_mul.mpr ⟨k, mem, x, hx, e⟩
  · apply Set.eq_univ_of_forall
    intro g
    by_cases inside : g ∈ H
    · exact Set.mem_mul.mpr ⟨g, inside, 1, K.one_mem, mul_one _⟩
    · have h : g ∈ op k • (H : Set G) := (indexTwoRightCosetIsComplement H idx outside).symm ▸ inside
      obtain ⟨x, hx, e⟩ := Set.mem_smul_set.mp h
      exact Set.mem_mul.mpr ⟨x, hx, k, mem, e⟩

private theorem cutIndex (H K : Subgroup G) (idx : H.index = 2) :
    H.relIndex K = 2 ↔ ¬ K ≤ H := by
  let : H.Normal := normal_of_index_eq_two idx
  have dvd := relIndex_dvd_index_of_normal (H := H) (K := K)
  rw [idx] at dvd
  rcases (Nat.dvd_prime Nat.prime_two).mp dvd with one | two
  · simp [one, relIndex_eq_one.mp one]
  · have hn : ¬ K ≤ H := fun h => by have := relIndex_eq_one.mpr h; omega
    simp [two, hn]

private theorem halfSize (H K : Subgroup G) (two : H.relIndex K = 2) :
    Nat.card (K ⊓ H : Subgroup G) * 2 = Nat.card K := by
  simpa [two, inf_comm, mul_comm] using (relIndex_mul_card (H := H) (K := K))

/-- Source: grp.cosets.index-two-meets-subgroup. -/
theorem indexTwoMeetsSubgroup (H K : Subgroup G) (idx : H.index = 2) :
    (H.relIndex K = 2 ↔ ¬ K ≤ H) ∧
    (H.relIndex K = 2 →
      (H.subgroupOf K).Normal ∧ (K : Set G) * (H : Set G) = Set.univ ∧
      (H : Set G) * (K : Set G) = Set.univ ∧
      (∀ k : K, k.val ∉ H → k • (H.subgroupOf K : Set K) = (H.subgroupOf K : Set K)ᶜ) ∧
      (∀ [Finite K], Nat.card (K ⊓ H : Subgroup G) * 2 = Nat.card K)) := by
  refine ⟨cutIndex H K idx, fun two => ?_⟩
  obtain ⟨k, hk, hn⟩ := not_le_iff_exists_mem_notMem.mp ((cutIndex H K idx).mp two)
  have products := productWithIndexTwoOutside H K idx hk hn
  exact ⟨normal_of_index_eq_two two, products.1, products.2,
    fun k hk => indexTwoLeftCosetIsComplement (H.subgroupOf K) two hk,
    (fun [Finite K] => halfSize H K two)⟩

end Arche.Lessons.Cosets.Statements.IndexTwoMeetsSubgroup
