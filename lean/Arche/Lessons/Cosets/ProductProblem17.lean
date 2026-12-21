import Arche.Lessons.Cosets.SubgroupProducts

set_option autoImplicit false

open scoped Pointwise

namespace Arche.Lessons.Cosets.ProductProblem17

open Arche.Lessons.Cosets.SubgroupProducts

/-!
Certificate for `x.grp.cosets.product-of-subgroups.17.solution`.

Step 1 (tower law) gives `H.index * K.index ∣ (H ⊓ K).index`; step 2 (product formula and
`|HK| ≤ |G|`) gives `(H ⊓ K).index ≤ H.index * K.index`; step 3 combines them. The final
statement is the existing `exerciseProductCoprimeFiniteIndices`, which follows the same route.
-/

/-- Step 1: by the tower law for `H ⊓ K ≤ H ≤ G` and `H ⊓ K ≤ K ≤ G`, both indices divide
`[G : H ∩ K]`, so for coprime indices their product does too. -/
theorem step1_lower_bound {G : Type} [Group G] [Finite G] (H K : Subgroup G)
    (coprime : Nat.Coprime H.index K.index) :
    H.index * K.index ∣ (H ⊓ K).index := by
  have towerH := Subgroup.relIndex_mul_index (inf_le_left : H ⊓ K ≤ H)
  have towerK := Subgroup.relIndex_mul_index (inf_le_right : H ⊓ K ≤ K)
  have dh : H.index ∣ (H ⊓ K).index := ⟨(H ⊓ K).relIndex H, by rw [mul_comm]; exact towerH.symm⟩
  have dk : K.index ∣ (H ⊓ K).index := ⟨(H ⊓ K).relIndex K, by rw [mul_comm]; exact towerK.symm⟩
  exact coprime.mul_dvd_of_dvd_of_dvd dh dk

/-- Step 2: the product formula `|HK| · |H ∩ K| = |H| · |K|` and `|HK| ≤ |G|` give
`[G : H ∩ K] ≤ [G : H] · [G : K]`. -/
theorem step2_upper_bound {G : Type} [Group G] [Finite G] (H K : Subgroup G) :
    (H ⊓ K).index ≤ H.index * K.index := by
  let P := (H : Set G) * (K : Set G)
  have hp : P.ncard * Nat.card (H ⊓ K : Subgroup G) = Nat.card H * Nat.card K :=
    (productCountByMultiplicationFibres H K).1.symm
  have sizeBound : P.ncard ≤ Nat.card G := by simpa using Set.ncard_le_ncard (Set.subset_univ P)
  have hOrder := H.card_mul_index
  have kOrder := K.card_mul_index
  have iOrder := (H ⊓ K).card_mul_index
  have relation : P.ncard * (H.index * K.index) = (H ⊓ K).index * Nat.card G := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := ↥(H ⊓ K)))
    calc
      _ = (P.ncard * Nat.card (H ⊓ K : Subgroup G)) * (H.index * K.index) := by ac_rfl
      _ = (Nat.card H * H.index) * (Nat.card K * K.index) := by rw [hp]; ac_rfl
      _ = Nat.card G * Nat.card G := by rw [hOrder, kOrder]
      _ = (H ⊓ K).index * Nat.card G * Nat.card (H ⊓ K : Subgroup G) := by
        simp only [← iOrder]
        ac_rfl
  apply Nat.le_of_mul_le_mul_right _ (Nat.card_pos (α := G))
  rw [← relation]
  simpa [mul_comm (Nat.card G)] using Nat.mul_le_mul_right (H.index * K.index) sizeBound

/-- Step 3: equality of indices, and `H K = G`. -/
theorem solution :
    ∀ (G : Type) [Group G] [Finite G] (H K : Subgroup G), Nat.Coprime H.index K.index →
      (H ⊓ K).index = H.index * K.index ∧ (H : Set G) * (K : Set G) = Set.univ := by
  intro G _ _ H K coprime
  have lower := Nat.le_of_dvd (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite)
    (step1_lower_bound H K coprime)
  exact ⟨le_antisymm (step2_upper_bound H K) lower,
    (exerciseProductCoprimeFiniteIndices H K coprime).2⟩

end Arche.Lessons.Cosets.ProductProblem17
