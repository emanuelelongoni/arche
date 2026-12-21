import Arche.Lessons.Cosets.SubgroupProducts

set_option autoImplicit false

open Pointwise

namespace Arche.Developments.ProductFormulaSize.Check05

/-!
Certificate for the check `dev.grp.cosets.product-formula.size.check-05`.

Claims.
1. For any group `G` and finite subgroups `H K` (neither `G` finite nor `HK` a subgroup assumed),
   `|HK| = |H| * |K| / |H ∩ K|`, and the division is exact: `|HK| * |H ∩ K| = |H| * |K|`.
2. In `S₃` with `S = T = {1, (1 2 3)}` (finite subsets, containing `1`), the product set `ST`
   has 3 elements, but `|S| * |T| / |S ∩ T| = 2`.
3. In `S₃` with `H = {1, (1 2)}`, `K = {1, (2 3)}`: `|H| = |K| = 2`, `|H ∩ K| = 1`, `|HK| = 4`,
   `gcd(|H|, |K|) = 2`, `[H : H ∩ K] = 2`; hence `|H||K| / gcd ≠ |HK|` and `|H||K| / [H : H ∩ K] ≠ |HK|`.
4. For the same `H`, `K` the formula holds, yet `HK` is not a subgroup.
-/

abbrev S3 := Equiv.Perm (Fin 3)

/-! ### Claim 1 -/

theorem claim1 {G : Type} [Group G] (H K : Subgroup G) [Finite H] [Finite K] :
    ((H : Set G) * (K : Set G)).ncard = Nat.card H * Nat.card K / Nat.card (H ⊓ K : Subgroup G) ∧
    ((H : Set G) * (K : Set G)).ncard * Nat.card (H ⊓ K : Subgroup G) =
      Nat.card H * Nat.card K :=
  let h := Arche.Lessons.Cosets.SubgroupProducts.productCountByCosets H K
  ⟨h.2, h.1⟩

/-! ### Claim 2 -/

def products (S T : Finset S3) : Finset S3 :=
  (S ×ˢ T).image (fun p => p.1 * p.2)

def S2 : Finset S3 := {1, finRotate 3}

theorem claim2 :
    (1 : S3) ∈ S2 ∧ (products S2 S2).card = 3 ∧
    (products S2 S2 = {1, finRotate 3, (finRotate 3)⁻¹}) ∧
    S2.card * S2.card / (S2 ∩ S2).card = 2 := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-! ### Claims 3 and 4 -/

def H3 : Subgroup S3 where
  carrier := {1, Equiv.swap 0 1}
  mul_mem' := by decide +revert
  one_mem' := by decide
  inv_mem' := by decide +revert

def K3 : Subgroup S3 where
  carrier := {1, Equiv.swap 1 2}
  mul_mem' := by decide +revert
  one_mem' := by decide
  inv_mem' := by decide +revert

theorem card_H3 : Nat.card H3 = 2 := by
  have : Nat.card (H3 : Set S3) = 2 := by
    change Nat.card ({1, Equiv.swap 0 1} : Set S3) = 2
    rw [Nat.card_coe_set_eq, Set.ncard_pair]; decide
  exact this

theorem card_K3 : Nat.card K3 = 2 := by
  have : Nat.card (K3 : Set S3) = 2 := by
    change Nat.card ({1, Equiv.swap 1 2} : Set S3) = 2
    rw [Nat.card_coe_set_eq, Set.ncard_pair]; decide
  exact this

theorem inf_bot : H3 ⊓ K3 = ⊥ := by
  ext x
  simp only [Subgroup.mem_inf, Subgroup.mem_bot]
  constructor
  · rintro ⟨h1, h2⟩
    change x ∈ ({1, Equiv.swap 0 1} : Set S3) at h1
    change x ∈ ({1, Equiv.swap 1 2} : Set S3) at h2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2
    revert x; decide
  · rintro rfl; exact ⟨H3.one_mem, K3.one_mem⟩

theorem card_inf : Nat.card (H3 ⊓ K3 : Subgroup S3) = 1 := by
  rw [inf_bot]; simp

theorem HK_explicit :
    ((H3 : Set S3) * (K3 : Set S3)) =
      {1, Equiv.swap 0 1, Equiv.swap 1 2, Equiv.swap 0 1 * Equiv.swap 1 2} := by
  ext x
  simp only [Set.mem_mul, SetLike.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    change a ∈ ({1, Equiv.swap 0 1} : Set _) at ha
    change b ∈ ({1, Equiv.swap 1 2} : Set _) at hb
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨1, H3.one_mem, 1, K3.one_mem, by simp⟩
    · exact ⟨_, Or.inr rfl, 1, K3.one_mem, by simp⟩
    · exact ⟨1, H3.one_mem, _, Or.inr rfl, by simp⟩
    · exact ⟨_, Or.inr rfl, _, Or.inr rfl, rfl⟩

theorem ncard_HK : ((H3 : Set S3) * (K3 : Set S3)).ncard = 4 := by
  rw [HK_explicit]
  have : ({1, Equiv.swap 0 1, Equiv.swap 1 2, Equiv.swap 0 1 * Equiv.swap 1 2} : Set S3)
      = ↑({1, Equiv.swap 0 1, Equiv.swap 1 2, Equiv.swap 0 1 * Equiv.swap 1 2} : Finset S3) := by
    simp
  rw [this, Set.ncard_coe_finset]
  decide

theorem relIndex_two : K3.relIndex H3 = 2 := by
  have h : Nat.card (H3 ⊓ K3 : Subgroup S3) * K3.relIndex H3 = Nat.card H3 := by
    have := Subgroup.relIndex_mul_card (H := K3) (K := H3)
    rw [inf_comm, mul_comm]
    exact this
  rw [card_inf, card_H3] at h
  omega

theorem claim3 :
    Nat.card H3 = 2 ∧ Nat.card K3 = 2 ∧ Nat.card (H3 ⊓ K3 : Subgroup S3) = 1 ∧
    ((H3 : Set S3) * (K3 : Set S3)).ncard = 4 ∧
    Nat.gcd (Nat.card H3) (Nat.card K3) = 2 ∧ K3.relIndex H3 = 2 ∧
    Nat.card H3 * Nat.card K3 / Nat.gcd (Nat.card H3) (Nat.card K3) ≠
      ((H3 : Set S3) * (K3 : Set S3)).ncard ∧
    Nat.card H3 * Nat.card K3 / K3.relIndex H3 ≠ ((H3 : Set S3) * (K3 : Set S3)).ncard := by
  rw [card_H3, card_K3, card_inf, ncard_HK, relIndex_two]
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, by decide, by decide⟩

theorem not_subgroup_HK :
    ¬ ∃ L : Subgroup S3, (L : Set S3) = (H3 : Set _) * (K3 : Set _) := by
  rintro ⟨L, hL⟩
  have hx : Equiv.swap 0 1 * Equiv.swap 1 2 ∈ (H3 : Set S3) * (K3 : Set _) := by
    rw [HK_explicit]; simp
  rw [← hL] at hx
  have hx' : Equiv.swap 0 1 * Equiv.swap 1 2 ∈ L := hx
  have h2 : (Equiv.swap 0 1 * Equiv.swap 1 2) * (Equiv.swap 0 1 * Equiv.swap 1 2) ∈
      (L : Set S3) := L.mul_mem hx' hx'
  rw [hL, HK_explicit] at h2
  revert h2
  decide

theorem claim4 :
    ((H3 : Set S3) * (K3 : Set S3)).ncard =
      Nat.card H3 * Nat.card K3 / Nat.card (H3 ⊓ K3 : Subgroup S3) ∧
    ¬ ∃ L : Subgroup S3, (L : Set S3) = (H3 : Set _) * (K3 : Set _) := by
  refine ⟨?_, not_subgroup_HK⟩
  rw [card_H3, card_K3, card_inf, ncard_HK]

theorem certificate :
    (∀ (G : Type) [Group G] (H K : Subgroup G) [Finite H] [Finite K],
      ((H : Set G) * (K : Set G)).ncard =
          Nat.card H * Nat.card K / Nat.card (H ⊓ K : Subgroup G) ∧
      ((H : Set G) * (K : Set G)).ncard * Nat.card (H ⊓ K : Subgroup G) =
          Nat.card H * Nat.card K) ∧
    ((1 : S3) ∈ S2 ∧ (products S2 S2).card = 3 ∧
      (products S2 S2 = {1, finRotate 3, (finRotate 3)⁻¹}) ∧
      S2.card * S2.card / (S2 ∩ S2).card = 2) ∧
    (Nat.card H3 = 2 ∧ Nat.card K3 = 2 ∧ Nat.card (H3 ⊓ K3 : Subgroup S3) = 1 ∧
      ((H3 : Set S3) * (K3 : Set S3)).ncard = 4 ∧
      Nat.gcd (Nat.card H3) (Nat.card K3) = 2 ∧ K3.relIndex H3 = 2 ∧
      Nat.card H3 * Nat.card K3 / Nat.gcd (Nat.card H3) (Nat.card K3) ≠
        ((H3 : Set S3) * (K3 : Set S3)).ncard ∧
      Nat.card H3 * Nat.card K3 / K3.relIndex H3 ≠ ((H3 : Set S3) * (K3 : Set S3)).ncard) ∧
    (((H3 : Set S3) * (K3 : Set S3)).ncard =
        Nat.card H3 * Nat.card K3 / Nat.card (H3 ⊓ K3 : Subgroup S3) ∧
      ¬ ∃ L : Subgroup S3, (L : Set S3) = (H3 : Set _) * (K3 : Set _)) :=
  ⟨fun _ _ H K _ _ => claim1 H K, claim2, claim3, claim4⟩

end Arche.Developments.ProductFormulaSize.Check05
