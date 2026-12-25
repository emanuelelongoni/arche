import Mathlib.GroupTheory.Index
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Tactic

/-!
# Indices, orders and product sets

The tower law for finite groups by dividing orders; and, for subgroups `H ≤ L` and `K`, the
comparison of `[L : H]` with the products `HK`, `LK` and the intersections `H ∩ K`, `L ∩ K`.
-/

namespace Arche.Lessons.GroupProofs.Cosets.CountingWithIndices

open Subgroup
open scoped Pointwise

variable {G : Type*} [Group G]

/-- Lagrange's theorem for `A ≤ B`. -/
private theorem lagrange {A B : Subgroup G} (h : A ≤ B) :
    Nat.card B = A.relIndex B * Nat.card A := by
  rw [relIndex, ← Nat.card_congr (subgroupOfEquivOfLe h).toEquiv, mul_comm, card_mul_index]

/-- Atom `grp.cosets.index-multiplicative.proof-divide-orders`. By Lagrange each index is a quotient
of orders, computed here in the rational numbers, and `|H|` cancels. -/
theorem tower_law_by_orders [Finite G] (H K : Subgroup G) (hKH : K ≤ H) :
    K.index = H.index * K.relIndex H := by
  have hH : (Nat.card H : ℚ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have hK : (Nat.card K : ℚ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have e1 : (K.index : ℚ) = Nat.card G / Nat.card K := by
    rw [eq_div_iff hK]; exact_mod_cast K.index_mul_card
  have e2 : (H.index : ℚ) = Nat.card G / Nat.card H := by
    rw [eq_div_iff hH]; exact_mod_cast H.index_mul_card
  have e3 : (K.relIndex H : ℚ) = Nat.card H / Nat.card K := by
    rw [eq_div_iff hK]; exact_mod_cast (lagrange hKH).symm
  have : (K.index : ℚ) = H.index * K.relIndex H := by
    rw [e1, e2, e3, div_mul_div_cancel₀ hH]
  exact_mod_cast this

/-- The left cosets of `K` contained in a set `X`. -/
def leftCosetsIn (K : Subgroup G) (X : Set G) : Set (Set G) :=
  {C | (∃ g : G, C = g • (K : Set G)) ∧ C ⊆ X}

private theorem coset_in_product (A K : Subgroup G) {a : G} (ha : a ∈ A) :
    a • (K : Set G) ∈ leftCosetsIn K ((A : Set G) * K) := by
  refine ⟨⟨a, rfl⟩, ?_⟩
  rintro _ ⟨k, hk, rfl⟩
  exact ⟨a, ha, k, hk, rfl⟩

private theorem self_mem (K : Subgroup G) (g : G) : g ∈ g • (K : Set G) :=
  ⟨1, K.one_mem, mul_one g⟩

/-- First part of the product formula: the left cosets of `K` in `AK` match the left cosets of
`A ∩ K` in `A`. -/
private theorem cosets_equiv (A K : Subgroup G) :
    Nonempty (A ⧸ (A ⊓ K).subgroupOf A ≃ leftCosetsIn K ((A : Set G) * K)) := by
  have same (a b : A) : (a : G) • (K : Set G) = (b : G) • (K : Set G) ↔
      a⁻¹ * b ∈ (A ⊓ K).subgroupOf A := by
    rw [leftCoset_eq_iff, mem_subgroupOf]
    exact ⟨fun h => ⟨(a⁻¹ * b).2, h⟩, fun h => h.2⟩
  let f : A ⧸ (A ⊓ K).subgroupOf A → leftCosetsIn K ((A : Set G) * K) :=
    Quotient.lift (fun a => ⟨_, coset_in_product A K a.2⟩) fun a b h =>
      Subtype.ext ((same a b).mpr (QuotientGroup.leftRel_apply.mp h))
  refine ⟨Equiv.ofBijective f ⟨fun p q => ?_, ?_⟩⟩
  · refine Quotient.inductionOn₂ p q fun a b h => ?_
    exact QuotientGroup.eq.mpr ((same a b).mp (congrArg Subtype.val h))
  · rintro ⟨C, ⟨g, rfl⟩, hC⟩
    obtain ⟨a, ha, k, hk, rfl⟩ := hC (self_mem K g)
    refine ⟨QuotientGroup.mk ⟨a, ha⟩, Subtype.ext ((leftCoset_eq_iff K).mpr ?_)⟩
    simpa using hk

private theorem card_cosets (A K : Subgroup G) :
    Nat.card (leftCosetsIn K ((A : Set G) * K)) = (A ⊓ K).relIndex A :=
  (Nat.card_congr (cosets_equiv A K).some).symm

/-- `AK` is the disjoint union of the left cosets of `K` inside it, each with `|K|` elements. -/
private theorem card_product (A K : Subgroup G) :
    ((A : Set G) * K).ncard = Nat.card (leftCosetsIn K ((A : Set G) * K)) * Nat.card K := by
  let g : (Σ C : leftCosetsIn K ((A : Set G) * K), (C : Set G)) → ↥((A : Set G) * (K : Set G)) :=
    fun p => ⟨p.2, p.1.2.2 p.2.2⟩
  have hg : Function.Bijective g := by
    constructor
    · rintro ⟨⟨C, ⟨x, rfl⟩, hC⟩, y, hy⟩ ⟨⟨D, ⟨x', rfl⟩, hD⟩, y', hy'⟩ h
      obtain rfl : y = y' := congrArg Subtype.val h
      have e : x • (K : Set G) = x' • (K : Set G) := by
        have h1 := (leftCoset_eq_iff K).mpr ((mem_leftCoset_iff x).mp hy)
        have h2 := (leftCoset_eq_iff K).mpr ((mem_leftCoset_iff x').mp hy')
        exact h1.trans h2.symm
      have aux : ∀ (C D : leftCosetsIn K ((A : Set G) * K)) (y : G) (hC : y ∈ (C : Set G))
          (hD : y ∈ (D : Set G)), C = D →
          (⟨C, y, hC⟩ : Σ C : leftCosetsIn K ((A : Set G) * K), (C : Set G)) = ⟨D, y, hD⟩ := by
        rintro C _ y _ _ rfl; rfl
      exact aux _ _ _ _ _ (Subtype.ext e)
    · rintro ⟨_, a, ha, k, hk, rfl⟩
      exact ⟨⟨⟨_, coset_in_product A K ha⟩, a * k, ⟨k, hk, rfl⟩⟩, rfl⟩
  have size (C : leftCosetsIn K ((A : Set G) * K)) : Nonempty ((C : Set G) ≃ K) := by
    obtain ⟨_, ⟨x, rfl⟩, _⟩ := C
    exact ⟨leftCosetEquivSubgroup x⟩
  change Nat.card ↥((A : Set G) * (K : Set G)) = _
  rw [← Nat.card_congr (Equiv.ofBijective g hg),
    Nat.card_congr ((Equiv.sigmaCongrRight fun C => (size C).some).trans (Equiv.sigmaEquivProd _ _)),
    Nat.card_prod]

/-- The product formula `|AK| = |A| |K| / |A ∩ K|` for finite subgroups. -/
private theorem product_formula (A K : Subgroup G) [Finite A] [Finite K] :
    (((A : Set G) * K).ncard : ℚ) = Nat.card A * Nat.card K / Nat.card (A ⊓ K : Subgroup G) := by
  have : Finite (A ⊓ K : Subgroup G) := Finite.of_injective _ (inclusion_injective (inf_le_left))
  have h : (Nat.card (A ⊓ K : Subgroup G) : ℚ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  rw [eq_div_iff h, card_product, card_cosets, lagrange (inf_le_left : A ⊓ K ≤ A)]
  push_cast
  ring

/-- Atom `grp.cosets.dedekind-cancellation.proof-count-with-the-product-formula`. The product formula
gives `|L| = |LK| |L ∩ K| / |K|` and `|H| = |HK| |H ∩ K| / |K|`; the hypotheses make the right sides
equal, and a subset of a finite set with as many elements is the whole set. -/
theorem cancellation_by_counting (H L K : Subgroup G) [Finite L] [Finite K] (hHL : H ≤ L)
    (hcap : H ⊓ K = L ⊓ K) (hmul : (H : Set G) * K = (L : Set G) * K) : H = L := by
  have : Finite H := Finite.of_injective _ (inclusion_injective hHL)
  have solve (A : Subgroup G) [Finite A] : (Nat.card A : ℚ) =
      ((A : Set G) * K).ncard * Nat.card (A ⊓ K : Subgroup G) / Nat.card K := by
    have : Finite (A ⊓ K : Subgroup G) := Finite.of_injective _ (inclusion_injective (inf_le_left))
    have h : (Nat.card (A ⊓ K : Subgroup G) : ℚ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
    have hK : (Nat.card K : ℚ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
    rw [product_formula A K]
    field_simp
  have hcard : (Nat.card H : ℚ) = Nat.card L := by rw [solve H, solve L, hmul, hcap]
  have hcard' : Nat.card H = Nat.card L := by exact_mod_cast hcard
  exact SetLike.coe_injective
    (Set.eq_of_subset_of_ncard_le (s := (H : Set G)) (t := (L : Set G)) hHL hcard'.ge
      (Set.toFinite _))

/-- Atom `grp.cosets.index-splits-across-a-subgroup.proof-product-formula-twice`. Divide the product
formula for `L` and `K` by the one for `H` and `K`, and read the two quotients of orders as indices by
Lagrange's theorem. -/
theorem index_splits_by_product_formulas (H L K : Subgroup G) [Finite L] [Finite K] (hHL : H ≤ L) :
    (H.relIndex L : ℚ) =
      ((L : Set G) * K).ncard / ((H : Set G) * K).ncard * (H ⊓ K).relIndex (L ⊓ K) := by
  have : Finite H := Finite.of_injective _ (inclusion_injective hHL)
  have : Finite (L ⊓ K : Subgroup G) := Finite.of_injective _ (inclusion_injective (inf_le_left))
  have : Finite (H ⊓ K : Subgroup G) := Finite.of_injective _ (inclusion_injective (inf_le_left))
  have hH : (Nat.card H : ℚ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have hK : (Nat.card K : ℚ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have hLK : (Nat.card (L ⊓ K : Subgroup G) : ℚ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have hHK : (Nat.card (H ⊓ K : Subgroup G) : ℚ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have e1 : (H.relIndex L : ℚ) = Nat.card L / Nat.card H := by
    rw [eq_div_iff hH]; exact_mod_cast (lagrange hHL).symm
  have e2 : ((H ⊓ K).relIndex (L ⊓ K) : ℚ) =
      Nat.card (L ⊓ K : Subgroup G) / Nat.card (H ⊓ K : Subgroup G) := by
    rw [eq_div_iff hHK]; exact_mod_cast (lagrange (inf_le_inf_right K hHL)).symm
  have ratio : (((L : Set G) * K).ncard : ℚ) / ((H : Set G) * K).ncard =
      H.relIndex L / (H ⊓ K).relIndex (L ⊓ K) := by
    rw [product_formula L K, product_formula H K, e1, e2]
    field_simp
  have hne : ((H ⊓ K).relIndex (L ⊓ K) : ℚ) ≠ 0 := by rw [e2]; exact div_ne_zero hLK hHK
  rw [ratio, div_mul_cancel₀ _ hne]

/-- Atom `grp.cosets.index-splits-across-a-subgroup.proof-two-towers`. The tower law through `H` and
through `L ∩ K` computes `[L : H ∩ K]` in two ways; `[H : H ∩ K]` and `[L : L ∩ K]` are the numbers
of left cosets of `K` in `HK` and in `LK`. The finite form follows because each left coset of `K`
has `|K|` elements. The clauses after the formula say in what sense the cancellation theorem is the
case where nothing is added to the product and to the intersection. -/
theorem index_splits_by_two_towers (H L K : Subgroup G) (hHL : H ≤ L) :
    (Finite (L ⧸ (H ⊓ K).subgroupOf L) →
      Finite (L ⧸ H.subgroupOf L) ∧ Finite (leftCosetsIn K ((H : Set G) * K)) ∧
      Finite (leftCosetsIn K ((L : Set G) * K)) ∧
      Finite ((L ⊓ K : Subgroup G) ⧸ (H ⊓ K).subgroupOf (L ⊓ K)) ∧
      H.relIndex L * Nat.card (leftCosetsIn K ((H : Set G) * K)) =
        Nat.card (leftCosetsIn K ((L : Set G) * K)) * (H ⊓ K).relIndex (L ⊓ K) ∧
      ((H : Set G) * K = (L : Set G) * K ↔ Nat.card (leftCosetsIn K ((H : Set G) * K)) =
        Nat.card (leftCosetsIn K ((L : Set G) * K))) ∧
      (H ⊓ K = L ⊓ K ↔ (H ⊓ K).relIndex (L ⊓ K) = 1) ∧
      ((H : Set G) * K = (L : Set G) * K → H ⊓ K = L ⊓ K → H = L)) ∧
    (Finite L → Finite K → (H.relIndex L : ℚ) =
      ((L : Set G) * K).ncard / ((H : Set G) * K).ncard * (H ⊓ K).relIndex (L ⊓ K)) := by
  have tower1 : (H ⊓ K).relIndex H * H.relIndex L = (H ⊓ K).relIndex L :=
    relIndex_mul_relIndex _ _ _ inf_le_left hHL
  have tower2 : (H ⊓ K).relIndex (L ⊓ K) * (L ⊓ K).relIndex L = (H ⊓ K).relIndex L :=
    relIndex_mul_relIndex _ _ _ (inf_le_inf_right K hHL) inf_le_left
  have formula : H.relIndex L * Nat.card (leftCosetsIn K ((H : Set G) * K)) =
      Nat.card (leftCosetsIn K ((L : Set G) * K)) * (H ⊓ K).relIndex (L ⊓ K) := by
    rw [card_cosets, card_cosets, mul_comm, tower1, mul_comm, tower2]
  refine ⟨fun hfin => ?_, fun _ _ => ?_⟩
  · have h0 : (H ⊓ K).relIndex L ≠ 0 := (Nat.card_pos (α := L ⧸ (H ⊓ K).subgroupOf L)).ne'
    have a1 : H.relIndex L ≠ 0 := fun h => h0 (by rw [← tower1, h, mul_zero])
    have a2 : (H ⊓ K).relIndex H ≠ 0 := fun h => h0 (by rw [← tower1, h, zero_mul])
    have a3 : (L ⊓ K).relIndex L ≠ 0 := fun h => h0 (by rw [← tower2, h, mul_zero])
    have a4 : (H ⊓ K).relIndex (L ⊓ K) ≠ 0 := fun h => h0 (by rw [← tower2, h, zero_mul])
    have f2 : Finite (leftCosetsIn K ((H : Set G) * K)) :=
      Nat.finite_of_card_ne_zero (by rwa [card_cosets])
    have f3 : Finite (leftCosetsIn K ((L : Set G) * K)) :=
      Nat.finite_of_card_ne_zero (by rwa [card_cosets])
    have products : (H : Set G) * K = (L : Set G) * K ↔
        Nat.card (leftCosetsIn K ((H : Set G) * K)) =
          Nat.card (leftCosetsIn K ((L : Set G) * K)) := by
      refine ⟨fun h => by rw [h], fun h => ?_⟩
      have hsub : (H : Set G) * K ⊆ (L : Set G) * K := Set.mul_subset_mul_right hHL
      have heq : leftCosetsIn K ((H : Set G) * K) = leftCosetsIn K ((L : Set G) * K) :=
        Set.eq_of_subset_of_ncard_le (fun C hC => ⟨hC.1, hC.2.trans hsub⟩) h.ge (Set.toFinite _)
      refine hsub.antisymm ?_
      rintro _ ⟨l, hl, k, hk, rfl⟩
      have := coset_in_product L K hl
      rw [← heq] at this
      exact this.2 ⟨k, hk, rfl⟩
    have caps : H ⊓ K = L ⊓ K ↔ (H ⊓ K).relIndex (L ⊓ K) = 1 :=
      ⟨fun h => by rw [h, relIndex_self],
        fun h => le_antisymm (inf_le_inf_right K hHL) (relIndex_eq_one.mp h)⟩
    refine ⟨Nat.finite_of_card_ne_zero a1, f2, f3, Nat.finite_of_card_ne_zero a4, formula,
      products, caps, fun h1 h2 => ?_⟩
    rw [products.mp h1, caps.mp h2, mul_one] at formula
    have pos : 0 < Nat.card (leftCosetsIn K ((L : Set G) * K)) :=
      Nat.pos_of_ne_zero (by rwa [card_cosets])
    exact hHL.antisymm (relIndex_eq_one.mp (Nat.eq_of_mul_eq_mul_right pos (by rw [formula, one_mul])))
  · have : Finite H := Finite.of_injective _ (inclusion_injective hHL)
    have hK : (Nat.card K : ℚ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
    have count (A : Subgroup G) : (Nat.card (leftCosetsIn K ((A : Set G) * K)) : ℚ) =
        ((A : Set G) * K).ncard / Nat.card K := by
      rw [eq_div_iff hK]; exact_mod_cast (card_product A K).symm
    have hne : (((H : Set G) * K).ncard : ℚ) ≠ 0 := by
      have : ((H : Set G) * (K : Set G)).ncard ≠ 0 :=
        ((Set.ncard_pos ((Set.toFinite _).mul (Set.toFinite _))).mpr
          ⟨1, 1, H.one_mem, 1, K.one_mem, one_mul 1⟩).ne'
      exact_mod_cast this
    have h : (H.relIndex L : ℚ) * Nat.card (leftCosetsIn K ((H : Set G) * K)) =
        Nat.card (leftCosetsIn K ((L : Set G) * K)) * (H ⊓ K).relIndex (L ⊓ K) := by
      exact_mod_cast formula
    rw [count, count] at h
    field_simp at h ⊢
    exact h

end Arche.Lessons.GroupProofs.Cosets.CountingWithIndices
