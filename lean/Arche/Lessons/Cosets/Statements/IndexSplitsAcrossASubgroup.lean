import Mathlib

namespace Arche.Lessons.Cosets.Statements.IndexSplitsAcrossASubgroup

open Subgroup
open scoped Pointwise

variable {G : Type*} [Group G]

/-- The left cosets of K contained in X, indexed by their classes in the left-coset quotient. -/
def leftCosetsIn (K : Subgroup G) (X : Set G) : Set (G ⧸ K) :=
  (QuotientGroup.mk : G → G ⧸ K) '' {g : G | g • (K : Set G) ⊆ X}

private theorem cosets_eq_image (A K : Subgroup G) :
    leftCosetsIn K ((A : Set G) * (K : Set G)) =
      (A : Set G).image (QuotientGroup.mk : G → G ⧸ K) := by
  ext q
  constructor
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨a, ha, k, hk, rfl⟩ := Set.mem_mul.mp (hg (mem_own_leftCoset K.toSubmonoid g))
    exact ⟨a, ha, QuotientGroup.eq.mpr (by simpa only [inv_mul_cancel_left, SetLike.mem_coe] using hk)⟩
  · rintro ⟨a, ha, rfl⟩
    refine ⟨a, ?_, rfl⟩
    intro x hx
    exact Set.mem_mul.mpr
      ⟨a, ha, a⁻¹ * x, (mem_leftCoset_iff a).mp hx, mul_inv_cancel_left _ _⟩

private noncomputable def cosets_equiv (A K : Subgroup G) :
    (A ⧸ K.subgroupOf A) ≃ ((A : Set G).image (QuotientGroup.mk : G → G ⧸ K)) :=
  Equiv.ofBijective
    (Quotient.lift (fun a : A => ⟨(a.val : G ⧸ K), a.val, a.property, rfl⟩)
      (fun a b hab =>
        have mem : a⁻¹ * b ∈ K.subgroupOf A := QuotientGroup.leftRel_apply.mp hab
        Subtype.ext (QuotientGroup.eq.mpr mem)))
    (by
      constructor
      · intro x y
        refine Quotient.inductionOn₂ x y ?_
        intro a b eq
        have eq' : (a.val : G ⧸ K) = (b.val : G ⧸ K) := congrArg Subtype.val eq
        have mem : a.val⁻¹ * b.val ∈ K := QuotientGroup.eq.mp eq'
        exact QuotientGroup.eq.mpr mem
      · rintro ⟨_, a, ha, rfl⟩
        exact ⟨QuotientGroup.mk (⟨a, ha⟩ : A), rfl⟩)

private theorem coset_count (A K : Subgroup G) :
    Nat.card (leftCosetsIn K ((A : Set G) * (K : Set G))) = (A ⊓ K).relIndex A := by
  rw [cosets_eq_image, ← Nat.card_congr (cosets_equiv A K), inf_relIndex_left]
  rfl

private theorem product_count (A K : Subgroup G) :
    ((A : Set G) * (K : Set G)).ncard =
      Nat.card K * Nat.card (leftCosetsIn K ((A : Set G) * (K : Set G))) := by
  change Nat.card ↥((A : Set G) * (K : Set G)) = _
  rw [K.card_mul_eq_card_subgroup_mul_card_quotient, cosets_eq_image]

/-- Source: grp.cosets.index-splits-across-a-subgroup. Finite relative index
makes the natural-number counts genuine coset counts. For finite subgroups,
the product-size ratio is expressed using exact rational division. -/
theorem indexSplitsAcrossASubgroup (H K L : Subgroup G) (hHL : H ≤ L) :
    ((H ⊓ K).IsFiniteRelIndex L →
      (H.relIndex L * Nat.card (leftCosetsIn K ((H : Set G) * (K : Set G))) =
        Nat.card (leftCosetsIn K ((L : Set G) * (K : Set G))) * (H ⊓ K).relIndex (L ⊓ K)) ∧
      (Nat.card (leftCosetsIn K ((H : Set G) * (K : Set G))) =
        Nat.card (leftCosetsIn K ((L : Set G) * (K : Set G))) →
        (H ⊓ K).relIndex (L ⊓ K) = 1 → H = L)) ∧
    (Finite L → Finite K →
      (H.relIndex L : ℚ) = (((L : Set G) * (K : Set G)).ncard : ℚ) /
        (((H : Set G) * (K : Set G)).ncard : ℚ) * ((H ⊓ K).relIndex (L ⊓ K) : ℚ)) := by
  have towerH := relIndex_mul_relIndex (H ⊓ K) H L inf_le_left hHL
  have towerLK := relIndex_mul_relIndex (H ⊓ K) (L ⊓ K) L (inf_le_inf_right K hHL) inf_le_left
  have split : H.relIndex L * Nat.card (leftCosetsIn K ((H : Set G) * (K : Set G))) =
      Nat.card (leftCosetsIn K ((L : Set G) * (K : Set G))) * (H ⊓ K).relIndex (L ⊓ K) := by
    rw [coset_count, coset_count, mul_comm (H.relIndex L), mul_comm ((L ⊓ K).relIndex L),
      towerH, towerLK]
  constructor
  · intro finite_index
    refine ⟨split, ?_⟩
    intro counts intersection_index
    have nonzero : (H ⊓ K).relIndex H ≠ 0 := by
      intro zero
      apply finite_index.relIndex_ne_zero
      rw [← towerH, zero, zero_mul]
    have positive : 0 < Nat.card (leftCosetsIn K ((H : Set G) * (K : Set G))) :=
      Nat.pos_of_ne_zero (coset_count H K ▸ nonzero)
    have cancel : H.relIndex L * Nat.card (leftCosetsIn K ((H : Set G) * (K : Set G))) =
        1 * Nat.card (leftCosetsIn K ((H : Set G) * (K : Set G))) := by
      simpa only [← counts, intersection_index, mul_one, one_mul] using split
    exact le_antisymm hHL (relIndex_eq_one.mp (Nat.eq_of_mul_eq_mul_right positive cancel))
  · intro finiteL finiteK
    let : Finite L := finiteL
    let : Finite K := finiteK
    let : Finite H := Finite.of_injective (Subgroup.inclusion hHL) (Subgroup.inclusion_injective hHL)
    have hkFinite : ((H : Set G) * (K : Set G)).Finite :=
      (Set.toFinite (H : Set G)).mul (Set.toFinite (K : Set G))
    have hkNonzero : ((H : Set G) * (K : Set G)).ncard ≠ 0 :=
      ((Set.ncard_pos hkFinite).mpr
        ⟨1, Set.mem_mul.mpr ⟨1, H.one_mem, 1, K.one_mem, one_mul _⟩⟩).ne'
    have cross : H.relIndex L * ((H : Set G) * (K : Set G)).ncard =
        ((L : Set G) * (K : Set G)).ncard * (H ⊓ K).relIndex (L ⊓ K) := by
      calc
        _ = Nat.card K * (H.relIndex L * Nat.card (leftCosetsIn K ((H : Set G) * (K : Set G)))) := by
          rw [product_count]
          ac_rfl
        _ = _ := by
          rw [split, product_count L K, mul_assoc]
    rw [div_mul_eq_mul_div]
    apply (eq_div_iff (by exact_mod_cast hkNonzero)).mpr
    exact_mod_cast cross

end Arche.Lessons.Cosets.Statements.IndexSplitsAcrossASubgroup
