import Mathlib
import Arche.Lessons.Cosets.Lagrange

namespace Arche.Lessons.Cosets.DedekindLaw

open Subgroup
open scoped Pointwise

variable {G : Type*} [Group G]

private theorem inverseProduct (H K : Subgroup G) :
    ((H : Set G) * (K : Set G))⁻¹ = (K : Set G) * (H : Set G) := by
  ext x
  constructor
  · intro hm
    obtain ⟨h, hh, k, hk, eq⟩ := Set.mem_mul.mp (Set.mem_inv.mp hm)
    exact Set.mem_mul.mpr ⟨k⁻¹, K.inv_mem hk, h⁻¹, H.inv_mem hh,
      by simpa only [mul_inv_rev, inv_inv] using congrArg Inv.inv eq⟩
  · intro hm
    obtain ⟨k, hk, h, hh, rfl⟩ := Set.mem_mul.mp hm
    exact Set.mem_inv.mpr (Set.mem_mul.mpr ⟨h⁻¹, H.inv_mem hh, k⁻¹, K.inv_mem hk, by rw [mul_inv_rev]⟩)

private theorem inversionInterchangesDedekind (H K L : Subgroup G)
    (eq : (H : Set G) * (↑(K ⊓ L) : Set G) = ((H : Set G) * (K : Set G)) ∩ L) :
    (↑(K ⊓ L) : Set G) * (H : Set G) = ((K : Set G) * (H : Set G)) ∩ L := by
  have inv := congrArg (fun s : Set G => s⁻¹) eq
  have distributes : (((H : Set G) * (K : Set G)) ∩ (L : Set G))⁻¹ =
      ((H : Set G) * (K : Set G))⁻¹ ∩ (L : Set G) := by
    ext x
    exact ⟨fun h => ⟨h.1, by
        change x ∈ L
        simpa only [inv_inv] using L.inv_mem h.2⟩,
      fun h => ⟨h.1, L.inv_mem h.2⟩⟩
  rw [distributes, inverseProduct, inverseProduct] at inv
  exact inv

-- grp.cosets.dedekind-law.proof-chase-an-element
theorem dedekindByChasingAnElement (H K L : Subgroup G) (inc : H ≤ L) :
    (H : Set G) * (↑(K ⊓ L) : Set G) = ((H : Set G) * (K : Set G)) ∩ L ∧
    (↑(K ⊓ L) : Set G) * (H : Set G) = ((K : Set G) * (H : Set G)) ∩ L := by
  have first : (H : Set G) * (↑(K ⊓ L) : Set G) = ((H : Set G) * (K : Set G)) ∩ L := by
    ext x
    constructor
    · intro hx
      obtain ⟨h, hh, k, hk, rfl⟩ := Set.mem_mul.mp hx
      exact ⟨Set.mem_mul.mpr ⟨h, hh, k, hk.1, rfl⟩, L.mul_mem (inc hh) hk.2⟩
    · rintro ⟨inside, inL⟩
      obtain ⟨h, hh, k, hk, eq⟩ := Set.mem_mul.mp inside
      have sub : k = h⁻¹ * x := by rw [← eq, inv_mul_cancel_left]
      have kL : k ∈ L := sub ▸ L.mul_mem (L.inv_mem (inc hh)) inL
      exact Set.mem_mul.mpr ⟨h, hh, k, ⟨hk, kL⟩, eq⟩
  exact ⟨first, inversionInterchangesDedekind H K L first⟩

private def rightCoset (H : Subgroup G) (x : G) : Set G :=
  {z | ∃ h ∈ H, h * x = z}

private theorem memRightCoset {H : Subgroup G} {x z : G} :
    z ∈ rightCoset H x ↔ ∃ h ∈ H, h * x = z := Iff.rfl

-- grp.cosets.dedekind-law.proof-unions-of-right-cosets
theorem dedekindByRightCosets (H K L : Subgroup G) (inc : H ≤ L) :
    (H : Set G) * (↑(K ⊓ L) : Set G) = ((H : Set G) * (K : Set G)) ∩ L ∧
    (↑(K ⊓ L) : Set G) * (H : Set G) = ((K : Set G) * (H : Set G)) ∩ L := by
  have whole {x : G} (hx : x ∈ ((H : Set G) * (K : Set G)) ∩ (L : Set G)) :
      rightCoset H x ⊆ ((H : Set G) * (K : Set G)) ∩ (L : Set G) := by
    intro z hz
    obtain ⟨h', hh', rfl⟩ := memRightCoset.mp hz
    obtain ⟨h, hh, k, hk, eq⟩ := Set.mem_mul.mp hx.1
    refine ⟨Set.mem_mul.mpr ⟨h' * h, H.mul_mem hh' hh, k, hk, ?_⟩, L.mul_mem (inc hh') hx.2⟩
    rw [mul_assoc, eq]
  have rename {h k : G} (hh : h ∈ H) : rightCoset H (h * k) = rightCoset H k := by
    ext z
    constructor
    · intro hz
      obtain ⟨t, ht, rfl⟩ := memRightCoset.mp hz
      exact memRightCoset.mpr ⟨t * h, H.mul_mem ht hh, mul_assoc _ _ _⟩
    · intro hz
      obtain ⟨t, ht, rfl⟩ := memRightCoset.mp hz
      exact memRightCoset.mpr ⟨t * h⁻¹, H.mul_mem ht (H.inv_mem hh), by rw [mul_assoc,
        inv_mul_cancel_left]⟩
  have when (k : G) : rightCoset H k ⊆ L ↔ k ∈ L := by
    constructor
    · exact fun sub => sub (memRightCoset.mpr ⟨1, H.one_mem, one_mul k⟩)
    · intro hk z hz
      obtain ⟨h, hh, rfl⟩ := memRightCoset.mp hz
      exact L.mul_mem (inc hh) hk
  let hol := ((H : Set G) * (K : Set G)) ∩ (L : Set G)
  have union : hol = ⋃ k ∈ (↑(K ⊓ L) : Set G), rightCoset H k := by
    ext x
    simp only [Set.mem_iUnion, SetLike.mem_coe]
    constructor
    · intro hx
      obtain ⟨h, hh, k, hk, rfl⟩ := Set.mem_mul.mp hx.1
      have full := whole hx
      rw [rename hh] at full
      exact ⟨k, ⟨hk, (when k).mp (full.trans Set.inter_subset_right)⟩,
        memRightCoset.mpr ⟨h, hh, rfl⟩⟩
    · rintro ⟨k, hk, hx⟩
      have kin : k ∈ hol := ⟨Set.mem_mul.mpr ⟨1, H.one_mem, k, hk.1, one_mul _⟩, hk.2⟩
      exact whole kin hx
  have first : (H : Set G) * (↑(K ⊓ L) : Set G) = hol := by
    rw [union]
    ext x
    simp only [Set.mem_iUnion, SetLike.mem_coe]
    constructor
    · intro hx
      obtain ⟨h, hh, k, hk, eq⟩ := Set.mem_mul.mp hx
      exact ⟨k, hk, memRightCoset.mpr ⟨h, hh, eq⟩⟩
    · rintro ⟨k, hk, hx⟩
      obtain ⟨h, hh, eq⟩ := memRightCoset.mp hx
      exact Set.mem_mul.mpr ⟨h, hh, k, hk, eq⟩
  exact ⟨first, inversionInterchangesDedekind H K L first⟩

-- grp.cosets.dedekind-intermediate.proof-intersect-the-factorisation
theorem dedekindIntermediateByIntersection (H K L : Subgroup G) (inc : H ≤ L)
    (sub : (L : Set G) ⊆ (H : Set G) * (K : Set G)) :
    (L : Set G) = (H : Set G) * (↑(K ⊓ L) : Set G) ∧
      (H ⊓ K = ⊥ → H ⊓ (K ⊓ L) = ⊥) := by
  refine ⟨?_, ?_⟩
  · rw [(dedekindByChasingAnElement H K L inc).1, Set.inter_eq_right.mpr sub]
  · intro trivial
    apply eq_bot_iff.mpr
    rw [← trivial]
    exact inf_le_inf_left _ inf_le_left

-- grp.cosets.dedekind-cancellation.proof-apply-the-law
theorem dedekindCancelByAbsorption (H K L : Subgroup G) (inc : H ≤ L)
    (products : (L : Set G) * (K : Set G) = (H : Set G) * (K : Set G))
    (intersections : K ⊓ L = K ⊓ H) : L = H := by
  have inside : (L : Set G) ⊆ (H : Set G) * (K : Set G) := by
    rw [← products]
    intro x hx
    exact Set.mem_mul.mpr ⟨x, hx, 1, K.one_mem, mul_one _⟩
  have factor := (dedekindIntermediateByIntersection H K L inc inside).1
  rw [intersections] at factor
  apply le_antisymm ?_ inc
  intro x hx
  have hx' : x ∈ (H : Set G) * (↑(K ⊓ H) : Set G) := factor ▸ hx
  obtain ⟨h, hh, k, hk, rfl⟩ := Set.mem_mul.mp hx'
  exact H.mul_mem hh hk.2

section

open Subgroup
open scoped Pointwise

variable {G : Type*} [Group G]

private abbrev leftCosetsMet (H K : Subgroup G) : Set (G ⧸ K) :=
  (H : Set G).image (QuotientGroup.mk : G → G ⧸ K)

private noncomputable def cosetsMetByFirstSubgroup (H K : Subgroup G) :
    (H ⧸ K.subgroupOf H) ≃ leftCosetsMet H K :=
  Equiv.ofBijective
    (Quotient.lift (fun h : H => ⟨(h.val : G ⧸ K), h.val, h.property, rfl⟩) (by
      intro x y he
      have mem : x⁻¹ * y ∈ K.subgroupOf H := QuotientGroup.leftRel_apply.mp he
      exact Subtype.ext (QuotientGroup.eq.mpr mem)))
    (by
      constructor
      · intro x y
        refine Quotient.inductionOn₂ x y ?_
        intro h k e
        have eq : (h.val : G ⧸ K) = (k.val : G ⧸ K) := congrArg Subtype.val e
        have mem : h.val⁻¹ * k.val ∈ K := QuotientGroup.eq.mp eq
        exact QuotientGroup.eq.mpr mem
      · rintro ⟨x, y, hy, rfl⟩
        exact ⟨QuotientGroup.mk (⟨y, hy⟩ : H), rfl⟩)

theorem leftCosetsMetExactlyThoseContained (H K : Subgroup G) (x : G) :
    (x : G ⧸ K) ∈ leftCosetsMet H K ↔ x • (K : Set G) ⊆ (H : Set G) * (K : Set G) := by
  constructor
  · rintro ⟨h, hh, eq⟩
    rw [← (leftCoset_eq_iff K).mpr (QuotientGroup.eq.mp eq)]
    intro g hg
    exact Set.mem_mul.mpr ⟨h, hh, h⁻¹ * g, (mem_leftCoset_iff h).mp hg, mul_inv_cancel_left _ _⟩
  · intro incl
    have xin : x ∈ x • (K : Set G) := (mem_leftCoset_iff x).mpr (by simp)
    obtain ⟨h, hh, k, hk, rfl⟩ := Set.mem_mul.mp (incl xin)
    exact ⟨h, hh, QuotientGroup.eq.mpr (by rw [inv_mul_cancel_left]; exact hk)⟩

private theorem leftCosetCount (H K : Subgroup G) :
    Nat.card (leftCosetsMet H K) = (H ⊓ K).relIndex H := by
  rw [← Nat.card_congr (cosetsMetByFirstSubgroup H K), inf_relIndex_left]
  rfl

private theorem productCountWithIntersection (H K : Subgroup G) :
    ((H : Set G) * (K : Set G)).ncard * Nat.card (H ⊓ K : Subgroup G) = Nat.card H * Nat.card K := by
  change Nat.card ↑((H : Set G) * (K : Set G)) * Nat.card (H ⊓ K : Subgroup G) = _
  rw [K.card_mul_eq_card_subgroup_mul_card_quotient]
  change Nat.card K * Nat.card (leftCosetsMet H K) * Nat.card (H ⊓ K : Subgroup G) = _
  rw [leftCosetCount, inf_relIndex_left]
  have lagrange := K.relIndex_mul_card (K := H)
  rw [inf_comm K H] at lagrange
  rw [mul_assoc, lagrange, mul_comm]

-- grp.cosets.dedekind-cancellation.proof-count-with-the-product-formula
theorem dedekindCancelByCounting (H K L : Subgroup G) [Finite L] [Finite K] (inc : H ≤ L)
    (products : (L : Set G) * (K : Set G) = (H : Set G) * (K : Set G))
    (intersections : K ⊓ L = K ⊓ H) : L = H := by
  let : Finite H := Finite.of_injective (Subgroup.inclusion inc) (Subgroup.inclusion_injective inc)
  have hc := productCountWithIntersection H K
  have lc := productCountWithIntersection L K
  rw [products, inf_comm L K, intersections, inf_comm K H, hc] at lc
  have cardEqual := Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := K)) lc
  exact (Subgroup.eq_of_le_of_card_ge inc cardEqual.ge).symm

private theorem permutingProductIsJoin (H K : Subgroup G)
    (permute : (H : Set G) * (K : Set G) = (K : Set G) * (H : Set G)) :
    (↑(H ⊔ K) : Set G) = (H : Set G) * (K : Set G) := by
  let S := (H : Set G) * (K : Set G)
  have one : (1 : G) ∈ S := Set.mem_mul.mpr ⟨1, H.one_mem, 1, K.one_mem, one_mul _⟩
  have div x (hx : x ∈ S) y (hy : y ∈ S) : x * y⁻¹ ∈ S := by
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.mp hx
    obtain ⟨c, hc, d, hd, rfl⟩ := Set.mem_mul.mp hy
    have swap : (b * d⁻¹) * c⁻¹ ∈ S := by
      change (b * d⁻¹) * c⁻¹ ∈ (H : Set G) * (K : Set G)
      rw [permute]
      exact Set.mem_mul.mpr ⟨b * d⁻¹, K.mul_mem hb (K.inv_mem hd), c⁻¹, H.inv_mem hc, rfl⟩
    obtain ⟨u, hu, v, hv, eq⟩ := Set.mem_mul.mp swap
    exact Set.mem_mul.mpr ⟨a * u, H.mul_mem ha hu, v, hv,
      by rw [mul_assoc, eq, mul_inv_rev]; group⟩
  let J := Subgroup.ofDiv S ⟨1, one⟩ div
  have both : H ⊔ K ≤ J := sup_le
    (fun x hx => Set.mem_mul.mpr ⟨x, hx, 1, K.one_mem, mul_one _⟩)
    (fun x hx => Set.mem_mul.mpr ⟨1, H.one_mem, x, hx, one_mul _⟩)
  have sub : J ≤ H ⊔ K := by
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.mp hx
    exact mul_mem_sup ha hb
  exact congrArg (fun T : Subgroup G => (T : Set G)) (le_antisymm both sub)

-- grp.cosets.modular-identity-for-permuting-subgroups.proof-products-are-joins
theorem dedekindModularByProducts (H K L : Subgroup G) (inc : H ≤ L)
    (permute : (H : Set G) * (K : Set G) = (K : Set G) * (H : Set G)) :
    (H : Set G) * (↑(K ⊓ L) : Set G) = (↑(K ⊓ L) : Set G) * (H : Set G) ∧
      H ⊔ (K ⊓ L) = (H ⊔ K) ⊓ L := by
  have first := dedekindByChasingAnElement H K L inc
  have small : (H : Set G) * (↑(K ⊓ L) : Set G) = (↑(K ⊓ L) : Set G) * (H : Set G) := by
    rw [first.1, first.2, permute]
  refine ⟨small, SetLike.coe_injective ?_⟩
  rw [permutingProductIsJoin H (K ⊓ L) small, first.1, Subgroup.coe_inf,
    permutingProductIsJoin H K permute]

-- grp.cosets.index-splits-across-a-subgroup.proof-product-formula-twice
theorem dedekindIndexByDividingProductCounts (H K L : Subgroup G) [Finite L] [Finite K]
    (inc : H ≤ L) :
    (H.relIndex L : ℚ) = (((L : Set G) * (K : Set G)).ncard : ℚ) /
      (((H : Set G) * (K : Set G)).ncard : ℚ) * ((H ⊓ K).relIndex (L ⊓ K) : ℚ) := by
  let : Finite H := Finite.of_injective (Subgroup.inclusion inc) (Subgroup.inclusion_injective inc)
  have subset : H ⊓ K ≤ L ⊓ K := inf_le_inf_right K inc
  let : Finite (H ⊓ K : Subgroup G) := Finite.of_injective
    (Subgroup.inclusion inf_le_left : (H ⊓ K : Subgroup G) →* H) (Subgroup.inclusion_injective _)
  have cardH := H.relIndex_mul_card (K := L)
  rw [inf_of_le_left inc] at cardH
  have cardHK := (H ⊓ K).relIndex_mul_card (K := L ⊓ K)
  rw [inf_of_le_left subset] at cardHK
  have hc := productCountWithIntersection H K
  have lc := productCountWithIntersection L K
  have HKnonempty : ((H : Set G) * (K : Set G)).Nonempty :=
    ⟨1, Set.mem_mul.mpr ⟨1, H.one_mem, 1, K.one_mem, one_mul _⟩⟩
  have HKfinite : ((H : Set G) * (K : Set G)).Finite := (Set.toFinite (H : Set G)).mul (Set.toFinite (K : Set G))
  have hkpos : ((H : Set G) * (K : Set G)).ncard ≠ 0 :=
    (Set.ncard_pos HKfinite).mpr HKnonempty |>.ne'
  have e : H.relIndex L * ((H : Set G) * (K : Set G)).ncard =
      ((L : Set G) * (K : Set G)).ncard * (H ⊓ K).relIndex (L ⊓ K) := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := ↥(H ⊓ K)))
    calc
      _ = H.relIndex L * (((H : Set G) * (K : Set G)).ncard * Nat.card (H ⊓ K : Subgroup G)) := by ac_rfl
      _ = Nat.card L * Nat.card K := by rw [hc, ← mul_assoc, cardH]
      _ = _ := by rw [← lc, mul_assoc, ← cardHK]
  have er : (H.relIndex L : ℚ) * (((H : Set G) * (K : Set G)).ncard : ℚ) =
      (((L : Set G) * (K : Set G)).ncard : ℚ) * ((H ⊓ K).relIndex (L ⊓ K) : ℚ) := by
    exact_mod_cast e
  rw [div_mul_eq_mul_div]
  exact (eq_div_iff (by exact_mod_cast hkpos)).mpr er

-- grp.cosets.index-splits-across-a-subgroup.proof-two-towers
theorem dedekindIndexByTwoTowers (H K L : Subgroup G) (inc : H ≤ L) :
    H.relIndex L * Nat.card (leftCosetsMet H K) =
      Nat.card (leftCosetsMet L K) * (H ⊓ K).relIndex (L ⊓ K) := by
  have subset : H ⊓ K ≤ L ⊓ K := inf_le_inf_right K inc
  have tower1 := relIndex_mul_relIndex (H ⊓ K) H L inf_le_left inc
  have tower2 := relIndex_mul_relIndex (H ⊓ K) (L ⊓ K) L subset inf_le_left
  rw [leftCosetCount H K, leftCosetCount L K, mul_comm (H.relIndex L),
    mul_comm ((L ⊓ K).relIndex L), tower1, tower2]

end

section

open Subgroup
open scoped Pointwise

variable {G : Type*} [Group G]

private theorem sameRightCosetDifference (H : Subgroup G) {x y : G} :
    rightCoset H x = rightCoset H y ↔ y * x⁻¹ ∈ H := by
  constructor
  · intro eq
    have mem : y ∈ rightCoset H y := memRightCoset.mpr ⟨1, H.one_mem, one_mul y⟩
    rw [← eq] at mem
    obtain ⟨h, hh, rfl⟩ := memRightCoset.mp mem
    simpa only [mul_inv_cancel_right] using hh
  · intro diff
    have back : x * y⁻¹ ∈ H := by simpa only [mul_inv_rev, inv_inv] using H.inv_mem diff
    ext z
    constructor
    · intro hz
      obtain ⟨h, hh, rfl⟩ := memRightCoset.mp hz
      exact memRightCoset.mpr ⟨h * (x * y⁻¹), H.mul_mem hh back, by simp [mul_assoc]⟩
    · intro hz
      obtain ⟨h, hh, rfl⟩ := memRightCoset.mp hz
      exact memRightCoset.mpr ⟨h * (y * x⁻¹), H.mul_mem hh diff, by simp [mul_assoc]⟩

private abbrev rightCosetsCut (H K L : Subgroup G) :=
  (↑(K ⊓ L) : Set G).image (rightCoset H)

private noncomputable def cutRightCosetsEquiv (H K L : Subgroup G) :
    Quotient (QuotientGroup.rightRel ((H ⊓ K).subgroupOf (K ⊓ L))) ≃ rightCosetsCut H K L :=
  Equiv.ofBijective
    (Quotient.lift (fun k : ↥(K ⊓ L) => ⟨rightCoset H k.val, k.val, k.property, rfl⟩) (by
      intro x y he
      have m : y * x⁻¹ ∈ (H ⊓ K).subgroupOf (K ⊓ L) := QuotientGroup.rightRel_apply.mp he
      exact Subtype.ext (sameRightCosetDifference H |>.mpr m.1)))
    (by
      constructor
      · intro x y
        refine Quotient.inductionOn₂ x y ?_
        intro k k' e
        have eq : rightCoset H k.val = rightCoset H k'.val := congrArg Subtype.val e
        apply Quotient.sound
        apply QuotientGroup.rightRel_apply.mpr
        exact ⟨(sameRightCosetDifference H).mp eq, K.mul_mem k'.property.1 (K.inv_mem k.property.1)⟩
      · rintro ⟨_, k, hk, rfl⟩
        exact ⟨⟦(⟨k, hk⟩ : ↥(K ⊓ L))⟧, rfl⟩)

-- The count accompanying the proof by right cosets, including the finite size formula.
theorem dedekindRightCosetCount (H K L : Subgroup G) :
    Nat.card (rightCosetsCut H K L) = (H ⊓ K).relIndex (K ⊓ L) := by
  rw [← Nat.card_congr (cutRightCosetsEquiv H K L)]
  exact Nat.card_congr (QuotientGroup.quotientRightRelEquivQuotientLeftRel ((H ⊓ K).subgroupOf (K ⊓ L)))

theorem dedekindCutSizeByRightCosets (H K L : Subgroup G) (inc : H ≤ L) :
    (((H : Set G) * (K : Set G)) ∩ (L : Set G)).ncard =
      Nat.card H * (H ⊓ K).relIndex (K ⊓ L) := by
  rw [← (dedekindByRightCosets H K L inc).1]
  rw [show ((H : Set G) * (↑(K ⊓ L) : Set G)).ncard =
     ((↑(K ⊓ L) : Set G) * (H : Set G)).ncard by
    conv_lhs => rw [← Set.ncard_inv ((H : Set G) * (↑(K ⊓ L) : Set G)), inverseProduct]]
  change Nat.card ↑((↑(K ⊓ L) : Set G) * (H : Set G)) = _
  rw [H.card_mul_eq_card_subgroup_mul_card_quotient]
  change Nat.card H * Nat.card (leftCosetsMet (K ⊓ L) H) = _
  rw [leftCosetCount, inf_relIndex_left, ← inf_relIndex_left (K ⊓ L) H]
  have equality : (K ⊓ L) ⊓ H = H ⊓ K := by
    ext x
    constructor
    · exact fun m => ⟨m.2, m.1.1⟩
    · exact fun m => ⟨⟨m.2, inc m.1⟩, m.1⟩
  rw [equality]

end

section

open AddSubgroup

-- grp.cosets.pair-multiples-and-dihedral-in-s4, Case 1.
theorem openingMultiplesDedekindCalculations :
    let H := zmultiples (24 : ℤ)
    let K := zmultiples (18 : ℤ)
    let L := zmultiples (4 : ℤ)
    K ⊓ L = zmultiples 36 ∧ H ⊔ (K ⊓ L) = zmultiples 12 ∧
    H ⊔ K = zmultiples 6 ∧ (H ⊔ K) ⊓ L = zmultiples 12 ∧
    H < zmultiples 12 ∧ zmultiples 12 < L := by
  dsimp only
  have l1 : Int.lcm 18 4 = 36 := by decide
  have g1 : Int.gcd 24 36 = 12 := by decide
  have g2 : Int.gcd 24 18 = 6 := by decide
  have l2 : Int.lcm 6 4 = 12 := by decide
  simp only [Int.zmultiples_inf, Int.zmultiples_sup, l1, g1, g2, l2, Nat.cast_ofNat, true_and,
    lt_iff_le_not_ge, Int.zmultiples_le_zmultiples_iff]
  decide

theorem openingMultiplesParityTest (x y : ℤ) :
    (4 : ℤ) ∣ 24 * x + 18 * y ↔ (4 : ℤ) ∣ 18 * y := by
  have h : (4 : ℤ) ∣ 24 * x := ⟨6 * x, by ring⟩
  omega

theorem openingMultiplesCutDownExactlyWhenEven (y : ℤ) : (4 : ℤ) ∣ 18 * y ↔ Even y := by
  constructor
  · intro h
    exact ⟨y / 2, by omega⟩
  · rintro ⟨z, rfl⟩
    exact ⟨9 * z, by ring⟩

-- grp.cosets.eg-gcd-lcm-law-in-z, prime by prime, with the three stated cases.
theorem gcdLcmDedekindByPrimeExponents (a b c : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (divides : c ∣ a) : a.gcd (b.lcm c) = (a.gcd b).lcm c := by
  have hl := Nat.lcm_ne_zero hb hc
  have hg := (Nat.gcd_pos_of_pos_left b (Nat.pos_of_ne_zero ha)).ne'
  apply Nat.eq_of_factorization_eq (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero ha)).ne'
    (Nat.lcm_ne_zero hg hc)
  intro p
  have ca := (Nat.factorization_le_iff_dvd hc ha).mpr divides p
  rw [Nat.factorization_gcd ha hl, Nat.factorization_lcm hg hc, Nat.factorization_lcm hb hc,
    Nat.factorization_gcd ha hb]
  change min (a.factorization p) (max (b.factorization p) (c.factorization p)) =
    max (min (a.factorization p) (b.factorization p)) (c.factorization p)
  by_cases bc : b.factorization p ≤ c.factorization p
  · rw [max_eq_right bc, min_eq_right ca, min_eq_right (bc.trans ca), max_eq_right bc]
  · have cb : c.factorization p ≤ b.factorization p := le_of_lt (lt_of_not_ge bc)
    by_cases ba : b.factorization p ≤ a.factorization p
    · rw [max_eq_left cb, min_eq_right ba, max_eq_left cb]
    · have ab : a.factorization p ≤ b.factorization p := le_of_lt (lt_of_not_ge ba)
      rw [max_eq_left cb, min_eq_left ab, max_eq_left ca]

theorem gcdLcmDedekindSubgroupTranslation (a b c : ℕ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    let H := zmultiples (a : ℤ)
    let K := zmultiples (b : ℤ)
    let L := zmultiples (c : ℤ)
    (H ≤ L ↔ c ∣ a) ∧ K ⊓ L = zmultiples (b.lcm c : ℤ) ∧
    H ⊔ K = zmultiples (a.gcd b : ℤ) ∧
    (H ≤ L → H ⊔ (K ⊓ L) = (H ⊔ K) ⊓ L) := by
  intro H K L
  have le : H ≤ L ↔ c ∣ a := by
    change zmultiples (a : ℤ) ≤ zmultiples (c : ℤ) ↔ _
    rw [Int.zmultiples_le_zmultiples_iff]
    exact Int.ofNat_dvd
  have i : K ⊓ L = zmultiples (b.lcm c : ℤ) := by simp [K, L, Int.zmultiples_inf, Int.lcm]
  have s : H ⊔ K = zmultiples (a.gcd b : ℤ) := by simp [H, K, Int.zmultiples_sup, Int.gcd]
  refine ⟨le, i, s, ?_⟩
  intro incl
  rw [i, s]
  change zmultiples (a : ℤ) ⊔ zmultiples (b.lcm c : ℤ) =
    zmultiples (a.gcd b : ℤ) ⊓ zmultiples (c : ℤ)
  rw [Int.zmultiples_sup, Int.zmultiples_inf]
  simpa only [Int.gcd, Int.lcm, Int.natAbs_natCast] using congrArg (fun n : ℕ => zmultiples (n : ℤ))
    (gcdLcmDedekindByPrimeExponents a b c ha hb hc (le.mp incl))

theorem gcdLcmDedekindMissingDivisibilityWitness :
    ¬ (3 : ℕ) ∣ 2 ∧ (2 : ℕ).gcd ((1 : ℕ).lcm 3) = 1 ∧
      ((2 : ℕ).gcd 1).lcm 3 = 3 := by decide

end

section

open Finset Subgroup
open scoped Pointwise

private abbrev DedekindExampleS4 := Equiv.Perm (Fin 4)

private def deSwap13 : DedekindExampleS4 := Equiv.swap 0 2
private def deSwap24 : DedekindExampleS4 := Equiv.swap 1 3
private def deCycle123 : DedekindExampleS4 := Equiv.swap 0 1 * Equiv.swap 1 2
private def deRotation : DedekindExampleS4 := deCycle123 * Equiv.swap 2 3
private def deSquare : Finset DedekindExampleS4 :=
  {1, deRotation, deSwap13 * deSwap24, deRotation⁻¹, deSwap24, deSwap13,
    Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.swap 0 3 * Equiv.swap 1 2}
private def deKlein : Finset DedekindExampleS4 :=
  {1, Equiv.swap 0 1 * Equiv.swap 2 3, deSwap13 * deSwap24, Equiv.swap 0 3 * Equiv.swap 1 2}
private def deFix (i : Fin 4) : Finset DedekindExampleS4 := univ.filter (fun p => p i = i)
private def deEven : Finset DedekindExampleS4 := univ.filter (fun p => p.sign = 1)
private def deOpeningH : Finset DedekindExampleS4 := {1, deSwap13}
private def deOpeningCut : Finset DedekindExampleS4 := {1, deSwap13, deSwap24, deSwap13 * deSwap24}

private theorem openingS4ProductDescribedByImage :
    deOpeningH * deFix 0 = univ.filter (fun p : DedekindExampleS4 => p 0 = 0 ∨ p 0 = 2) := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hm
    obtain ⟨h, hh, k, hk, rfl⟩ := Finset.mem_mul.mp hm
    have fixes : k 0 = 0 := (Finset.mem_filter.mp hk).2
    rw [Equiv.Perm.mul_apply, fixes]
    simp only [deOpeningH, Finset.mem_insert, Finset.mem_singleton] at hh
    rcases hh with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Equiv.swap_apply_left _ _)
  · intro hp
    rcases hp with hp | hp
    · exact Finset.mem_mul.mpr ⟨1, by simp [deOpeningH], p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩,
        one_mul _⟩
    · have hfix : (deSwap13 * p) 0 = 0 := by
        rw [Equiv.Perm.mul_apply, hp]
        exact Equiv.swap_apply_right _ _
      have hmul : deSwap13 * (deSwap13 * p) = p := by
        rw [← mul_assoc, show deSwap13 * deSwap13 = 1 by decide, one_mul]
      exact Finset.mem_mul.mpr ⟨deSwap13, by simp [deOpeningH], deSwap13 * p,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfix⟩, hmul⟩

-- grp.cosets.pair-multiples-and-dihedral-in-s4, Case 2.
set_option maxHeartbeats 1300000 in
set_option maxRecDepth 15000 in
theorem openingSquareCutDownByFirstPoint :
    let H := deOpeningH
    let K := deFix 0
    let L := deSquare
    let cycle := deSwap13 * Equiv.swap (1 : Fin 4) 2
    H ⊂ L ∧ L.card = 8 ∧ K.card = 6 ∧
    (∀ x ∈ L, ∀ y ∈ L, x * y⁻¹ ∈ L) ∧
    H * K = univ.filter (fun p : DedekindExampleS4 => p 0 = 0 ∨ p 0 = 2) ∧
    (H * K).card = 12 ∧ cycle ∈ H * K ∧ deSwap13 ∈ H * K ∧
    cycle * deSwap13 = Equiv.swap 0 1 ∧ cycle * deSwap13 ∉ H * K ∧
    K ∩ L = {1, deSwap24} ∧ H * (K ∩ L) = deOpeningCut ∧ (H * K) ∩ L = deOpeningCut ∧
    H ⊂ deOpeningCut ∧ deOpeningCut ⊂ L ∧ (∀ x ∈ deOpeningCut, ∀ y ∈ deOpeningCut, x * y⁻¹ ∈ deOpeningCut) := by
  dsimp only
  refine ⟨by decide, by decide, by decide, by decide, openingS4ProductDescribedByImage, ?_,
    ?_, ?_, by decide, ?_, by decide, by decide, ?_, by decide, by decide, by decide⟩
  · rw [openingS4ProductDescribedByImage]
    decide
  · rw [openingS4ProductDescribedByImage]
    decide
  · rw [openingS4ProductDescribedByImage]
    decide
  · rw [openingS4ProductDescribedByImage]
    decide
  · rw [openingS4ProductDescribedByImage]
    decide

private def deSquareWords : Finset DedekindExampleS4 := (univ : Finset (Fin 4 × Bool)).image
  (fun t => deRotation ^ t.1.val * (if t.2 then deSwap13 else 1))

set_option maxHeartbeats 1300000 in
set_option maxRecDepth 15000 in
private def deSquareGroup : Subgroup DedekindExampleS4 :=
  Subgroup.ofDiv deSquare ⟨1, by decide⟩ (by decide)

private theorem deSquareGroupGenerated :
    Subgroup.closure ({deRotation, deSwap13} : Set DedekindExampleS4) = deSquareGroup := by
  apply le_antisymm
  · apply (Subgroup.closure_le deSquareGroup).2
    intro x hx
    rcases (show x = deRotation ∨ x = deSwap13 by simpa using hx) with rfl | rfl
    · change deRotation ∈ deSquare
      decide
    · change deSwap13 ∈ deSquare
      decide
  · intro x hx
    change x ∈ deSquare at hx
    rw [show deSquare = deSquareWords by decide] at hx
    obtain ⟨⟨i, b⟩, _, rfl⟩ := Finset.mem_image.mp hx
    have r : deRotation ∈ Subgroup.closure ({deRotation, deSwap13} : Set DedekindExampleS4) :=
      Subgroup.subset_closure (by simp)
    have s : deSwap13 ∈ Subgroup.closure ({deRotation, deSwap13} : Set DedekindExampleS4) :=
      Subgroup.subset_closure (by simp)
    apply mul_mem (pow_mem r _)
    cases b
    · exact one_mem _
    · exact s

-- grp.cosets.eg-restrict-a-factorisation-of-s4
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 15000 in
theorem squareFactorisationRestrictedToAlternatingAndDihedral :
    let V := deKlein
    let T := deFix 3
    let A := deEven
    let L := deSquare
    let C : Finset DedekindExampleS4 := {1, deCycle123, deCycle123⁻¹}
    let S : Finset DedekindExampleS4 := {1, deSwap13}
    (↑(Subgroup.closure ({deRotation, deSwap13} : Set DedekindExampleS4)) : Set DedekindExampleS4) =
      (L : Set DedekindExampleS4) ∧
    (∀ v ∈ V, v ≠ 1 → ∀ i : Fin 4, v i ≠ i) ∧
    V ∩ T = {1} ∧ V.card = 4 ∧ T.card = 6 ∧ (V * T).card = 4 * 6 ∧ V * T = univ ∧
    V ⊆ A ∧ A ∩ T = C ∧ V * C = A ∧ V ∩ C = {1} ∧
    V ⊆ L ∧ L ∩ T = S ∧ V * S = L ∧ V ∩ S = {1} := by
  dsimp only
  refine ⟨?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  rw [deSquareGroupGenerated]
  rfl

end

section

open Finset Subgroup
open scoped Pointwise

private abbrev DedekindD4 := DihedralGroup 4
private def dedekindD4r : DedekindD4 := DihedralGroup.r 1
private def dedekindD4s : DedekindD4 := DihedralGroup.sr 0
private def dedekindD4h : Finset DedekindD4 := {1, dedekindD4s}
private def dedekindD4k : Finset DedekindD4 := {1, dedekindD4s * dedekindD4r}
private def dedekindD4l : Finset DedekindD4 :=
  {1, dedekindD4r ^ 2, dedekindD4s, dedekindD4s * dedekindD4r ^ 2}

private def dedekindPentagonH : Subgroup DedekindD4 :=
  Subgroup.ofDiv dedekindD4h ⟨1, by decide⟩ (by decide)
private def dedekindPentagonK : Subgroup DedekindD4 :=
  Subgroup.ofDiv dedekindD4k ⟨1, by decide⟩ (by decide)
private def dedekindPentagonL : Subgroup DedekindD4 :=
  Subgroup.ofDiv dedekindD4l ⟨1, by decide⟩ (by decide)

private theorem dedekindPentagonHContainsS : dedekindD4s ∈ dedekindPentagonH := by
  change dedekindD4s ∈ dedekindD4h
  decide

private theorem dedekindPentagonKContainsSR : dedekindD4s * dedekindD4r ∈ dedekindPentagonK := by
  change dedekindD4s * dedekindD4r ∈ dedekindD4k
  decide

private theorem dedekindPentagonDihedralWords :
    ∀ x : DedekindD4, ∃ i : Fin 4, x = dedekindD4r ^ i.val ∨ x = dedekindD4s * dedekindD4r ^ i.val :=
  by decide

private theorem dedekindPentagonJoinIsTop : dedekindPentagonH ⊔ dedekindPentagonK = ⊤ := by
  apply top_unique
  intro x _
  let M := dedekindPentagonH ⊔ dedekindPentagonK
  have sm : dedekindD4s ∈ M :=
    (le_sup_left : dedekindPentagonH ≤ M) dedekindPentagonHContainsS
  have srm : dedekindD4s * dedekindD4r ∈ M :=
    (le_sup_right : dedekindPentagonK ≤ M) dedekindPentagonKContainsSR
  have rm := M.mul_mem sm srm
  rw [← mul_assoc, show dedekindD4s * dedekindD4s = 1 by decide, one_mul] at rm
  obtain ⟨i, rfl | rfl⟩ := dedekindPentagonDihedralWords x
  · exact M.pow_mem rm _
  · exact M.mul_mem sm (M.pow_mem rm _)

-- grp.cosets.eg-pentagon-in-d4. The two paths, meets and joins of the pentagon.
theorem dihedralFourSubgroupPentagon :
    let H := dedekindPentagonH
    let K := dedekindPentagonK
    let L := dedekindPentagonL
    ⊥ < H ∧ H < L ∧ L < ⊤ ∧ ⊥ < K ∧ K < ⊤ ∧
    H ⊓ K = ⊥ ∧ K ⊓ L = ⊥ ∧ H ⊔ K = ⊤ ∧ K ⊔ L = ⊤ ∧
    H ⊔ (K ⊓ L) = H ∧ (H ⊔ K) ⊓ L = L ∧ H ⊔ (K ⊓ L) ≠ (H ⊔ K) ⊓ L := by
  intro H K L
  have oneH : ⊥ < H := by
    refine lt_of_le_of_ne bot_le (fun e => ?_)
    have hm : dedekindD4s ∈ H := dedekindPentagonHContainsS
    rw [← e] at hm
    exact (by decide : dedekindD4s ≠ 1) hm
  have hl : H < L := by
    apply lt_of_le_of_ne
    · exact (by decide : dedekindD4h ⊆ dedekindD4l)
    · intro e
      have hm : dedekindD4r ^ 2 ∈ L := (by decide : dedekindD4r ^ 2 ∈ dedekindD4l)
      rw [← e] at hm
      exact (by decide : dedekindD4r ^ 2 ∉ dedekindD4h) hm
  have lt : L < ⊤ := by
    refine lt_of_le_of_ne le_top (fun e => ?_)
    have hm : dedekindD4r ∈ L := e ▸ (Subgroup.mem_top _)
    exact (by decide : dedekindD4r ∉ dedekindD4l) hm
  have oneK : ⊥ < K := by
    refine lt_of_le_of_ne bot_le (fun e => ?_)
    have hm : dedekindD4s * dedekindD4r ∈ K := dedekindPentagonKContainsSR
    rw [← e] at hm
    exact (by decide : dedekindD4s * dedekindD4r ≠ 1) hm
  have kt : K < ⊤ := by
    refine lt_of_le_of_ne le_top (fun e => ?_)
    have hm : dedekindD4r ∈ K := e ▸ (Subgroup.mem_top _)
    exact (by decide : dedekindD4r ∉ dedekindD4k) hm
  have hk : H ⊓ K = ⊥ := by
    ext x
    change x ∈ dedekindD4h ∧ x ∈ dedekindD4k ↔ x = 1
    exact (by decide : ∀ x, x ∈ dedekindD4h ∧ x ∈ dedekindD4k ↔ x = 1) x
  have kl : K ⊓ L = ⊥ := by
    ext x
    change x ∈ dedekindD4k ∧ x ∈ dedekindD4l ↔ x = 1
    exact (by decide : ∀ x, x ∈ dedekindD4k ∧ x ∈ dedekindD4l ↔ x = 1) x
  have hjoin : H ⊔ K = ⊤ := dedekindPentagonJoinIsTop
  have ljoin : K ⊔ L = ⊤ := top_unique (hjoin ▸ (sup_le (le_trans hl.le le_sup_right) le_sup_left))
  exact ⟨oneH, hl, lt, oneK, kt, hk, kl, hjoin, ljoin, by simp [kl], by simp [hjoin],
    by simpa [kl, hjoin] using hl.ne⟩

-- grp.cosets.false-modular-law-for-joins. Its two underlying set products are unequal.
theorem dihedralFourRightVsLeftProductsAndCutDown :
    let H := dedekindD4h
    let K := dedekindD4k
    let L := dedekindD4l
    dedekindD4s * (dedekindD4s * dedekindD4r) = dedekindD4r ∧
    (dedekindD4s * dedekindD4r) * dedekindD4s = dedekindD4r ^ 3 ∧
    K ∩ L = {1} ∧ H * (K ∩ L) = H ∧
    H * K = {1, dedekindD4s, dedekindD4s * dedekindD4r, dedekindD4r} ∧
    K * H = {1, dedekindD4s * dedekindD4r, dedekindD4s, dedekindD4r ^ 3} ∧
    H * K ≠ K * H ∧ (H * K) ∩ L = H ∧
    dedekindD4r ∈ H * K ∧ dedekindD4r ^ 2 ∉ H * K ∧
    dedekindD4s * dedekindD4r ^ 2 ∉ H * K ∧
    dedekindD4r ^ 2 ∈ L ∧ dedekindD4s * dedekindD4r ^ 2 ∈ L := by decide

end

section

-- grp.cosets.eg-pentagon-in-d4. The vertex labels are 0,…,3 in Lean.
theorem pentagonSquarePermutationLabels :
    let r : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3
    let s : Equiv.Perm (Fin 4) := Equiv.swap 1 3
    r ^ 2 = Equiv.swap 0 2 * Equiv.swap 1 3 ∧
    s * r = Equiv.swap 0 3 * Equiv.swap 1 2 ∧
    s * r ^ 2 = Equiv.swap 0 2 := by decide

end

section

open Finset Subgroup
open scoped Pointwise

-- grp.cosets.false-dedekind-without-containment. The identity element makes containment necessary.
theorem cutDownEqualityNecessarilyContainsFirst {G : Type*} [Group G] (H K L : Subgroup G)
    (e : (H : Set G) * ((K : Set G) ∩ (L : Set G)) =
      ((H : Set G) * (K : Set G)) ∩ (L : Set G)) : H ≤ L := by
  intro h hm
  have product : h ∈ (H : Set G) * ((K : Set G) ∩ (L : Set G)) :=
    Set.mem_mul.mpr ⟨h, hm, 1, ⟨K.one_mem, L.one_mem⟩, mul_one _⟩
  rw [e] at product
  exact product.2

-- grp.cosets.false-dedekind-without-containment, the S₃ witness with trivial K.
theorem cutDownWithoutContainmentS3 :
    let h : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let l : Equiv.Perm (Fin 3) := Equiv.swap 0 2
    let H : Finset (Equiv.Perm (Fin 3)) := {1, h}
    let K : Finset (Equiv.Perm (Fin 3)) := {1}
    let L : Finset (Equiv.Perm (Fin 3)) := {1, l}
    (∀ x ∈ H, ∀ y ∈ H, x * y⁻¹ ∈ H) ∧ (∀ x ∈ L, ∀ y ∈ L, x * y⁻¹ ∈ L) ∧
    H * (K ∩ L) = H ∧ H * K ∩ L = {1} ∧ h ∉ L := by
  dsimp only
  exact ⟨by decide, by decide, by decide, by decide, by decide⟩

private abbrev DedekindExampleV4 := Multiplicative (ZMod 2 × ZMod 2)
private def deVa : DedekindExampleV4 := Multiplicative.ofAdd (1, 0)
private def deVb : DedekindExampleV4 := Multiplicative.ofAdd (0, 1)
private def deVc : DedekindExampleV4 := deVa * deVb
private def deVH : Finset DedekindExampleV4 := {1, deVa}
private def deVK : Finset DedekindExampleV4 := {1, deVb}
private def deVL : Finset DedekindExampleV4 := {1, deVc}

-- The opposite inclusion of the cut-down claim can fail at the same time.
theorem cutDownWithoutContainmentV4NeitherInclusion :
    (∀ x ∈ deVH, ∀ y ∈ deVH, x * y⁻¹ ∈ deVH) ∧
    (∀ x ∈ deVK, ∀ y ∈ deVK, x * y⁻¹ ∈ deVK) ∧
    (∀ x ∈ deVL, ∀ y ∈ deVL, x * y⁻¹ ∈ deVL) ∧
    deVH * deVK = univ ∧ deVK ∩ deVL = {1} ∧
    deVH * (deVK ∩ deVL) = deVH ∧ (deVH * deVK) ∩ deVL = deVL ∧
    ¬ deVH ⊆ deVL ∧ ¬ deVL ⊆ deVH := by
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

-- grp.cosets.false-distributive-law-for-products. Two first factors for the same product.
theorem distributiveProductCounterexampleV4 :
    deVH * (deVK ∩ deVL) = deVH ∧ deVH.card = 2 ∧
    deVH * deVK ∩ (deVH * deVL) = univ ∧
    deVb = 1 * deVb ∧ deVb = deVa * deVc ∧
    deVb ∈ deVH * deVK ∩ (deVH * deVL) ∧ deVb ∉ deVH * (deVK ∩ deVL) := by
  decide

-- grp.cosets.false-cancellation-without-containment, choose K = ⟨c⟩ and L = ⟨b⟩.
theorem cancellationWithoutContainmentV4 :
    deVH ∩ deVL = {1} ∧ deVK ∩ deVL = {1} ∧
    deVH * deVL = univ ∧ deVK * deVL = univ ∧ deVH ≠ deVK := by decide

-- The two other hypotheses have independent C₂ counterexamples even with containment.
theorem cancellationOtherHypothesesIndependent :
    let E : Finset (Multiplicative (ZMod 2)) := {1}
    let U : Finset (Multiplicative (ZMod 2)) := univ
    E ⊆ U ∧ E ≠ U ∧ E * U = U * U ∧ E ∩ U ≠ U ∩ U ∧
    E ∩ E = U ∩ E ∧ E * E ≠ U * E := by decide

end

section

variable {G : Type*} [Group G]

private abbrev exercise01Multiples (n : ℤ) := AddSubgroup.zmultiples n

theorem exercise01MultiplesCalculations :
    let H := exercise01Multiples 60
    let K := exercise01Multiples 45
    let L := exercise01Multiples 6
    let L' := exercise01Multiples 9
    K ⊓ L = exercise01Multiples 90 ∧ H ⊔ (K ⊓ L) = exercise01Multiples 30 ∧
    H ⊔ K = exercise01Multiples 15 ∧ (H ⊔ K) ⊓ L = exercise01Multiples 30 ∧
    H ≤ L ∧ K ⊓ L' = exercise01Multiples 45 ∧ H ⊔ (K ⊓ L') = exercise01Multiples 15 ∧
    (H ⊔ K) ⊓ L' = exercise01Multiples 45 ∧ ¬ H ≤ L' ∧
      H ⊔ (K ⊓ L') ≠ (H ⊔ K) ⊓ L' := by
  dsimp only
  have neq : exercise01Multiples 15 ≠ exercise01Multiples 45 := by
    intro eq
    have le := eq.le
    rw [Int.zmultiples_le_zmultiples_iff] at le
    exact (by decide : ¬ (45 : ℤ) ∣ 15) le
  simp only [Int.zmultiples_inf, Int.zmultiples_sup,
    show Int.lcm 45 6 = 90 by decide, show Int.lcm 45 9 = 45 by decide,
    show Int.gcd 60 90 = 30 by decide, show Int.gcd 60 45 = 15 by decide,
    show Int.lcm 15 6 = 30 by decide, show Int.lcm 15 9 = 45 by decide, Nat.cast_ofNat,
    Int.zmultiples_le_zmultiples_iff]
  exact ⟨trivial, trivial, trivial, trivial, by decide, trivial, trivial, trivial, by decide, neq⟩

theorem exercise02RemoveRightFactor (H K L : Subgroup G) (inc : H ≤ L) :
    (↑(K ⊓ L) : Set G) * H = ((K : Set G) * H : Set G) ∩ L := by
  ext x
  constructor
  · intro hx
    obtain ⟨k, hk, h, hh, rfl⟩ := Set.mem_mul.mp hx
    exact ⟨Set.mul_mem_mul hk.1 hh, L.mul_mem hk.2 (inc hh)⟩
  · rintro ⟨inside, inL⟩
    obtain ⟨k, hk, h, hh, eq⟩ := Set.mem_mul.mp inside
    have inverseIn : h⁻¹ ∈ L := L.inv_mem (inc hh)
    have kEq : k = x * h⁻¹ := by rw [← eq, mul_inv_cancel_right]
    have kL : k ∈ L := kEq ▸ L.mul_mem inL inverseIn
    exact Set.mem_mul.mpr ⟨k, ⟨hk, kL⟩, h, hh, eq⟩

private theorem exerciseForwardLaw (H K L : Subgroup G) (inc : H ≤ L) :
    ((H : Set G) * K : Set G) ∩ L = (H : Set G) * (↑(K ⊓ L) : Set G) := by
  ext x
  constructor
  · rintro ⟨inside, inL⟩
    obtain ⟨h, hh, k, hk, eq⟩ := Set.mem_mul.mp inside
    have kEq : k = h⁻¹ * x := by rw [← eq, inv_mul_cancel_left]
    exact Set.mem_mul.mpr ⟨h, hh, k, ⟨hk, kEq ▸ L.mul_mem (L.inv_mem (inc hh)) inL⟩, eq⟩
  · intro hx
    obtain ⟨h, hh, k, hk, rfl⟩ := Set.mem_mul.mp hx
    exact ⟨Set.mul_mem_mul hh hk.1, L.mul_mem (inc hh) hk.2⟩

theorem exercise04BothContainments (H K L : Subgroup G) :
    (H : Set G) * (↑(K ⊓ L) : Set G) ⊆ ((H : Set G) * K : Set G) ∩ ((H : Set G) * L : Set G) := by
  intro x hx
  obtain ⟨h, hh, k, hk, rfl⟩ := Set.mem_mul.mp hx
  exact ⟨Set.mul_mem_mul hh hk.1, Set.mul_mem_mul hh hk.2⟩

theorem exercise05Absorption (H K L : Subgroup G) (inc : H ≤ L)
    (overlap : H ⊓ K = L ⊓ K) (products : (H : Set G) * K = (L : Set G) * K) : H = L := by
  have B := exerciseForwardLaw H K L inc
  have E : K ⊓ L = K ⊓ H := by rw [inf_comm K L, ← overlap, inf_comm]
  rw [E] at B
  have A : (H : Set G) * (↑(K ⊓ H) : Set G) ⊆ (H : Set G) := by
    intro x hx
    obtain ⟨h, hh, k, hk, rfl⟩ := Set.mem_mul.mp hx
    exact H.mul_mem hh hk.2
  have C : (H : Set G) ⊆ (H : Set G) * (↑(K ⊓ H) : Set G) :=
    fun x hx => Set.mem_mul.mpr ⟨x, hx, 1, (K ⊓ H).one_mem, mul_one _⟩
  have rhs := Set.Subset.antisymm A C
  have D : (L : Set G) ⊆ (H : Set G) * K := by
    rw [products]
    exact fun x hx => Set.mem_mul.mpr ⟨x, hx, 1, K.one_mem, mul_one _⟩
  rw [Set.inter_eq_right.mpr D, rhs] at B
  exact SetLike.coe_injective B.symm

private def exerciseFinsetSubgroup {M : Type*} [Group M] (S : Finset M) (unit : 1 ∈ S)
    (mul : ∀ a b, a ∈ S → b ∈ S → a * b ∈ S) (inv : ∀ a, a ∈ S → a⁻¹ ∈ S) : Subgroup M where
  carrier := S
  one_mem' := unit
  mul_mem' := mul _ _
  inv_mem' := inv _


private abbrev Exercise03S4 := Equiv.Perm (Fin 4)
private abbrev exercise03Double : Exercise03S4 := Equiv.swap 0 1 * Equiv.swap 2 3
private abbrev exercise03c123 : Exercise03S4 := Equiv.swap 0 1 * Equiv.swap 1 2
private abbrev exercise03c243 : Exercise03S4 := Equiv.swap 1 3 * Equiv.swap 3 2
private abbrev exercise03c143 : Exercise03S4 := Equiv.swap 0 3 * Equiv.swap 3 2
private abbrev exercise03c124 : Exercise03S4 := Equiv.swap 0 1 * Equiv.swap 1 3

private def exercise03HList : Finset Exercise03S4 := {1, exercise03Double}
private def exercise03H : Subgroup Exercise03S4 :=
  exerciseFinsetSubgroup exercise03HList (by decide) (by decide) (by decide)
private abbrev exercise03K : Subgroup Exercise03S4 := MulAction.stabilizer Exercise03S4 (3 : Fin 4)
private abbrev exercise03L : Subgroup Exercise03S4 := alternatingGroup (Fin 4)
private def exercise03KList : Finset Exercise03S4 := Finset.univ.filter fun p => p 3 = 3
private def exercise03LList : Finset Exercise03S4 := Finset.univ.filter fun p => Equiv.Perm.sign p = 1

private theorem exercise03KCoe : (exercise03K : Set Exercise03S4) = exercise03KList := by
  ext x
  simp [exercise03KList, MulAction.mem_stabilizer_iff]

private theorem exercise03LCoe : (exercise03L : Set Exercise03S4) = exercise03LList := by
  ext x
  rw [SetLike.mem_coe, Equiv.Perm.mem_alternatingGroup, Finset.mem_coe, exercise03LList, Finset.mem_filter]
  simp

private def exercise03EvenStabilizers : Finset Exercise03S4 := {1, exercise03c123, exercise03c123⁻¹}

private def exercise03Six : Finset Exercise03S4 :=
  {1, exercise03c123, exercise03c123⁻¹, exercise03Double, exercise03c243, exercise03c143}

theorem exercise03ExplicitProducts :
    exercise03Double * exercise03c123 = exercise03c243 ∧
    exercise03Double * exercise03c123⁻¹ = exercise03c143 ∧
    exercise03c123 * exercise03c243 = exercise03c124 := by decide

theorem exercise03ProductWithIntersection :
    ((exercise03K ⊓ exercise03L : Subgroup Exercise03S4) : Set Exercise03S4) = exercise03EvenStabilizers ∧
    (exercise03H : Set Exercise03S4) * (↑(exercise03K ⊓ exercise03L) : Set Exercise03S4) =
      (exercise03Six : Set Exercise03S4) := by
  have int : ((exercise03K ⊓ exercise03L : Subgroup Exercise03S4) : Set Exercise03S4) =
      exercise03EvenStabilizers := by
    rw [Subgroup.coe_inf, exercise03KCoe, exercise03LCoe, ← Finset.coe_inter,
      show exercise03KList ∩ exercise03LList = exercise03EvenStabilizers by decide]
  refine ⟨int, ?_⟩
  rw [int]
  change (↑exercise03HList : Set Exercise03S4) * (↑exercise03EvenStabilizers : Set Exercise03S4) = _
  rw [← Finset.coe_mul, show exercise03HList * exercise03EvenStabilizers = exercise03Six by decide]

theorem exercise03DescriptionByImage :
    (exercise03H : Set Exercise03S4) * (exercise03K : Set Exercise03S4) =
      {x | x 3 = 2 ∨ x 3 = 3} := by
  ext x
  constructor
  · intro hx
    obtain ⟨h, hh, k, hk, rfl⟩ := Set.mem_mul.mp hx
    change h ∈ exercise03HList at hh
    change k 3 = 3 at hk
    change h (k 3) = 2 ∨ h (k 3) = 3
    rw [hk]
    simp only [exercise03HList, Finset.mem_insert, Finset.mem_singleton] at hh
    rcases hh with rfl | rfl <;> decide
  · intro hx
    change x 3 = 2 ∨ x 3 = 3 at hx
    rcases hx with to2 | to3
    · have h : exercise03Double ∈ exercise03H := by
        change exercise03Double ∈ exercise03HList
        decide
      have k : exercise03Double * x ∈ exercise03K := by
        change exercise03Double (x 3) = 3
        rw [to2]
        decide
      refine Set.mem_mul.mpr ⟨exercise03Double, h, exercise03Double * x, k, ?_⟩
      rw [← mul_assoc, show exercise03Double * exercise03Double = 1 by decide, one_mul]
    · have xK : x ∈ exercise03K := to3
      exact Set.mem_mul.mpr ⟨1, exercise03H.one_mem, x, xK, one_mul _⟩

private def exercise03Images : Finset Exercise03S4 := Finset.univ.filter fun p => p 3 = 2 ∨ p 3 = 3

private theorem exercise03ImagesCoe :
    ({p : Exercise03S4 | p 3 = 2 ∨ p 3 = 3} : Set Exercise03S4) = exercise03Images := by
  ext p
  simp [exercise03Images]

theorem exercise03ProductCardAndEvenCut :
    ((exercise03H : Set Exercise03S4) * exercise03K : Set Exercise03S4).ncard = 12 ∧
    (((exercise03H : Set Exercise03S4) * exercise03K : Set Exercise03S4) ∩
      (exercise03L : Set Exercise03S4)) = exercise03Six ∧
    exercise03H ≤ exercise03L := by
  rw [exercise03DescriptionByImage, exercise03ImagesCoe]
  refine ⟨?_, ?_, ?_⟩
  · rw [Set.ncard_coe_finset]
    decide
  · rw [exercise03LCoe, ← Finset.coe_inter, show exercise03Images ∩ exercise03LList = exercise03Six by decide]
  · intro x hx
    have mem : x ∈ exercise03HList := hx
    have sign := (by decide : ∀ p : Exercise03S4, p ∈ exercise03HList → Equiv.Perm.sign p = 1) x mem
    exact Equiv.Perm.mem_alternatingGroup.mpr sign

theorem exercise03BothProductsNotSubgroups :
    (¬ ∃ U : Subgroup Exercise03S4, (U : Set Exercise03S4) =
      (((exercise03H : Set Exercise03S4) * exercise03K : Set Exercise03S4) ∩
        (exercise03L : Set Exercise03S4))) ∧
    (¬ ∃ U : Subgroup Exercise03S4, (U : Set Exercise03S4) =
      (exercise03H : Set Exercise03S4) * exercise03K) := by
  rw [exercise03ProductCardAndEvenCut.2.1, exercise03DescriptionByImage]
  constructor
  · rintro ⟨U, eq⟩
    have a : exercise03c123 ∈ (U : Set Exercise03S4) := by rw [eq]; exact (by decide : exercise03c123 ∈ exercise03Six)
    have b : exercise03c243 ∈ (U : Set Exercise03S4) := by rw [eq]; exact (by decide : exercise03c243 ∈ exercise03Six)
    have ab : exercise03c123 * exercise03c243 ∈ (U : Set Exercise03S4) := U.mul_mem a b
    rw [eq, exercise03ExplicitProducts.2.2] at ab
    exact (by decide : exercise03c124 ∉ exercise03Six) ab
  · rintro ⟨U, eq⟩
    have a : Equiv.swap (0 : Fin 4) 2 ∈ (U : Set Exercise03S4) := by rw [eq]; decide
    have b : Equiv.swap (2 : Fin 4) 3 ∈ (U : Set Exercise03S4) := by rw [eq]; decide
    have ab : Equiv.swap (0 : Fin 4) 2 * Equiv.swap 2 3 ∈ (U : Set Exercise03S4) := U.mul_mem a b
    rw [eq] at ab
    exact (by decide : ¬ ((Equiv.swap (0 : Fin 4) 2 * Equiv.swap 2 3 : Exercise03S4) 3 = 2 ∨
      (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 2 3 : Exercise03S4) 3 = 3)) ab

private theorem exerciseMulUnitSet (S : Set G) : S * {1} = S := mul_one S

private abbrev Exercise04S3 := Equiv.Perm (Fin 3)
private abbrev exercise04S3a : Exercise04S3 := Equiv.swap 0 1
private abbrev exercise04S3b : Exercise04S3 := Equiv.swap 0 2

private def exercise04S3HList : Finset Exercise04S3 := {1, exercise04S3a}
private def exercise04S3LList : Finset Exercise04S3 := {1, exercise04S3b}
private def exercise04S3H : Subgroup Exercise04S3 :=
  exerciseFinsetSubgroup exercise04S3HList (by decide) (by decide) (by decide)
private def exercise04S3L : Subgroup Exercise04S3 :=
  exerciseFinsetSubgroup exercise04S3LList (by decide) (by decide) (by decide)

theorem exercise04NoContainmentCounterexample :
    (exercise04S3H : Set Exercise04S3) * (↑(⊥ ⊓ exercise04S3L) : Set Exercise04S3) ≠
      ((exercise04S3H : Set Exercise04S3) * ((⊥ : Subgroup Exercise04S3) : Set Exercise04S3)) ∩
        (exercise04S3L : Set Exercise04S3) := by
  rw [bot_inf_eq, Subgroup.coe_bot, exerciseMulUnitSet]
  intro eq
  have ha : exercise04S3a ∈ (exercise04S3H : Set Exercise04S3) := by
    change exercise04S3a ∈ exercise04S3HList
    decide
  have falseMem : exercise04S3a ∈ exercise04S3L := (eq ▸ ha : exercise04S3a ∈
    (exercise04S3H : Set Exercise04S3) ∩ (exercise04S3L : Set Exercise04S3)).2
  exact (by decide : exercise04S3a ∉ exercise04S3LList) falseMem

private abbrev Exercise04V4 := Multiplicative (ZMod 2 × ZMod 2)
private abbrev exercise04V4a : Exercise04V4 := Multiplicative.ofAdd (1, 0)
private abbrev exercise04V4b : Exercise04V4 := Multiplicative.ofAdd (0, 1)
private abbrev exercise04V4c : Exercise04V4 := Multiplicative.ofAdd (1, 1)
private def exercise04V4List (a : Exercise04V4) : Finset Exercise04V4 := {1, a}
private def exercise04V4Subgroup (a : Exercise04V4) (square : a * a = 1) : Subgroup Exercise04V4 where
  carrier := exercise04V4List a
  one_mem' := by change 1 ∈ exercise04V4List a; simp [exercise04V4List]
  mul_mem' {x y} hx hy := by
    change x ∈ exercise04V4List a at hx
    change y ∈ exercise04V4List a at hy
    change x * y ∈ exercise04V4List a
    simp only [exercise04V4List, Finset.mem_insert, Finset.mem_singleton] at hx hy ⊢
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [square]
  inv_mem' {x} hx := by
    change x ∈ exercise04V4List a at hx
    change x⁻¹ ∈ exercise04V4List a
    simp only [exercise04V4List, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl
    · simp
    · exact Or.inr (mul_eq_one_iff_inv_eq.mp square)

private abbrev exercise04V4H := exercise04V4Subgroup exercise04V4a (by decide)
private abbrev exercise04V4K := exercise04V4Subgroup exercise04V4b (by decide)
private abbrev exercise04V4L := exercise04V4Subgroup exercise04V4c (by decide)

theorem exercise04FalseDistributive :
    let H := exercise04V4H
    let K := exercise04V4K
    let L := exercise04V4L
    (H : Set Exercise04V4) * (↑(K ⊓ L) : Set Exercise04V4) = H ∧
    (((H : Set Exercise04V4) * K : Set Exercise04V4) ∩
      ((H : Set Exercise04V4) * L : Set Exercise04V4)) = Set.univ ∧ (H : Set Exercise04V4) ≠ Set.univ := by
  dsimp only
  have int : exercise04V4K ⊓ exercise04V4L = ⊥ := by
    ext x
    change x ∈ exercise04V4List exercise04V4b ∧ x ∈ exercise04V4List exercise04V4c ↔ x = 1
    exact (by decide : ∀ y : Exercise04V4, y ∈ exercise04V4List exercise04V4b ∧
      y ∈ exercise04V4List exercise04V4c ↔ y = 1) x
  have product (x : Exercise04V4) (hx : x = exercise04V4b ∨ x = exercise04V4c) :
      (↑(exercise04V4List exercise04V4a) : Set Exercise04V4) *
        (↑(exercise04V4List x) : Set Exercise04V4) = Set.univ := by
    rw [← Finset.coe_mul, ← Finset.coe_univ]
    rcases hx with rfl | rfl
    · exact congrArg (fun s : Finset Exercise04V4 => (s : Set Exercise04V4))
        (by decide : exercise04V4List exercise04V4a * exercise04V4List exercise04V4b = Finset.univ)
    · exact congrArg (fun s : Finset Exercise04V4 => (s : Set Exercise04V4))
        (by decide : exercise04V4List exercise04V4a * exercise04V4List exercise04V4c = Finset.univ)
  have prodK : (exercise04V4H : Set Exercise04V4) * (exercise04V4K : Set Exercise04V4) = Set.univ :=
    product _ (Or.inl rfl)
  have prodL : (exercise04V4H : Set Exercise04V4) * (exercise04V4L : Set Exercise04V4) = Set.univ :=
    product _ (Or.inr rfl)
  refine ⟨?_, ?_, ?_⟩
  · rw [int, Subgroup.coe_bot, exerciseMulUnitSet]
  · rw [prodK, prodL, Set.inter_self]
  · intro all
    have mem : exercise04V4b ∈ (exercise04V4H : Set Exercise04V4) :=
      all ▸ Set.mem_univ _
    exact (by decide : exercise04V4b ∉ exercise04V4List exercise04V4a) mem

open DihedralGroup

private abbrev Exercise06D4 := DihedralGroup 4
private def exercise06HList : Finset Exercise06D4 := {1, sr 0}
private def exercise06KList : Finset Exercise06D4 := {1, sr 1}
private def exercise06LList : Finset Exercise06D4 := {1, sr 0, r 2, sr 2}

private def exercise06H : Subgroup Exercise06D4 :=
  exerciseFinsetSubgroup exercise06HList (by decide) (by decide) (by decide)
private def exercise06K : Subgroup Exercise06D4 :=
  exerciseFinsetSubgroup exercise06KList (by decide) (by decide) (by decide)
private def exercise06L : Subgroup Exercise06D4 :=
  exerciseFinsetSubgroup exercise06LList (by decide) (by decide) (by decide)

theorem exercise04DihedralProductNotSubgroup :
    let H := exercise06H
    let K := exercise06K
    (H : Set Exercise06D4) * (↑(K ⊓ ⊤) : Set Exercise06D4) = {1, sr 0, sr 1, r 1} ∧
    ¬ ∃ U : Subgroup Exercise06D4,
      (U : Set Exercise06D4) = (H : Set Exercise06D4) * (↑(K ⊓ ⊤) : Set Exercise06D4) := by
  dsimp only
  rw [inf_top_eq]
  have listed : (exercise06H : Set Exercise06D4) * (exercise06K : Set Exercise06D4) =
      {1, sr 0, sr 1, r 1} := by
    change (↑exercise06HList : Set Exercise06D4) * ↑exercise06KList = _
    rw [← Finset.coe_mul, ← show (↑({1, sr 0, sr 1, r 1} : Finset Exercise06D4) : Set Exercise06D4) =
      {1, sr 0, sr 1, r 1} by simp]
    congr 1
    decide
  refine ⟨listed, fun ⟨U, eq⟩ => ?_⟩
  rw [listed] at eq
  have rot : r (1 : ZMod 4) ∈ (U : Set Exercise06D4) := by rw [eq]; simp
  have sq : r (2 : ZMod 4) ∈ (U : Set Exercise06D4) :=
    (by decide : r (1 : ZMod 4) * r 1 = r 2) ▸ U.mul_mem rot rot
  rw [eq] at sq
  exact (by decide : r (2 : ZMod 4) ∉ ({1, sr 0, sr 1, r 1} : Set Exercise06D4)) sq

private theorem exercise06JoinFull : exercise06H ⊔ exercise06K = ⊤ := by
  apply (Subgroup.eq_top_iff' _).mpr
  intro x
  let J := exercise06H ⊔ exercise06K
  have sIn : sr (0 : ZMod 4) ∈ J := (show exercise06H ≤ J from le_sup_left) (by
    change sr (0 : ZMod 4) ∈ exercise06HList
    decide)
  have srIn : sr (1 : ZMod 4) ∈ J := (show exercise06K ≤ J from le_sup_right) (by
    change sr (1 : ZMod 4) ∈ exercise06KList
    decide)
  have rIn : r (1 : ZMod 4) ∈ J := (by decide : sr (0 : ZMod 4) * sr 1 = r 1) ▸ J.mul_mem sIn srIn
  have rotations (i : ZMod 4) : r i ∈ J := by
    rw [← ZMod.natCast_zmod_val i, ← DihedralGroup.r_one_pow]
    exact J.pow_mem rIn _
  cases x with
  | r i => exact rotations i
  | sr i => simpa only [sr_mul_r, zero_add] using J.mul_mem sIn (rotations i)

theorem exercise06JoinFailure :
    exercise06H ≤ exercise06L ∧
    exercise06H ⊔ exercise06K = ⊤ ∧
    (exercise06H : Set Exercise06D4) * exercise06K ≠
      (↑(exercise06H ⊔ exercise06K) : Set Exercise06D4) ∧
    exercise06H ⊔ (exercise06K ⊓ exercise06L) = exercise06H ∧
    (exercise06H ⊔ exercise06K) ⊓ exercise06L = exercise06L ∧
    Nat.card exercise06H = 2 ∧ Nat.card exercise06L = 4 ∧
    Nat.card (exercise06H ⊔ exercise06K : Subgroup Exercise06D4) = 8 := by
  have inc : exercise06H ≤ exercise06L :=
    (by decide : ∀ x : Exercise06D4, x ∈ exercise06HList → x ∈ exercise06LList)
  have int : exercise06K ⊓ exercise06L = ⊥ := by
    ext x
    change x ∈ exercise06KList ∧ x ∈ exercise06LList ↔ x = 1
    exact (by decide : ∀ y : Exercise06D4, y ∈ exercise06KList ∧ y ∈ exercise06LList ↔ y = 1) x
  refine ⟨inc, exercise06JoinFull, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [exercise06JoinFull, Subgroup.coe_top, ← inf_top_eq exercise06K]
    intro eq
    exact exercise04DihedralProductNotSubgroup.2 ⟨⊤, eq.symm⟩
  · rw [int, sup_bot_eq]
  · rw [exercise06JoinFull, top_inf_eq]
  · change (exercise06HList : Set Exercise06D4).ncard = 2
    rw [Set.ncard_coe_finset]
    decide
  · change (exercise06LList : Set Exercise06D4).ncard = 4
    rw [Set.ncard_coe_finset]
    decide
  · rw [exercise06JoinFull, Subgroup.card_top, DihedralGroup.nat_card]

private noncomputable def exercise07ProductCosetImage (H K : Subgroup G) :
    (H ⧸ K.subgroupOf H) ≃ (((↑) : G → G ⧸ K) '' (H : Set G) : Set (G ⧸ K)) := by
  let f : (H ⧸ K.subgroupOf H) → (((↑) : G → G ⧸ K) '' (H : Set G) : Set (G ⧸ K)) :=
    Quotient.lift (fun x : H => ⟨(x.val : G ⧸ K), x.val, x.property, rfl⟩) (fun a b rel => by
      have m : a⁻¹ * b ∈ K.subgroupOf H := QuotientGroup.leftRel_apply.mp rel
      exact Subtype.ext (QuotientGroup.eq.mpr m))
  apply Equiv.ofBijective f
  constructor
  · intro a b equality
    induction a using Quotient.inductionOn' with
    | _ a =>
      induction b using Quotient.inductionOn' with
      | _ b =>
        have eq : (a.val : G ⧸ K) = (b.val : G ⧸ K) := congrArg Subtype.val equality
        exact QuotientGroup.eq.mpr (show a.val⁻¹ * b.val ∈ K from QuotientGroup.eq.mp eq)
  · rintro ⟨x, y, hy, rfl⟩
    exact ⟨(⟨y, hy⟩ : H), rfl⟩

private theorem exercise07ProductsCard (H K : Subgroup G) :
    Nat.card ((H : Set G) * K : Set G) * Nat.card (H ⊓ K : Subgroup G) =
      Nat.card H * Nat.card K := by
  have restrictCard : Nat.card (K.subgroupOf H) = Nat.card (H ⊓ K : Subgroup G) :=
    Nat.card_congr
      { toFun := fun x => ⟨x.val.val, x.val.property, x.property⟩
        invFun := fun x => ⟨⟨x.val, x.property.1⟩, x.property.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [Subgroup.card_mul_eq_card_subgroup_mul_card_quotient, ← Nat.card_congr (exercise07ProductCosetImage H K),
    ← restrictCard, Subgroup.card_eq_card_quotient_mul_card_subgroup (K.subgroupOf H)]
  ac_rfl

private abbrev exercise07c : Exercise03S4 := Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3
private abbrev exercise07Double : Exercise03S4 := Equiv.swap 0 2 * Equiv.swap 1 3
private def exercise07CList : Finset Exercise03S4 := {1, exercise07c, exercise07Double, exercise07c⁻¹}
private def exercise07VList : Finset Exercise03S4 :=
  {1, exercise03Double, exercise07Double, Equiv.swap 0 3 * Equiv.swap 1 2}
private def exercise07C : Subgroup Exercise03S4 :=
  exerciseFinsetSubgroup exercise07CList (by decide) (by decide) (by decide)
private def exercise07V : Subgroup Exercise03S4 :=
  exerciseFinsetSubgroup exercise07VList (by decide) (by decide) (by decide)
private def exercise07Two : Finset Exercise03S4 := {1, exercise07Double}

theorem exercise07CyclicList :
    exercise07C = Subgroup.zpowers exercise07c ∧
    exercise07c ^ 2 = exercise07Double ∧ exercise07c ^ 3 = exercise07c⁻¹ ∧
    Equiv.Perm.sign exercise07c = -1 ∧ Equiv.Perm.sign exercise07c⁻¹ = -1 ∧
    Equiv.Perm.sign exercise07Double = 1 := by
  have square : exercise07c ^ 2 = exercise07Double := by decide
  refine ⟨?_, square, by decide, by decide, by decide, by decide⟩
  apply le_antisymm
  · intro x hx
    change x ∈ exercise07CList at hx
    simp only [exercise07CList, Finset.mem_insert, Finset.mem_singleton] at hx
    have hc : exercise07c ∈ Subgroup.zpowers exercise07c := Subgroup.mem_zpowers _
    rcases hx with rfl | rfl | rfl | rfl
    · exact (Subgroup.zpowers _).one_mem
    · exact hc
    · rw [← square]
      exact (Subgroup.zpowers _).pow_mem hc 2
    · exact (Subgroup.zpowers _).inv_mem hc
  · rw [Subgroup.zpowers_le]
    change exercise07c ∈ exercise07CList
    decide

theorem exercise07SameIntersections :
    ((exercise03L ⊓ exercise07C : Subgroup Exercise03S4) : Set Exercise03S4) = exercise07Two ∧
    ((exercise07V ⊓ exercise07C : Subgroup Exercise03S4) : Set Exercise03S4) = exercise07Two := by
  constructor
  · rw [Subgroup.coe_inf, exercise03LCoe]
    change (↑exercise03LList : Set Exercise03S4) ∩ ↑exercise07CList = _
    rw [← Finset.coe_inter, show exercise03LList ∩ exercise07CList = exercise07Two by decide]
  · change (↑exercise07VList : Set Exercise03S4) ∩ ↑exercise07CList = _
    rw [← Finset.coe_inter, show exercise07VList ∩ exercise07CList = exercise07Two by decide]

private theorem exercise07RelativeCard (H L : Subgroup G) (inc : H ≤ L) :
    H.relIndex L * Nat.card H = Nat.card L := by
  have card := (H.subgroupOf L).index_mul_card
  rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe inc).toEquiv] at card
  exact card

theorem exercise07IndexSplitCalculations :
    let A := exercise03L
    let V := exercise07V
    let C := exercise07C
    let S : Subgroup Exercise03S4 := ⊤
    ((A : Set Exercise03S4) * C : Set Exercise03S4).ncard = 24 ∧
    ((V : Set Exercise03S4) * C : Set Exercise03S4).ncard = 8 ∧
    ((S : Set Exercise03S4) * C : Set Exercise03S4).ncard = 24 ∧
    (V ⊓ C).relIndex (A ⊓ C) = 1 ∧ (A ⊓ C).relIndex (S ⊓ C) = 2 ∧
    V.relIndex A = 24 / 8 * (V ⊓ C).relIndex (A ⊓ C) ∧
    A.relIndex S = 24 / 24 * (A ⊓ C).relIndex (S ⊓ C) := by
  dsimp only
  have aCard : Nat.card exercise03L = 12 := by
    change (exercise03L : Set Exercise03S4).ncard = 12
    rw [exercise03LCoe, Set.ncard_coe_finset]
    decide
  have cCard : Nat.card exercise07C = 4 := by
    change (exercise07CList : Set Exercise03S4).ncard = 4
    rw [Set.ncard_coe_finset]; decide
  have vCard : Nat.card exercise07V = 4 := by
    change (exercise07VList : Set Exercise03S4).ncard = 4
    rw [Set.ncard_coe_finset]; decide
  have total : Nat.card Exercise03S4 = 24 := by
    norm_num [Exercise03S4, Nat.card_eq_fintype_card, Fintype.card_perm, Nat.factorial]
  have append (x : Subgroup Exercise03S4) :
      ((x : Set Exercise03S4) * exercise07C : Set Exercise03S4).ncard *
        Nat.card (x ⊓ exercise07C : Subgroup Exercise03S4) =
      Nat.card x * 4 := by
    have prod := exercise07ProductsCard x exercise07C
    rwa [cCard] at prod
  obtain ⟨first, second⟩ := exercise07SameIntersections
  have common : exercise07V ⊓ exercise07C = exercise03L ⊓ exercise07C :=
    SetLike.coe_injective (second.trans first.symm)
  have size : Nat.card (exercise03L ⊓ exercise07C : Subgroup Exercise03S4) = 2 := by
    change (↑(exercise03L ⊓ exercise07C) : Set Exercise03S4).ncard = 2
    rw [first, Set.ncard_coe_finset]
    decide
  have ab := append exercise03L
  have vb := append exercise07V
  rw [aCard, size] at ab
  rw [common, size, vCard] at vb
  have wholeProduct : (↑(⊤ : Subgroup Exercise03S4) : Set Exercise03S4) *
      (exercise07C : Set Exercise03S4) = Set.univ := by
    rw [Subgroup.coe_top]
    exact Set.univ_mul_of_one_mem exercise07C.one_mem
  have inc : exercise07V ≤ exercise03L := by
    intro x hx
    exact Equiv.Perm.mem_alternatingGroup.mpr
      ((by decide : ∀ p : Exercise03S4, p ∈ exercise07VList → Equiv.Perm.sign p = 1) x hx)
  have topCard : Nat.card (⊤ : Subgroup Exercise03S4) = 24 := Subgroup.card_top.trans total
  have va := exercise07RelativeCard exercise07V exercise03L inc
  have as := exercise07RelativeCard exercise03L (⊤ : Subgroup Exercise03S4) le_top
  rw [aCard, vCard] at va
  rw [aCard, topCard] at as
  have aa : (exercise07V ⊓ exercise07C).relIndex (exercise03L ⊓ exercise07C) = 1 := by
    rw [common, Subgroup.relIndex_self]
  have bb : (exercise03L ⊓ exercise07C).relIndex ((⊤ : Subgroup Exercise03S4) ⊓ exercise07C) = 2 := by
    rw [top_inf_eq]
    have eq := exercise07RelativeCard (exercise03L ⊓ exercise07C) exercise07C inf_le_right
    rw [size, cCard] at eq
    omega
  exact ⟨by omega, by omega, by rw [wholeProduct, Set.ncard_univ, total], aa, bb,
    by rw [aa]; omega, by rw [bb]; omega⟩

end

section

open scoped Pointwise

variable {G : Type*} [Group G]

-- x.grp.cosets.dedekind-law.08, the proof uses the subgroup laws only for L.
theorem exerciseSubsetDedekind (L : Subgroup G) (H K : Set G) (hHL : H ⊆ L) :
    (H * K) ∩ (L : Set G) = H * (K ∩ (L : Set G)) := by
  ext x
  constructor
  · rintro ⟨⟨h, hh, k, hk, rfl⟩, hx⟩
    have mem : h⁻¹ * (h*k) ∈ L := L.mul_mem (L.inv_mem (hHL hh)) hx
    refine ⟨h, hh, k, ⟨hk, ?_⟩, rfl⟩
    simpa using mem
  · rintro ⟨h, hh, k, ⟨hk, kl⟩, rfl⟩
    exact ⟨⟨h, hh, k, hk, rfl⟩, L.mul_mem (hHL hh) kl⟩

theorem exerciseSubsetDedekindIntegerCounterexample :
    let L : Finset ℤ := {0, 1}
    let H : Finset ℤ := {1}
    let K : Finset ℤ := {-1, 0}
    H ⊆ L ∧ H + K = {0, 1} ∧ (H + K) ∩ L = {0, 1} ∧
    K ∩ L = {0} ∧ H + (K ∩ L) = {1} ∧ (H + K) ∩ L ≠ H + (K ∩ L) := by
  decide

-- x.grp.cosets.dedekind-law.09(a), restrict an exact factorization to an intermediate subgroup.
theorem exerciseRestrictExactFactorization (H K L : Subgroup G) (hHL : H ≤ L)
    (covers : (H : Set G) * (K : Set G) = Set.univ) (trivial : H ⊓ K = ⊥) :
    (L : Set G) = (H : Set G) * ((L ⊓ K : Subgroup G) : Set G) ∧ H ⊓ (L ⊓ K) = ⊥ := by
  have law := exerciseSubsetDedekind L (H : Set G) (K : Set G) hHL
  rw [covers, Set.univ_inter, Set.inter_comm] at law
  refine ⟨law, le_antisymm ?_ bot_le⟩
  rw [← trivial]
  exact inf_le_inf_left _ inf_le_right

private theorem exerciseLeftInProduct (H K P : Subgroup G)
    (carrier : (P : Set G) = (H : Set G) * (K : Set G)) : H ≤ P := fun g hg =>
  show g ∈ (P : Set G) from carrier.symm ▸ (show g ∈ (H : Set G) * (K : Set G) from ⟨g, hg, 1, K.one_mem, mul_one _⟩)

private theorem exerciseRightInProduct (H K P : Subgroup G)
    (carrier : (P : Set G) = (H : Set G) * (K : Set G)) : K ≤ P := fun g hg =>
  show g ∈ (P : Set G) from carrier.symm ▸ (show g ∈ (H : Set G) * (K : Set G) from ⟨1, H.one_mem, g, hg, one_mul _⟩)

private theorem dedekindProductRelativeIndex (N H P : Subgroup G)
    (carrier : (P : Set G) = (N : Set G) * (H : Set G)) :
    H.relIndex P = H.relIndex N := by
  have nP := exerciseLeftInProduct N H P carrier
  have hP := exerciseRightInProduct N H P carrier
  let A := N.subgroupOf P
  let B := H.subgroupOf P
  have all : leftCosetsMet A B = Set.univ := by
    apply Set.eq_univ_of_forall
    intro q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    have mem : x.val ∈ (N : Set G) * (H : Set G) := carrier ▸ x.property
    obtain ⟨n, hn, h, hh, eq⟩ := Set.mem_mul.mp mem
    refine ⟨⟨n, nP hn⟩, hn, QuotientGroup.eq.mpr ?_⟩
    change n⁻¹ * x.val ∈ H
    rw [← eq, inv_mul_cancel_left]
    exact hh
  have size := leftCosetCount A B
  rw [all, inf_relIndex_left, Subgroup.relIndex_subgroupOf nP] at size
  exact (Nat.card_congr (Equiv.Set.univ _) ).symm.trans size

-- x.grp.cosets.dedekind-law.10(a), the relative index divides both ambient index and factor order.
theorem exerciseCoprimeProductContainment (N H P : Subgroup G) [Finite N]
    (carrier : (P : Set G) = (N : Set G) * (H : Set G))
    (coprime : H.index.Coprime (Nat.card N)) : N ≤ H := by
  have relativeIndex := dedekindProductRelativeIndex N H P carrier
  have hHP := exerciseRightInProduct N H P carrier
  have hNP := exerciseLeftInProduct N H P carrier
  have dOrder : H.relIndex P ∣ Nat.card N := relativeIndex.symm ▸ Subgroup.relIndex_dvd_card H N
  have dIndex : H.relIndex P ∣ H.index := Subgroup.relIndex_dvd_index_of_le hHP
  have done : H.relIndex P = 1 := Nat.dvd_one.mp (coprime.gcd_eq_one ▸ Nat.dvd_gcd dIndex dOrder)
  exact hNP.trans (Subgroup.relIndex_eq_one.mp done)

-- x.grp.cosets.dedekind-law.11(a), the same coprimality squeeze trivializes N ∩ M.
theorem exerciseCoprimeProductCancellation (H K N M : Subgroup G) [Finite N] [Finite M]
    (carrier : (M : Set G) = (H : Set G) * (K : Set G))
    (coprimeH : (Nat.card N).Coprime (Nat.card H))
    (coprimeK : (Nat.card N).Coprime (Nat.card K))
    (products : (H : Set G) * (N : Set G) = (K : Set G) * (N : Set G)) : H = K := by
  have productCard := productCountWithIntersection H K
  rw [← carrier] at productCard
  change Nat.card M * Nat.card (H ⊓ K : Subgroup G) = Nat.card H * Nat.card K at productCard
  have hHM := exerciseLeftInProduct H K M carrier
  have hKM := exerciseRightInProduct H K M carrier
  have dM : Nat.card M ∣ Nat.card H * Nat.card K := ⟨_, productCard.symm⟩
  have coprimeM : (Nat.card N).Coprime (Nat.card M) :=
    ((Nat.coprime_mul_iff_right).mpr ⟨coprimeH, coprimeK⟩).of_dvd_right dM
  have dN : Nat.card (N ⊓ M : Subgroup G) ∣ Nat.card N :=
    Subgroup.card_dvd_of_le (show N ⊓ M ≤ N from inf_le_left)
  have dNM : Nat.card (N ⊓ M : Subgroup G) ∣ Nat.card M :=
    Subgroup.card_dvd_of_le (show N ⊓ M ≤ M from inf_le_right)
  have eqOne : Nat.card (N ⊓ M : Subgroup G) = 1 :=
    Nat.dvd_one.mp (coprimeM.gcd_eq_one ▸ Nat.dvd_gcd dN dNM)
  have trivial : N ⊓ M = ⊥ := Subgroup.card_eq_one.mp eqOne
  have meetH : ((H : Set G) * (N : Set G)) ∩ (M : Set G) = H := by
    rw [exerciseSubsetDedekind M (H : Set G) (N : Set G) hHM,
      ← Subgroup.coe_inf, trivial]
    simp
  have meetK : ((K : Set G) * (N : Set G)) ∩ (M : Set G) = K := by
    rw [exerciseSubsetDedekind M (K : Set G) (N : Set G) hKM,
      ← Subgroup.coe_inf, trivial]
    simp
  apply le_antisymm
  · intro h hh
    have mem : h ∈ (H : Set G) * (N : Set G) := ⟨h, hh, 1, N.one_mem, mul_one _⟩
    change h ∈ (K : Set G)
    exact meetK ▸ ⟨products ▸ mem, hHM hh⟩
  · intro k hk
    have mem : k ∈ (K : Set G) * (N : Set G) := ⟨k, hk, 1, N.one_mem, mul_one _⟩
    change k ∈ (H : Set G)
    exact meetH ▸ ⟨products.symm ▸ mem, hKM hk⟩

end

section

open scoped Pointwise

variable {G : Type*} [Group G]

-- x.grp.cosets.dedekind-law.12, any failure must have three strict inclusions.
theorem exerciseModularJoinNeedsOrderEight [Finite G] (H K L : Subgroup G) (incl : H ≤ L)
    (fails : H ⊔ (K ⊓ L) ≠ (H ⊔ K) ⊓ L) : 8 ≤ Nat.card G := by
  have HneL : H ≠ L := by
    intro eq
    subst L
    exact fails (by simp)
  have LneTop : L ≠ ⊤ := by
    intro eq
    subst L
    exact fails (by simp)
  have HneBot : H ≠ ⊥ := by
    intro eq
    subst H
    exact fails (by simp)
  have oneH : Nat.card H ≠ 1 := fun eq => HneBot (Subgroup.card_eq_one.mp eq)
  have oneRel : H.relIndex L ≠ 1 := fun eq => HneL (le_antisymm incl (Subgroup.relIndex_eq_one.mp eq))
  have oneL : L.index ≠ 1 := fun eq => LneTop (Subgroup.index_eq_one.mp eq)
  have twoH : 2 ≤ Nat.card H := by have := Nat.card_pos (α := H); omega
  have twoRel : 2 ≤ H.relIndex L := by
    have hp : 0 < H.relIndex L := (H.subgroupOf L).index_pos
    omega
  have twoL : 2 ≤ L.index := by have := L.index_pos; omega
  have total : Nat.card H * (H.relIndex L * L.index) = Nat.card G := by
    rw [Subgroup.relIndex_mul_index incl, H.card_mul_index]
  exact (Nat.mul_le_mul twoH (Nat.mul_le_mul twoRel twoL)).trans_eq total

-- x.grp.cosets.dedekind-law.13(a), commuting elements make all subgroup products commute.
theorem exerciseAbelianSubgroupsPermute {A : Type*} [CommGroup A] (H K : Subgroup A) :
    (H : Set A) * (K : Set A) = (K : Set A) * (H : Set A) := mul_comm _ _

-- A commuting pair has a product subgroup with exactly the product as carrier.
theorem exercisePermutingProductIsJoin (H K : Subgroup G)
    (permute : (H : Set G) * (K : Set G) = (K : Set G) * (H : Set G)) :
    ((H ⊔ K : Subgroup G) : Set G) = (H : Set G) * (K : Set G) := by
  let L : Subgroup G :=
    { carrier := (H : Set G) * (K : Set G)
      one_mem' := ⟨1, H.one_mem, 1, K.one_mem, one_mul 1⟩
      inv_mem' := by
        rintro x ⟨h, hh, k, hk, rfl⟩
        rw [permute]
        exact ⟨k⁻¹, K.inv_mem hk, h⁻¹, H.inv_mem hh, (mul_inv_rev h k).symm⟩
      mul_mem' := by
        rintro _ _ ⟨a, ha, b, hb, rfl⟩ ⟨c, hc, d, hd, rfl⟩
        have bc : b*c ∈ (K : Set G) * (H : Set G) := ⟨b, hb, c, hc, rfl⟩
        rw [← permute] at bc
        obtain ⟨e, he, f, hf, eq⟩ := bc
        refine ⟨a*e, H.mul_mem ha he, f*d, K.mul_mem hf hd, ?_⟩
        change e * f = b * c at eq
        simpa only [mul_assoc] using congrArg (fun z => a*z*d) eq }
  rw [Subgroup.sup_eq_closure_mul H K]
  change ((Subgroup.closure (L : Set G) : Subgroup G) : Set G) = (L : Set G)
  rw [Subgroup.closure_eq]

-- x.grp.cosets.dedekind-law.13(b), apply the product identity after identifying both joins.
theorem exercisePermutingSubgroupsGiveModularJoins
    (permute : ∀ H K : Subgroup G, (H : Set G) * (K : Set G) = (K : Set G) * (H : Set G))
    (H K L : Subgroup G) (incl : H ≤ L) : H ⊔ (K ⊓ L) = (H ⊔ K) ⊓ L := by
  apply SetLike.coe_injective
  rw [Subgroup.coe_inf, exercisePermutingProductIsJoin H K (permute H K),
    exercisePermutingProductIsJoin H (K ⊓ L) (permute H (K ⊓ L)), (dedekindByChasingAnElement H K L incl).1]

-- x.grp.cosets.dedekind-law.13(c), S₃ is too small to contain the strict chain required for failure.
theorem exerciseS3ModularJoins (H K L : Subgroup (Equiv.Perm (Fin 3))) (incl : H ≤ L) :
    H ⊔ (K ⊓ L) = (H ⊔ K) ⊓ L := by
  by_contra fails
  have size := exerciseModularJoinNeedsOrderEight H K L incl fails
  rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin] at size
  exact (by decide : ¬ 8 ≤ (3 : ℕ).factorial) size

end

section

private abbrev ExerciseDedekindS3 := Equiv.Perm (Fin 3)
private def exerciseDedekindS3t12 : ExerciseDedekindS3 := Equiv.swap 0 1
private def exerciseDedekindS3t13 : ExerciseDedekindS3 := Equiv.swap 0 2
private def exerciseDedekindS3r : ExerciseDedekindS3 := List.formPerm [0, 1, 2]
private def exerciseDedekindS3H : Finset ExerciseDedekindS3 := {1, exerciseDedekindS3t12}
private def exerciseDedekindS3K : Finset ExerciseDedekindS3 := {1, exerciseDedekindS3t13}
private def exerciseDedekindS3N : Finset ExerciseDedekindS3 := {1, exerciseDedekindS3r, exerciseDedekindS3r ^ 2}

-- Exercises 10(b), 11(b), and 13(c), the actual S₃ products in both orders.
theorem exerciseDedekindS3Products :
    exerciseDedekindS3K * exerciseDedekindS3H =
      {1, exerciseDedekindS3t12, exerciseDedekindS3t13, exerciseDedekindS3r} ∧
    exerciseDedekindS3H * exerciseDedekindS3K =
      {1, exerciseDedekindS3t12, exerciseDedekindS3t13, exerciseDedekindS3r ^ 2} ∧
    exerciseDedekindS3K * exerciseDedekindS3H ≠ exerciseDedekindS3H * exerciseDedekindS3K ∧
    exerciseDedekindS3H ≠ exerciseDedekindS3K ∧
    exerciseDedekindS3H.card = 2 ∧ exerciseDedekindS3K.card = 2 ∧ exerciseDedekindS3N.card = 3 ∧
    exerciseDedekindS3H * exerciseDedekindS3N = Finset.univ ∧
    exerciseDedekindS3K * exerciseDedekindS3N = Finset.univ ∧
    exerciseDedekindS3N ∩ (exerciseDedekindS3H * exerciseDedekindS3K) =
      {1, exerciseDedekindS3r ^ 2} ∧ ((exerciseDedekindS3K * exerciseDedekindS3H).card = 4) ∧
    ¬ ((exerciseDedekindS3K * exerciseDedekindS3H).card ∣ Fintype.card ExerciseDedekindS3) := by
  decide

-- Exercise 11(c), one vacuous factor and two equal factors in C₂.
theorem exerciseDedekindTwoGroupCounterexample :
    let G : Finset (ZMod 2) := Finset.univ
    let H : Finset (ZMod 2) := {0}
    H + G = G ∧ G + G = G ∧ H.card = 1 ∧ G.card = 2 ∧ H ≠ G := by decide

private abbrev ExerciseDedekindS4 := Equiv.Perm (Fin 4)
private def exerciseDedekindS4c : ExerciseDedekindS4 := List.formPerm [0, 1, 2]
private def exerciseDedekindS4r : ExerciseDedekindS4 := List.formPerm [0, 1, 2, 3]
private def exerciseDedekindS4s : ExerciseDedekindS4 := Equiv.swap 0 2
private def exerciseDedekindS4C : Finset ExerciseDedekindS4 :=
  (Finset.range 3).image (exerciseDedekindS4c ^ ·)
private def exerciseDedekindS4D : Finset ExerciseDedekindS4 :=
  (Finset.range 4).image (exerciseDedekindS4r ^ ·) ∪
  (Finset.range 4).image (fun i => exerciseDedekindS4r ^ i * exerciseDedekindS4s)
private def exerciseDedekindS4V : Finset ExerciseDedekindS4 :=
  {1, Equiv.swap 0 2 * Equiv.swap 1 3, Equiv.swap 0 1 * Equiv.swap 2 3,
    Equiv.swap 0 3 * Equiv.swap 1 2}

-- Exercise 9(b), the square group intersects A₄ and the fourth point stabilizer as listed.
theorem exerciseDedekindS4Restrict :
    exerciseDedekindS4C.card = 3 ∧ exerciseDedekindS4D.card = 8 ∧
    (exerciseDedekindS4C ∩ exerciseDedekindS4D) = {1} ∧
    exerciseDedekindS4C * exerciseDedekindS4D = Finset.univ ∧
    (exerciseDedekindS4D.filter fun g => Equiv.Perm.sign g = 1) = exerciseDedekindS4V ∧
    (exerciseDedekindS4D.filter fun g => g 3 = 3) = {1, exerciseDedekindS4s} ∧
    (exerciseDedekindS4C * exerciseDedekindS4V).card = 12 ∧
    (exerciseDedekindS4C * ({1, exerciseDedekindS4s} : Finset ExerciseDedekindS4)).card = 6 := by
  decide

end

section

variable {α : Type*} [Lattice α]

private def exerciseJoinModular (α : Type*) [Lattice α] : Prop :=
  ∀ X A B : α, X ≤ A → (X ⊔ B) ⊓ A = X ⊔ (B ⊓ A)

-- x.grp.cosets.dedekind-law.14(c), the intersection of different covers is covered by each.
theorem exerciseModularIntersectCovers (modular : exerciseJoinModular α) {A B C : α}
    (hA : A ⋖ C) (hB : B ⋖ C) (different : A ≠ B) : A ⊓ B ⋖ A := by
  have notLe : ¬ A ≤ B := by
    intro inc
    have strictly : A < B := lt_of_le_of_ne inc different
    exact hA.2 strictly hB.lt
  apply covBy_iff_lt_and_eq_or_eq.mpr
  refine ⟨lt_of_le_of_ne inf_le_left (fun eq => notLe (eq ▸ inf_le_right)), ?_⟩
  intro X lower upper
  have recovers : (X ⊔ B) ⊓ A = X := by
    rw [modular X A B upper, inf_comm B A, sup_eq_left.mpr lower]
  have casesJoin := (covBy_iff_lt_and_eq_or_eq.mp hB).2 (X ⊔ B)
    le_sup_right (sup_le (upper.trans hA.le) hB.le)
  rcases casesJoin with b | c
  · left
    rw [b, inf_comm] at recovers
    exact recovers.symm
  · right
    rw [c, inf_eq_right.mpr hA.le] at recovers
    exact recovers.symm

/-- A saturated chain from X to its endpoint, recording its length. -/
inductive ExerciseCoverChain (X : α) : α → ℕ → Prop
  | nil : ExerciseCoverChain X X 0
  | snoc {Y Z : α} {n : ℕ} : ExerciseCoverChain X Y n → Y ⋖ Z → ExerciseCoverChain X Z (n+1)

private theorem exerciseCoverChainLe {X Y : α} {n : ℕ} (h : ExerciseCoverChain X Y n) : X ≤ Y := by
  induction h with
  | nil => exact le_rfl
  | snoc _ cov ih => exact ih.trans cov.le

private theorem exerciseCoverChainPos {X Y : α} {n : ℕ} (h : ExerciseCoverChain X Y (n+1)) :
    X < Y := by
  cases h with
  | snoc chain cov => exact (exerciseCoverChainLe chain).trans_lt cov.lt

private theorem exerciseCoverChainExists [Finite α] {X Y : α} (hXY : X ≤ Y) :
    ∃ n, ExerciseCoverChain X Y n := by
  revert hXY
  refine WellFounded.induction (C := fun y => X ≤ y → ∃ n, ExerciseCoverChain X y n) wellFounded_lt Y ?_
  intro Y ih hXY
  by_cases eq : X = Y
  · subst Y
    exact ⟨0, .nil⟩
  · obtain ⟨Z, xz, zy⟩ := exists_le_covBy_of_lt (lt_of_le_of_ne hXY eq)
    obtain ⟨n, chain⟩ := ih Z zy.lt xz
    exact ⟨n+1, .snoc chain zy⟩

-- x.grp.cosets.dedekind-law.14(c), compare the penultimate elements, then append them to a chain
-- up to their common intersection. Strong induction applies at the shorter lengths.
theorem exerciseModularChainLengths [Finite α] (modular : exerciseJoinModular α)
    {X Y : α} {m n : ℕ} (left : ExerciseCoverChain X Y m) (right : ExerciseCoverChain X Y n) :
    m = n := by
  induction m using Nat.strong_induction_on generalizing X Y n with
  | ind m ih =>
    cases left with
    | nil =>
      cases n with
      | zero => rfl
      | succ n => exact (lt_irrefl X (exerciseCoverChainPos right)).elim
    | @snoc A Y k initial covA =>
      cases right with
      | nil =>
        exact (lt_irrefl X ((exerciseCoverChainLe initial).trans_lt covA.lt)).elim
      | @snoc B _ j other covB =>
        by_cases eq : A = B
        · subst B
          exact congrArg Nat.succ (ih k (Nat.lt_succ_self k) initial other)
        · let D := A ⊓ B
          have hdA : D ⋖ A := exerciseModularIntersectCovers modular covA covB eq
          have hdB : D ⋖ B := by
            change A ⊓ B ⋖ B
            exact inf_comm B A ▸ exerciseModularIntersectCovers modular covB covA (Ne.symm eq)
          have xD : X ≤ D := le_inf (exerciseCoverChainLe initial) (exerciseCoverChainLe other)
          obtain ⟨d, base⟩ := exerciseCoverChainExists xD
          have leftLength := ih k (Nat.lt_succ_self k) initial (.snoc base hdA)
          have shorter : d+1 < k+1 := by omega
          have rightLength := ih (d+1) shorter (.snoc base hdB) other
          omega

theorem exerciseFiniteModularSubgroupChains {G : Type*} [Group G] [Finite G]
    (modular : ∀ X A B : Subgroup G, X ≤ A → (X ⊔ B) ⊓ A = X ⊔ (B ⊓ A))
    {X Y : Subgroup G} {m n : ℕ} (left : ExerciseCoverChain X Y m)
    (right : ExerciseCoverChain X Y n) : m = n :=
  exerciseModularChainLengths modular left right

end

section

private def exerciseDedekindClosedFinsets {G : Type*} [Group G] [DecidableEq G] [Fintype G] :
    Finset (Finset G) :=
  Finset.univ.powerset.filter fun S => 1 ∈ S ∧ S * S = S ∧ S⁻¹ = S

private abbrev ExerciseDedekindQ8 := QuaternionGroup 2
private def exerciseDedekindQi : ExerciseDedekindQ8 := QuaternionGroup.a 1
private def exerciseDedekindQj : ExerciseDedekindQ8 := QuaternionGroup.xa 0
private def exerciseDedekindQk : ExerciseDedekindQ8 := exerciseDedekindQi * exerciseDedekindQj
private def exerciseDedekindQCenter : Finset ExerciseDedekindQ8 := {1, QuaternionGroup.a 2}
private def exerciseDedekindQPowers (x : ExerciseDedekindQ8) : Finset ExerciseDedekindQ8 :=
  (Finset.range 4).image (x ^ ·)
private def exerciseDedekindQProperCyclic : Finset (Finset ExerciseDedekindQ8) :=
  {exerciseDedekindQPowers exerciseDedekindQi, exerciseDedekindQPowers exerciseDedekindQj,
    exerciseDedekindQPowers exerciseDedekindQk}

-- x.grp.cosets.dedekind-law.13(a), enumerate exactly the six written subgroup carriers.
theorem exerciseDedekindQ8SubgroupList :
    exerciseDedekindClosedFinsets (G := ExerciseDedekindQ8) =
      insert {1} (insert exerciseDedekindQCenter (insert Finset.univ exerciseDedekindQProperCyclic)) := by
  decide +kernel

-- x.grp.cosets.dedekind-law.13(a), the incomparable cyclic subgroups intersect in the center
-- and multiply to Q₈ in both orders; the comparable cases are plain subgroup absorption.
theorem exerciseDedekindQ8Products :
    ∀ A ∈ exerciseDedekindQProperCyclic, ∀ B ∈ exerciseDedekindQProperCyclic,
      A ≠ B → A ∩ B = exerciseDedekindQCenter ∧ A * B = Finset.univ ∧ B * A = Finset.univ := by
  decide +kernel

private abbrev ExerciseDedekindD4 := DihedralGroup 4
private def exerciseDedekindDr : ExerciseDedekindD4 := DihedralGroup.r 1
private def exerciseDedekindDs : ExerciseDedekindD4 := DihedralGroup.sr 0
private def exerciseDedekindDH : Finset ExerciseDedekindD4 := {1, exerciseDedekindDs}
private def exerciseDedekindDK : Finset ExerciseDedekindD4 := {1, exerciseDedekindDs * exerciseDedekindDr}
private def exerciseDedekindDL : Finset ExerciseDedekindD4 :=
  {1, exerciseDedekindDr ^ 2, exerciseDedekindDs, exerciseDedekindDs * exerciseDedekindDr ^ 2}

-- Exercises 12 and 13(a), the pentagon carriers and both exact noncommuting products.
theorem exerciseDedekindD4PentagonCalculations :
    exerciseDedekindDH ⊂ exerciseDedekindDL ∧ exerciseDedekindDH.card = 2 ∧ exerciseDedekindDL.card = 4 ∧
    exerciseDedekindDK ∩ exerciseDedekindDL = {1} ∧
    exerciseDedekindDH * exerciseDedekindDK =
      {1, exerciseDedekindDs, exerciseDedekindDs * exerciseDedekindDr, exerciseDedekindDr} ∧
    exerciseDedekindDK * exerciseDedekindDH =
      {1, exerciseDedekindDs, exerciseDedekindDs * exerciseDedekindDr, exerciseDedekindDr ^ 3} ∧
    exerciseDedekindDH * exerciseDedekindDK ≠ exerciseDedekindDK * exerciseDedekindDH ∧
    exerciseDedekindDs * (exerciseDedekindDs * exerciseDedekindDr) = exerciseDedekindDr := by
  decide

private abbrev exerciseDedekindFinsetCover {G : Type*} [Group G] [DecidableEq G] [Fintype G]
    (H K : Finset G) : Prop :=
  H ⊂ K ∧ ∀ L ∈ exerciseDedekindClosedFinsets, ¬ (H ⊂ L ∧ L ⊂ K)

-- Exercise 14(a), every order-two subgroup in D₄ extends to one of order four.
theorem exerciseDedekindD4OrderTwoExtends :
    ∀ H ∈ exerciseDedekindClosedFinsets (G := ExerciseDedekindD4), H.card = 2 →
      ∃ L ∈ exerciseDedekindClosedFinsets (G := ExerciseDedekindD4), H ⊂ L ∧ L.card = 4 := by
  decide +kernel


private def exerciseDedekindSubgroupFromFinset {G : Type*} [Group G] [DecidableEq G] [Fintype G]
    (S : Finset G) (closed : S ∈ exerciseDedekindClosedFinsets) : Subgroup G where
  carrier := S
  one_mem' := (Finset.mem_filter.mp closed).2.1
  mul_mem' := by
    intro x y hx hy
    change x*y ∈ S
    rw [← (Finset.mem_filter.mp closed).2.2.1]
    exact Finset.mem_mul.mpr ⟨x, hx, y, hy, rfl⟩
  inv_mem' := by
    intro x hx
    change x⁻¹ ∈ S
    rw [← (Finset.mem_filter.mp closed).2.2.2]
    simpa using hx

private def exerciseDedekindDHSubgroup : Subgroup ExerciseDedekindD4 :=
  exerciseDedekindSubgroupFromFinset exerciseDedekindDH (by decide)
private def exerciseDedekindDKSubgroup : Subgroup ExerciseDedekindD4 :=
  exerciseDedekindSubgroupFromFinset exerciseDedekindDK (by decide)
private def exerciseDedekindDLSubgroup : Subgroup ExerciseDedekindD4 :=
  exerciseDedekindSubgroupFromFinset exerciseDedekindDL (by decide)

-- Exercise 12, the named pentagon gives distinct subgroup joins.
theorem exerciseDedekindD4PentagonJoinWitness :
    exerciseDedekindDHSubgroup ≤ exerciseDedekindDLSubgroup ∧
    exerciseDedekindDHSubgroup ⊔ (exerciseDedekindDKSubgroup ⊓ exerciseDedekindDLSubgroup) =
      exerciseDedekindDHSubgroup ∧
    (exerciseDedekindDHSubgroup ⊔ exerciseDedekindDKSubgroup) ⊓ exerciseDedekindDLSubgroup =
      exerciseDedekindDLSubgroup ∧ exerciseDedekindDHSubgroup ≠ exerciseDedekindDLSubgroup := by
  have inclFin : exerciseDedekindDH ⊂ exerciseDedekindDL := by decide
  have incl : exerciseDedekindDHSubgroup ≤ exerciseDedekindDLSubgroup := inclFin.le
  have inter : exerciseDedekindDKSubgroup ⊓ exerciseDedekindDLSubgroup = ⊥ := by
    ext x
    change x ∈ exerciseDedekindDK ∧ x ∈ exerciseDedekindDL ↔ x = 1
    rw [← Finset.mem_inter, show exerciseDedekindDK ∩ exerciseDedekindDL = {1} by decide]
    exact Finset.mem_singleton
  let J := exerciseDedekindDHSubgroup ⊔ exerciseDedekindDKSubgroup
  have sJ : exerciseDedekindDs ∈ J := (show exerciseDedekindDHSubgroup ≤ J from le_sup_left) (by
    change exerciseDedekindDs ∈ exerciseDedekindDH
    decide)
  have srJ : exerciseDedekindDs * exerciseDedekindDr ∈ J := (show exerciseDedekindDKSubgroup ≤ J from le_sup_right) (by
    change exerciseDedekindDs * exerciseDedekindDr ∈ exerciseDedekindDK
    decide)
  have rJ : exerciseDedekindDr ∈ J := by
    simpa [show exerciseDedekindDs * (exerciseDedekindDs * exerciseDedekindDr) =
      exerciseDedekindDr by decide] using J.mul_mem sJ srJ
  have twists (i : ZMod 4) : DihedralGroup.r i ∈ J := by
    have := J.pow_mem rJ i.val
    rwa [exerciseDedekindDr, DihedralGroup.r_one_pow, ZMod.natCast_zmod_val] at this
  have top : J = ⊤ := by
    apply top_le_iff.mp
    rintro (i | i) _
    · exact twists i
    · simpa [exerciseDedekindDs] using J.mul_mem sJ (twists i)
  have ne : exerciseDedekindDHSubgroup ≠ exerciseDedekindDLSubgroup := by
    intro eq
    have re : exerciseDedekindDr ^ 2 ∈ exerciseDedekindDLSubgroup := by
      change exerciseDedekindDr ^ 2 ∈ exerciseDedekindDL
      decide
    have missing : exerciseDedekindDr ^ 2 ∉ exerciseDedekindDHSubgroup := by
      change exerciseDedekindDr ^ 2 ∉ exerciseDedekindDH
      decide
    exact missing (eq.symm ▸ re)
  exact ⟨incl, by rw [inter, sup_bot_eq], by change J ⊓ _ = _; rw [top, top_inf_eq], ne⟩

end

section

open Subgroup
open scoped Pointwise

variable {G : Type*} [Group G]

-- Exercise 11(a), the alternative last step by counting both finite product sets.
theorem exerciseCoprimeProductCancellationFinishByCounting
    (H K N : Subgroup G) [Finite H] [Finite K] [Finite N]
    (inc : H ≤ K) (hn : (Nat.card N).Coprime (Nat.card H))
    (kn : (Nat.card N).Coprime (Nat.card K))
    (products : (H : Set G) * (N : Set G) = (K : Set G) * (N : Set G)) : H = K := by
  have trivial (A : Subgroup G) (co : (Nat.card N).Coprime (Nat.card A)) : A ⊓ N = ⊥ := by
    have dA := card_dvd_of_le (inf_le_left : A ⊓ N ≤ A)
    have dN := card_dvd_of_le (inf_le_right : A ⊓ N ≤ N)
    exact card_eq_one.mp (Nat.dvd_one.mp (co.gcd_eq_one ▸ Nat.dvd_gcd dN dA))
  have countH := productCountWithIntersection H N
  have countK := productCountWithIntersection K N
  rw [trivial H hn, card_bot, mul_one, products] at countH
  rw [trivial K kn, card_bot, mul_one] at countK
  have eq := Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := ↥N)) (countH.symm.trans countK)
  exact eq_of_le_of_card_ge inc (le_of_eq eq.symm)

end

section

open scoped Pointwise

private def exerciseDedekindOrderTable (G : Type*) [Group G] [DecidableEq G] [Fintype G] :
    Finset (ℕ × ℕ) :=
  let family := exerciseDedekindClosedFinsets (G := G)
  ((family.product family).filter (fun (p : Finset G × Finset G) => exerciseDedekindFinsetCover p.1 p.2)).image
    (fun p => (p.1.card, p.2.card))

-- Exercise 14(a), the covers in Q₈ and D₄ of each possible order.
theorem exerciseDedekindOrderEightCoverTables :
    exerciseDedekindOrderTable ExerciseDedekindQ8 = {(1,2), (2,4), (4,8)} ∧
    exerciseDedekindOrderTable ExerciseDedekindD4 = {(1,2), (2,4), (4,8)} := by
  decide +kernel

end

section

private def exerciseDedekindFilteredOrderTable (G : Type*) [Group G] [DecidableEq G] [Fintype G] :
    Finset (ℕ × ℕ) :=
  let family := (Finset.univ : Finset G).powerset.filter fun S =>
    1 ∈ S ∧ S.card ∣ Fintype.card G ∧ S * S = S ∧ S⁻¹ = S
  ((family ×ˢ family).filter (fun (h,k) => h ⊂ k ∧
    (family.filter (fun L => h ⊂ L ∧ L ⊂ k)) = ∅)).image (fun (h,k) => (h.card, k.card))

-- Exercise 14(a), the covers of the divisor lattice for the cyclic group of order 12.
theorem exerciseDedekindCyclicTwelveCoverTable :
    exerciseDedekindFilteredOrderTable (Multiplicative (ZMod 12)) =
      {(1,2), (1,3), (2,4), (2,6), (3,6), (4,12), (6,12)} := by
  decide +kernel

-- Exercise 14(a), the covers in A₄, including the direct cover of an order-three subgroup.
theorem exerciseDedekindA4CoverTable :
    exerciseDedekindFilteredOrderTable (alternatingGroup (Fin 4)) =
      {(1,2), (1,3), (2,4), (3,12), (4,12)} := by
  decide +kernel

end

section

open scoped Pointwise

private def exerciseDedekindSetSubgroup (S : Finset ExerciseDedekindS4)
    (e : 1 ∈ S) (mulClosed : S*S = S) (invClosed : S⁻¹ = S) : Subgroup ExerciseDedekindS4 where
  carrier := S
  one_mem' := e
  mul_mem' := by
    intro x y hx hy
    change x*y ∈ S
    rw [← mulClosed]
    exact Finset.mem_mul.mpr ⟨x, hx, y, hy, rfl⟩
  inv_mem' := by
    intro x hx
    change x⁻¹ ∈ S
    rw [← invClosed]
    simpa using hx

private def exerciseDedekindA4HFinset : Finset ExerciseDedekindS4 :=
  {1, Equiv.swap 0 1 * Equiv.swap 2 3}

private def exerciseDedekindA4H : Subgroup ExerciseDedekindS4 :=
  exerciseDedekindSetSubgroup exerciseDedekindA4HFinset (by decide) (by decide) (by decide)
private def exerciseDedekindA4K : Subgroup ExerciseDedekindS4 :=
  exerciseDedekindSetSubgroup exerciseDedekindS4C (by decide) (by decide) (by decide)
private def exerciseDedekindA4L : Subgroup ExerciseDedekindS4 :=
  exerciseDedekindSetSubgroup exerciseDedekindS4V (by decide) (by decide) (by decide)

-- x.grp.cosets.dedekind-law.14(b), the specified involution and 3-cycle generate A₄:
-- their join is even, has order a multiple of 6, and cannot have order 6.
theorem exerciseDedekindA4NonmodularWitness :
    exerciseDedekindA4H ≤ exerciseDedekindA4L ∧
    exerciseDedekindA4H ⊔ (exerciseDedekindA4K ⊓ exerciseDedekindA4L) = exerciseDedekindA4H ∧
    (exerciseDedekindA4H ⊔ exerciseDedekindA4K) ⊓ exerciseDedekindA4L = exerciseDedekindA4L ∧
    exerciseDedekindA4H ≠ exerciseDedekindA4L := by
  let A := alternatingGroup (Fin 4)
  let H := exerciseDedekindA4H
  let K := exerciseDedekindA4K
  let L := exerciseDedekindA4L
  let J := H ⊔ K
  have incl : H ≤ L := (show exerciseDedekindA4HFinset ⊆ exerciseDedekindS4V by decide)
  have he : H ≤ A := by
    intro x hx
    apply Equiv.Perm.mem_alternatingGroup.mpr
    exact (by decide : ∀ g ∈ exerciseDedekindA4HFinset, Equiv.Perm.sign g = 1) x hx
  have ke : K ≤ A := by
    intro x hx
    apply Equiv.Perm.mem_alternatingGroup.mpr
    exact (by decide : ∀ g ∈ exerciseDedekindS4C, Equiv.Perm.sign g = 1) x hx
  have le : L ≤ A := by
    intro x hx
    apply Equiv.Perm.mem_alternatingGroup.mpr
    exact (by decide : ∀ g ∈ exerciseDedekindS4V, Equiv.Perm.sign g = 1) x hx
  have joinLe : J ≤ A := sup_le he ke
  have two : Nat.card H = 2 := (Nat.card_eq_finsetCard exerciseDedekindA4HFinset).trans (by decide)
  have three : Nat.card K = 3 := (Nat.card_eq_finsetCard exerciseDedekindS4C).trans (by decide)
  have twelve : Nat.card A = 12 := by rw [nat_card_alternatingGroup, Nat.card_fin]; decide
  have d2 : 2 ∣ Nat.card J := two ▸ Subgroup.card_dvd_of_le (show H ≤ J from le_sup_left)
  have d3 : 3 ∣ Nat.card J := three ▸ Subgroup.card_dvd_of_le (show K ≤ J from le_sup_right)
  have d6 : 6 ∣ Nat.card J := (by decide : (2 : ℕ).Coprime 3).mul_dvd_of_dvd_of_dvd d2 d3
  have d12 : Nat.card J ∣ 12 := twelve ▸ Subgroup.card_dvd_of_le joinLe
  have nz : 0 < Nat.card J := Nat.card_pos
  have size := Nat.le_of_dvd (by decide : 0 < 12) d12
  have exactly : Nat.card J = 12 := by
    have exception : Nat.card J ≠ 6 := fun eq =>
      Arche.Lessons.Cosets.Lagrange.a4HasNoSubgroupOfOrderSix (J.subgroupOf A) ((Nat.card_congr (Subgroup.subgroupOfEquivOfLe joinLe).toEquiv).trans eq)
    omega
  have joinEq : J = A := Subgroup.eq_of_le_of_card_ge joinLe (exactly.trans twelve.symm).ge
  have meet : K ⊓ L = ⊥ := by
    ext x
    change x ∈ exerciseDedekindS4C ∧ x ∈ exerciseDedekindS4V ↔ x = 1
    rw [← Finset.mem_inter, show exerciseDedekindS4C ∩ exerciseDedekindS4V = {1} by decide]
    exact Finset.mem_singleton
  have four : Nat.card L = 4 := (Nat.card_eq_finsetCard exerciseDedekindS4V).trans (by decide)
  refine ⟨incl, ?_, ?_, ?_⟩
  · change H ⊔ (K ⊓ L) = H
    rw [meet, sup_bot_eq]
  · change J ⊓ L = L
    rw [joinEq, inf_eq_right.mpr le]
  · intro eq
    exact (by decide : (2 : ℕ) ≠ 4) (two.symm.trans ((congrArg (fun U : Subgroup ExerciseDedekindS4 => Nat.card U) eq).trans four))

end

end Arche.Lessons.Cosets.DedekindLaw
