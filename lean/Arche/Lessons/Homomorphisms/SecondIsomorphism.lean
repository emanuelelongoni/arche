import Mathlib.Data.ZMod.QuotientGroup
import Arche.Lessons.Homomorphisms.FirstIsomorphism
import Arche.Lessons.Cosets.SubgroupProducts
import Arche.Lessons.Cosets.DedekindLaw

namespace Arche.Lessons.Homomorphisms.SecondIsomorphism

open Arche.Lessons.Homomorphisms.KernelsAndProjections
open Arche.Lessons.Homomorphisms.FirstIsomorphism
open scoped Pointwise

section Projection
variable {G : Type*} [Group G]

-- restriction-of-projection.proof-kernel-and-preimage
def restrictedProjection (H N : Subgroup G) [N.Normal] : H →* G ⧸ N :=
  (canonicalProjection N).comp H.subtype

theorem restrictedProjectionKernel (H N : Subgroup G) [N.Normal] :
    (restrictedProjection H N).ker = N.comap H.subtype := by
  ext h
  change canonicalProjection N (h : G) = 1 ↔ (h : G) ∈ N
  change (h : G) ∈ (canonicalProjection N).ker ↔ (h : G) ∈ N
  rw [canonicalProjection_kernel]

theorem restrictedProjectionRange (H N : Subgroup G) [N.Normal] :
    ((restrictedProjection H N).range : Set (G ⧸ N)) = (canonicalProjection N) '' (H : Set G) := by
  ext q
  exact ⟨fun ⟨x,e⟩ => ⟨x,x.property,e⟩,fun ⟨x,hx,e⟩ => ⟨⟨x,hx⟩,e⟩⟩

theorem reimageOfRestrictedProjection (H N : Subgroup G) [N.Normal] :
    (canonicalProjection N) ⁻¹' ((restrictedProjection H N).range : Set (G ⧸ N)) =
      (H : Set G) * (N : Set G) := by
  rw [restrictedProjectionRange, preimageImageRightKernel, canonicalProjection_kernel]

theorem normalProductPermutesByProjection (H N : Subgroup G) [N.Normal] :
    (H : Set G) * (N : Set G) = (N : Set G) * (H : Set G) := by
  rw [← reimageOfRestrictedProjection, restrictedProjectionRange, preimageImageLeftKernel,
    canonicalProjection_kernel]

theorem normalProductByProjectionIsJoin (H N : Subgroup G) [N.Normal] :
    ((H ⊔ N : Subgroup G) : Set G) = (H : Set G) * (N : Set G) := by
  rw [← reimageOfRestrictedProjection]
  let P := subgroupPreimageByTest (canonicalProjection N) (restrictedProjection H N).range
  have Pset : (P : Set G) = (H : Set G) * (N : Set G) := reimageOfRestrictedProjection H N
  change ((H ⊔ N : Subgroup G) : Set G) = (P : Set G)
  apply congrArg ((↑) : Subgroup G → Set G)
  apply le_antisymm
  · apply sup_le
    · intro a ha
      change a ∈ (P : Set G)
      rw [Pset]
      exact ⟨a,ha,1,N.one_mem,mul_one _⟩
    · intro n hn
      change n ∈ (P : Set G)
      rw [Pset]
      exact ⟨1,H.one_mem,n,hn,one_mul _⟩
  · intro x hx
    change x ∈ (P : Set G) at hx
    rw [Pset] at hx
    obtain ⟨a,ha,n,hn,rfl⟩ := hx
    exact (H ⊔ N).mul_mem (Subgroup.mem_sup_left ha) (Subgroup.mem_sup_right hn)

theorem normalInProductByRestriction (H N : Subgroup G) [N.Normal] :
    (N.subgroupOf (H ⊔ N)).Normal := by
  constructor
  intro x hx g
  exact (inferInstance : N.Normal).conj_mem (x : G) hx (g : G)

theorem sameRestrictedImageOnProduct (H N : Subgroup G) [N.Normal] :
    (restrictedProjection (H ⊔ N) N).range = (restrictedProjection H N).range := by
  ext q
  constructor
  · rintro ⟨⟨x,hx⟩,e⟩
    change x ∈ ((H ⊔ N : Subgroup G) : Set G) at hx
    rw [normalProductByProjectionIsJoin] at hx
    obtain ⟨a,ha,n,hn,rfl⟩ := hx
    refine ⟨⟨a,ha⟩,?_⟩
    have hz : canonicalProjection N n = 1 := by
      change n ∈ (canonicalProjection N).ker
      rw [canonicalProjection_kernel]
      exact hn
    change canonicalProjection N (a*n) = q at e
    rw [map_mul,hz,mul_one] at e
    exact e
  · rintro ⟨⟨a,ha⟩,e⟩
    exact ⟨⟨a,Subgroup.mem_sup_left ha⟩,e⟩

-- second-isomorphism.proof-restrict-the-projection
private noncomputable def isoForRestriction (A N : Subgroup G) [N.Normal] :
    A ⧸ N.subgroupOf A ≃* (restrictedProjection A N).range :=
  (QuotientGroup.quotientMulEquivOfEq (restrictedProjectionKernel A N).symm).trans
    (firstIsoByChecking (restrictedProjection A N))

noncomputable def secondIsoByRestriction (H N : Subgroup G) [N.Normal] :
    H ⧸ N.subgroupOf H ≃* (H ⊔ N : Subgroup G) ⧸ N.subgroupOf (H ⊔ N) :=
  (isoForRestriction H N).trans ((MulEquiv.subgroupCongr
    (sameRestrictedImageOnProduct H N).symm).trans (isoForRestriction (H ⊔ N) N).symm)

theorem secondIsoByRestriction_apply (H N : Subgroup G) [N.Normal] (h : H) :
    secondIsoByRestriction H N h =
      (⟨(h : G),Subgroup.mem_sup_left h.property⟩ : ↥(H ⊔ N : Subgroup G)) := by
  apply (isoForRestriction (H ⊔ N) N).injective
  simp only [secondIsoByRestriction,MulEquiv.trans_apply,MulEquiv.apply_symm_apply]
  exact Subtype.ext rfl

theorem reduceToNormalizer (H N : Subgroup G) (h : H ≤ Subgroup.normalizer N) :
    let L := Subgroup.normalizer N
    (N.subgroupOf L).Normal ∧ (∀ x ∈ H, x ∈ L) ∧ (∀ x ∈ N, x ∈ L) := by
  exact ⟨inferInstance,h,N.le_normalizer⟩

end Projection

section

open Subgroup
open scoped Pointwise

section ByHand
variable {G : Type*} [Group G]

private theorem conjugateByHMemN {H N : Subgroup G} (h : H ≤ normalizer N)
    (a : H) (n : N) : (a : G)*(n : G)*(a : G)⁻¹ ∈ N :=
  (mem_set_normalizer_iff.mp (h a.property) n).mp n.property

private theorem moveNThroughH {H N : Subgroup G} (h : H ≤ normalizer N)
    (a : H) (n : N) : ∃ n' : N, (n : G)*(a : G) = (a : G)*(n' : G) := by
  refine ⟨⟨(a : G)⁻¹*n*a,by simpa only [Subgroup.coe_inv,inv_inv] using conjugateByHMemN h a⁻¹ n⟩,?_⟩
  change _ = (a : G)*((a : G)⁻¹ * (n : G) * (a : G))
  group

-- second-isomorphism.proof-check-by-hand
def productOfNormalizerSubgroups (H N : Subgroup G) (h : H ≤ normalizer N) : Subgroup G where
  carrier := (H : Set G) * (N : Set G)
  one_mem' := ⟨1,H.one_mem,1,N.one_mem,one_mul _⟩
  mul_mem' := by
    rintro _ _ ⟨a,ha,n,hn,rfl⟩ ⟨b,hb,m,hm,rfl⟩
    obtain ⟨n',e⟩ := moveNThroughH h ⟨b,hb⟩ ⟨n,hn⟩
    change n*b = b*(n' : G) at e
    refine ⟨a*b,H.mul_mem ha hb,(n' : G)*m,N.mul_mem n'.property hm,?_⟩
    change (a*b)*((n' : G)*m) = (a*n)*(b*m)
    rw [mul_assoc a n, ← mul_assoc n, e]
    simp only [mul_assoc]
  inv_mem' := by
    rintro _ ⟨a,ha,n,hn,rfl⟩
    obtain ⟨n',e⟩ := moveNThroughH h ⟨a⁻¹,H.inv_mem ha⟩ ⟨n⁻¹,N.inv_mem hn⟩
    refine ⟨a⁻¹,H.inv_mem ha,n',n'.property,?_⟩
    change a⁻¹ * (n' : G) = (a*n)⁻¹
    rw [mul_inv_rev]
    exact e.symm

theorem normalizedProductCommutes (H N : Subgroup G) (h : H ≤ normalizer N) :
    (H : Set G) * (N : Set G) = (N : Set G) * (H : Set G) := by
  ext x
  constructor
  · rintro ⟨a,ha,n,hn,rfl⟩
    refine ⟨a*n*a⁻¹,conjugateByHMemN h ⟨a,ha⟩ ⟨n,hn⟩,a,ha,?_⟩
    change a*n*a⁻¹*a = a*n
    rw [mul_assoc _ a⁻¹ a,inv_mul_cancel,mul_one]
  · rintro ⟨n,hn,a,ha,rfl⟩
    obtain ⟨n',e⟩ := moveNThroughH h ⟨a,ha⟩ ⟨n,hn⟩
    exact ⟨a,ha,n',n'.property,e.symm⟩

private theorem leftLeProduct (H N : Subgroup G) (h : H ≤ normalizer N) :
    H ≤ productOfNormalizerSubgroups H N h :=
  fun a ha => ⟨a,ha,1,N.one_mem,mul_one _⟩

private theorem rightLeProduct (H N : Subgroup G) (h : H ≤ normalizer N) :
    N ≤ productOfNormalizerSubgroups H N h :=
  fun n hn => ⟨1,H.one_mem,n,hn,one_mul _⟩

theorem productOfNormalizerSubgroupsIsJoin (H N : Subgroup G) (h : H ≤ normalizer N) :
    productOfNormalizerSubgroups H N h = H ⊔ N := by
  apply le_antisymm
  · rintro _ ⟨a,ha,n,hn,rfl⟩
    exact (H ⊔ N).mul_mem (Subgroup.mem_sup_left ha) (Subgroup.mem_sup_right hn)
  · exact sup_le (leftLeProduct H N h) (rightLeProduct H N h)

theorem normalizedSubgroupNormalInProduct (H N : Subgroup G) (h : H ≤ normalizer N) :
    (N.subgroupOf (productOfNormalizerSubgroups H N h)).Normal := by
  constructor
  intro n hn x
  obtain ⟨a,ha,m,hm,e⟩ := x.property
  change (x : G)*(n : G)*(x : G)⁻¹ ∈ N
  rw [← e]
  have hx : a*m*(n : G)*(a*m)⁻¹ = a*(m*(n : G)*m⁻¹)*a⁻¹ := by group
  rw [hx]
  exact conjugateByHMemN h ⟨a,ha⟩ ⟨_,N.mul_mem (N.mul_mem hm hn) (N.inv_mem hm)⟩

theorem normalizedOverlapNormalInLeft (H N : Subgroup G) (h : H ≤ normalizer N) :
    (N.subgroupOf H).Normal := by
  constructor
  intro n hn a
  exact conjugateByHMemN h a ⟨n,hn⟩

private def inclusionInNormalizedProduct (H N : Subgroup G) (h : H ≤ normalizer N) :
    H →* productOfNormalizerSubgroups H N h :=
  Subgroup.inclusion (leftLeProduct H N h)

private theorem normalizedProductCosetCriterion (H N : Subgroup G) (h : H ≤ normalizer N)
    (a b : H) :
    (a : H ⧸ N.subgroupOf H) = b ↔
      ((inclusionInNormalizedProduct H N h a : productOfNormalizerSubgroups H N h) :
        (productOfNormalizerSubgroups H N h) ⧸ N.subgroupOf (productOfNormalizerSubgroups H N h)) =
        inclusionInNormalizedProduct H N h b := by
  rw [QuotientGroup.eq,QuotientGroup.eq]
  rfl

noncomputable def secondIsoByHand (H N : Subgroup G) (h : H ≤ normalizer N) :
    let _ := normalizedOverlapNormalInLeft H N h
    let _ := normalizedSubgroupNormalInProduct H N h
    H ⧸ N.subgroupOf H ≃* (productOfNormalizerSubgroups H N h) ⧸
      N.subgroupOf (productOfNormalizerSubgroups H N h) := by
  intro leftNormal rightNormal
  let P := productOfNormalizerSubgroups H N h
  let Q := P ⧸ N.subgroupOf P
  let X := H ⧸ N.subgroupOf H
  let f : X → Q := Quotient.lift (fun a : H => (inclusionInNormalizedProduct H N h a : Q))
    (fun a b eq => (normalizedProductCosetCriterion H N h a b).mp (Quotient.sound eq))
  let hom : X →* Q :=
    { toFun := f
      map_one' := rfl
      map_mul' := fun a b => Quotient.inductionOn₂ a b (fun _ _ => rfl) }
  refine MulEquiv.ofBijective hom ⟨fun a b => Quotient.inductionOn₂ a b (fun x y eq =>
    (normalizedProductCosetCriterion H N h x y).mpr eq),?_⟩
  intro q
  refine Quotient.inductionOn q (fun (x : P) => ?_)
  obtain ⟨a,ha,n,hn,e⟩ := x.property
  refine ⟨(⟨a,ha⟩ : H),?_⟩
  change ((inclusionInNormalizedProduct H N h ⟨a,ha⟩ : P) : Q) = (x : Q)
  apply QuotientGroup.eq.mpr
  change a⁻¹ * (x : G) ∈ N
  rw [← e,← mul_assoc,inv_mul_cancel,one_mul]
  exact hn

end ByHand

end

section

section NormalizerReduction

open Subgroup

variable {G : Type*} [Group G]

private theorem quotientSubgroupMapUnderAmbientEquiv (L P : Subgroup G) (A : Subgroup L)
    (N : Subgroup G) (e : A ≃* P) (sameElement : ∀ a : A, (e a : G) = a.val.val) :
    ((N.subgroupOf L).subgroupOf A).map e.toMonoidHom = N.subgroupOf P := by
  ext x
  constructor
  · rintro ⟨a,ha,rfl⟩
    change (e a : G) ∈ N
    rw [sameElement]
    exact ha
  · intro hx
    refine ⟨e.symm x,?_ ,e.apply_symm_apply x⟩
    change (e.symm x).val.val ∈ N
    rw [← sameElement, e.apply_symm_apply]
    exact hx

-- Part 5 of the proof by restriction, changing the ambient group.
noncomputable def secondIsoByRestrictionInsideNormalizer (H N : Subgroup G)
    (h : H ≤ normalizer N) :
    let _ := Subgroup.normal_subgroupOf_of_le_normalizer h
    let _ := Subgroup.normal_subgroupOf_sup_of_le_normalizer h
    H ⧸ N.subgroupOf H ≃* (H ⊔ N : Subgroup G) ⧸ N.subgroupOf (H ⊔ N) := by
  intro normalH normalHN
  let L := normalizer (N : Set G)
  let HA := H.subgroupOf L
  let NA := N.subgroupOf L
  let leHN : H ⊔ N ≤ L := sup_le h N.le_normalizer
  let left : HA ≃* H := subgroupOfEquivOfLe h
  let hprod : HA ⊔ NA = (H ⊔ N : Subgroup G).subgroupOf L :=
    (subgroupOf_sup h N.le_normalizer).symm
  let right : (HA ⊔ NA : Subgroup L) ≃* (H ⊔ N : Subgroup G) :=
    (MulEquiv.subgroupCongr hprod).trans (subgroupOfEquivOfLe leHN)
  let leftQ := QuotientGroup.congr (NA.subgroupOf HA) (N.subgroupOf H) left
    (quotientSubgroupMapUnderAmbientEquiv _ _ _ _ left (fun _ => rfl))
  let rightQ := QuotientGroup.congr (NA.subgroupOf (HA ⊔ NA)) (N.subgroupOf (H ⊔ N)) right
    (quotientSubgroupMapUnderAmbientEquiv _ _ _ _ right (fun _ => rfl))
  exact leftQ.symm.trans ((secondIsoByRestriction HA NA).trans rightQ)

end NormalizerReduction

end

section

open scoped Pointwise
open Arche.Lessons.Cosets.SubgroupProducts

section Diamond
variable {G : Type*} [Group G]

-- diamond-indices.proof-match-cosets
noncomputable def diamondCosetBijection (H K : Subgroup G) :
    (H ⧸ K.subgroupOf H) ≃ ((H : Set G).image (QuotientGroup.mk : G → G ⧸ K)) :=
  cosetsInProductByIntersection H K

theorem productIsUnionOfLeftCosetsMeeting (H K : Subgroup G) :
    (H : Set G) * (K : Set G) = ⋃ a : H, (a : G) • (K : Set G) := by
  ext x
  constructor
  · rintro ⟨a,ha,k,hk,e⟩
    exact Set.mem_iUnion.mpr ⟨⟨a,ha⟩,k,hk,e⟩
  · intro hx
    obtain ⟨a,k,hk,e⟩ := Set.mem_iUnion.mp hx
    exact ⟨a,a.property,k,hk,e⟩

private theorem imageOfProductEqualsMeetingCosets (H K P : Subgroup G)
    (product : (P : Set G) = (H : Set G) * (K : Set G)) :
    ((P : Set G).image (QuotientGroup.mk : G → G ⧸ K)) =
      ((H : Set G).image (QuotientGroup.mk : G → G ⧸ K)) := by
  ext q
  constructor
  · rintro ⟨x,hx,rfl⟩
    rw [product] at hx
    obtain ⟨a,ha,k,hk,rfl⟩ := hx
    refine ⟨a,ha,QuotientGroup.eq.mpr ?_⟩
    rw [← mul_assoc,inv_mul_cancel,one_mul]
    exact hk
  · rintro ⟨a,ha,rfl⟩
    refine ⟨a,?_ ,rfl⟩
    rw [product]
    exact ⟨a,ha,1,K.one_mem,mul_one _⟩

noncomputable def diamondCosetBijectionIfSubgroup (H K P : Subgroup G)
    (product : (P : Set G) = (H : Set G) * (K : Set G)) :
    H ⧸ K.subgroupOf H ≃ P ⧸ K.subgroupOf P :=
  (diamondCosetBijection H K).trans
    ((Equiv.cast (congrArg (fun S : Set (G ⧸ K) => ↥S)
        (imageOfProductEqualsMeetingCosets H K P product).symm)).trans
      (diamondCosetBijection P K).symm)

theorem diamondIndicesByMatchedCosets (H K P : Subgroup G)
    (product : (P : Set G) = (H : Set G) * (K : Set G)) :
    (K.subgroupOf H).index = (K.subgroupOf P).index :=
  Nat.card_congr (diamondCosetBijectionIfSubgroup H K P product)

theorem diamondSizeByCosetCount (H K : Subgroup G) [Finite H] [Finite K] :
    ((H : Set G) * (K : Set G)).ncard = Nat.card H * Nat.card K / Nat.card (H ⊓ K : Subgroup G) :=
  (productCountByCosets H K).2

-- diamond-indices.proof-count-pairs
theorem diamondSizeByPairCount (H K : Subgroup G) [Finite H] [Finite K] :
    Nat.card H * Nat.card K = ((H : Set G) * (K : Set G)).ncard * Nat.card (H ⊓ K : Subgroup G) :=
  (productCountByMultiplicationFibres H K).1

theorem diamondIndicesByPairCount (H K P : Subgroup G) [Finite H] [Finite K]
    (product : (P : Set G) = (H : Set G) * (K : Set G)) :
    (K.subgroupOf H).index = (K.subgroupOf P).index := by
  let : Finite (K.subgroupOf H) := Finite.of_injective _ Subtype.val_injective
  let Kinside : K → K.subgroupOf P := fun k =>
    ⟨⟨k,by change (k : G) ∈ (P : Set G); rw [product]; exact ⟨1,H.one_mem,k,k.property,one_mul _⟩⟩,
      k.property⟩
  let e : K ≃ K.subgroupOf P :=
    ⟨Kinside, fun k => ⟨k.val.val,k.property⟩,fun _ => rfl,fun _ => rfl⟩
  let : Finite (K.subgroupOf P) := Finite.of_equiv K e
  let overlap : (H ⊓ K : Subgroup G) ≃ K.subgroupOf H :=
    ⟨fun x => ⟨⟨x,x.property.1⟩,x.property.2⟩,
      fun x => ⟨x.val,x.val.property,x.property⟩,fun _ => rfl,fun _ => rfl⟩
  have multiplied := diamondSizeByPairCount H K
  rw [← product] at multiplied
  change Nat.card H * Nat.card K = Nat.card P * Nat.card (H ⊓ K : Subgroup G) at multiplied
  have size := Nat.card_congr e
  have sizeOverlap := Nat.card_congr overlap
  have sourceSize := (K.subgroupOf H).index_mul_card
  rw [← sizeOverlap] at sourceSize
  rw [← sourceSize, mul_assoc, mul_comm (Nat.card (H ⊓ K : Subgroup G)) (Nat.card K),
    ← mul_assoc] at multiplied
  have productSize : (K.subgroupOf H).index * Nat.card K = Nat.card P := by
    let : Finite (H ⊓ K : Subgroup G) := Finite.of_equiv _ overlap.symm
    exact Nat.eq_of_mul_eq_mul_right Nat.card_pos multiplied
  rw [Subgroup.index_eq_card_div (H := K.subgroupOf P), ← size, ← productSize,
    Nat.mul_div_cancel _ Nat.card_pos]

end Diamond

end

section

open Arche.Lessons.Homomorphisms.KernelsAndProjections
open scoped Pointwise

section Complement
variable {G : Type*} [Group G]

private abbrev ProductQuotient (H K : Subgroup G) :=
  (H ⊔ K : Subgroup G) ⧸ K.subgroupOf (H ⊔ K)

private def hCoset (H K : Subgroup G) (a : H) : ProductQuotient H K :=
  ((⟨a,Subgroup.mem_sup_left a.property⟩ : ↥(H ⊔ K : Subgroup G)) : ProductQuotient H K)

private theorem complementTrivialEquality {H K : Subgroup G} (meet : H ⊓ K = ⊥)
    {x : G} (ha : x ∈ H) (hk : x ∈ K) : x = 1 :=
  Subgroup.mem_bot.mp (meet ▸ (show x ∈ H ⊓ K from ⟨ha,hk⟩))

-- complement-copies-quotient.proof-move-past-the-normal-factor
theorem complementFactorizationUnique (H K : Subgroup G) (meet : H ⊓ K = ⊥)
    (a b : H) (k l : K) (e : (a : G)*(k : G) = (b : G)*(l : G)) :
    a = b ∧ k = l := by
  have move : (b : G)⁻¹*(a : G) = (l : G)*(k : G)⁻¹ := by
    calc
      (b : G)⁻¹*(a : G) = (b : G)⁻¹*((a : G)*(k : G))*(k : G)⁻¹ := by group
      _ = (l : G)*(k : G)⁻¹ := by rw [e]; group
  have one := complementTrivialEquality meet (H.mul_mem (H.inv_mem b.property) a.property)
    (move.symm ▸ K.mul_mem l.property (K.inv_mem k.property))
  have same := inv_mul_eq_one.mp one
  exact ⟨Subtype.ext same.symm,Subtype.ext (mul_left_cancel (same ▸ e))⟩

private theorem complementCosetRepresented (H K : Subgroup G) [K.Normal]
    (x : ProductQuotient H K) : ∃ h : H, hCoset H K h = x := by
  refine Quotient.inductionOn x (fun (z : ↥(H ⊔ K : Subgroup G)) => ?_)
  obtain ⟨a,ha,k,hk,e⟩ := Subgroup.mem_sup_of_normal_right.mp z.property
  refine ⟨⟨a,ha⟩,QuotientGroup.eq.mpr ?_⟩
  change a⁻¹ * (z : G) ∈ K
  rw [← e,inv_mul_cancel_left]
  exact hk

private theorem complementCosetRepUnique (H K : Subgroup G) (meet : H ⊓ K = ⊥)
    {a b : H} (e : hCoset H K a = hCoset H K b) : a = b := by
  have mem : (a : G)⁻¹*(b : G) ∈ K := (QuotientGroup.eq (s := K.subgroupOf (H ⊔ K))).mp e
  have one := complementTrivialEquality meet (H.mul_mem (H.inv_mem a.property) b.property) mem
  exact Subtype.ext (inv_mul_eq_one.mp one)

private def hkInProduct (H K : Subgroup G) (a : H) (k : K) : ↥(H ⊔ K : Subgroup G) :=
  ⟨(a : G)*k,(H ⊔ K).mul_mem (Subgroup.mem_sup_left a.property) (Subgroup.mem_sup_right k.property)⟩

theorem complementHKCoset (H K : Subgroup G) (a : H) (k : K) :
    (hkInProduct H K a k : ProductQuotient H K) = hCoset H K a := by
  symm
  apply QuotientGroup.eq.mpr
  change (a : G)⁻¹*((a : G)*(k : G)) ∈ K
  rw [inv_mul_cancel_left]
  exact k.property

theorem complementMultiplyByMovingMiddle (H K : Subgroup G) [K.Normal]
    (a b : H) (k l : K) :
    ∃ k' : K, (k : G)*(b : G) = (b : G)*(k' : G) ∧
      hkInProduct H K a k * hkInProduct H K b l = hkInProduct H K (a*b) (k'*l) := by
  refine ⟨⟨(b : G)⁻¹*(k : G)*(b : G),?_⟩,?_,?_⟩
  · have mem := (inferInstance : K.Normal).conj_mem (k : G) k.property ((b : G)⁻¹)
    simpa only [inv_inv] using mem
  · change (k : G)*(b : G) = (b : G)*((b : G)⁻¹*(k : G)*(b : G))
    group
  · apply Subtype.ext
    change ((a : G)*(k : G))*((b : G)*(l : G)) =
      ((a : G)*(b : G))*(((b : G)⁻¹*(k : G)*(b : G))*(l : G))
    group

noncomputable def complementIsoByChoosingRepresentative (H K : Subgroup G) [K.Normal]
    (meet : H ⊓ K = ⊥) : ProductQuotient H K ≃* H := by
  let ψ : ProductQuotient H K → H := fun q => (complementCosetRepresented H K q).choose
  have spec (q : ProductQuotient H K) : hCoset H K (ψ q) = q :=
    (complementCosetRepresented H K q).choose_spec
  have select (h : H) : ψ (hCoset H K h) = h :=
    complementCosetRepUnique H K meet (spec _)
  let hom : ProductQuotient H K →* H :=
    { toFun := ψ
      map_one' := select 1
      map_mul' := fun q r => by
        obtain ⟨a,ha⟩ := complementCosetRepresented H K q
        obtain ⟨b,hb⟩ := complementCosetRepresented H K r
        let ka := (1 : K)
        let kb := (1 : K)
        have eqQ : (hkInProduct H K a ka : ProductQuotient H K) = q :=
          (complementHKCoset H K a ka).trans ha
        have eqR : (hkInProduct H K b kb : ProductQuotient H K) = r :=
          (complementHKCoset H K b kb).trans hb
        obtain ⟨k',_,move⟩ := complementMultiplyByMovingMiddle H K a b ka kb
        have e : q*r = hCoset H K (a*b) := by
          rw [← eqQ,← eqR]
          change (↑(hkInProduct H K a ka * hkInProduct H K b kb) : ProductQuotient H K) = _
          rw [move,complementHKCoset]
        rw [← ha,← hb,select,select]
        rw [← ha, ← hb] at e
        rw [e,select] }
  refine MulEquiv.ofBijective hom ⟨?_,fun h => ⟨hCoset H K h,select h⟩⟩
  apply (MonoidHom.ker_eq_bot_iff _).mp
  rw [Subgroup.eq_bot_iff_forall]
  intro q hq
  have eq : hCoset H K (ψ q) = q := spec q
  change ψ q = 1 at hq
  rw [hq] at eq
  exact eq.symm

-- complement-copies-quotient.proof-from-the-diamond
private def complementRestriction (H K : Subgroup G) [K.Normal] : H →* ProductQuotient H K where
  toFun := hCoset H K
  map_one' := rfl
  map_mul' _ _ := rfl

noncomputable def complementIsoByRestriction (H K : Subgroup G) [K.Normal] (meet : H ⊓ K = ⊥) :
    ProductQuotient H K ≃* H :=
  (MulEquiv.ofBijective (complementRestriction H K)
    ⟨fun _ _ => complementCosetRepUnique H K meet,complementCosetRepresented H K⟩).symm

theorem complementIsoByRestriction_selects (H K : Subgroup G) [K.Normal] (meet : H ⊓ K = ⊥) (h : H) :
    complementIsoByRestriction H K meet (hCoset H K h) = h :=
  MulEquiv.symm_apply_apply _ h

theorem complementFactorizationUniqueByCosets (H K : Subgroup G) (meet : H ⊓ K = ⊥)
    (a b : H) (k l : K) (e : (a : G)*(k : G) = (b : G)*(l : G)) :
    a = b ∧ k = l := by
  have equalProduct : hkInProduct H K a k = hkInProduct H K b l := Subtype.ext e
  have eqCoset := congrArg (QuotientGroup.mk :
    (H ⊔ K : Subgroup G) → ProductQuotient H K) equalProduct
  rw [complementHKCoset,complementHKCoset] at eqCoset
  have eqH := complementCosetRepUnique H K meet eqCoset
  subst b
  exact ⟨rfl,Subtype.ext (mul_left_cancel e)⟩

noncomputable def complementIsoOfWholeProduct (H K : Subgroup G) [K.Normal]
    (meet : H ⊓ K = ⊥) (all : H ⊔ K = ⊤) : G ⧸ K ≃* H := by
  let e : (H ⊔ K : Subgroup G) ≃* G := (MulEquiv.subgroupCongr all).trans Subgroup.topEquiv
  have preserves (x : ↥(H ⊔ K : Subgroup G)) : e x = x.val := rfl
  have image : (K.subgroupOf (H ⊔ K)).map e.toMonoidHom = K := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      change e y ∈ K
      rw [preserves]
      exact hy
    · intro hx
      refine ⟨e.symm x,?_ ,e.apply_symm_apply x⟩
      change (e.symm x).val ∈ K
      rw [← preserves,e.apply_symm_apply]
      exact hx
  exact (QuotientGroup.congr (K.subgroupOf (H ⊔ K)) K e image).symm.trans
    (complementIsoByRestriction H K meet)

end Complement

end

section

section SquarePermutationsExamples

open Finset Subgroup
open scoped Pointwise

private def siFiniteSubgroup {G : Type*} [Group G] (S : Finset G)
    (one : (1 : G) ∈ S) (mul : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S)
    (inv : ∀ a ∈ S, a⁻¹ ∈ S) : Subgroup G where
  carrier := S
  one_mem' := one
  mul_mem' {a b} ha hb := mul a ha b hb
  inv_mem' {a} ha := inv a ha

private def siFiniteProduct {G : Type*} [Group G] [DecidableEq G] (A B : Finset G) : Finset G :=
  (A ×ˢ B).image (fun p => p.1 * p.2)

private theorem siFiniteProductCarrier {G : Type*} [Group G] [DecidableEq G] (A B : Finset G) :
    (siFiniteProduct A B : Set G) = (A : Set G) * (B : Set G) := by
  ext x
  change x ∈ siFiniteProduct A B ↔ _
  rw [siFiniteProduct, Finset.mem_image, Set.mem_mul]
  constructor
  · rintro ⟨⟨a,b⟩, h, rfl⟩
    exact ⟨a, (Finset.mem_product.mp h).1, b, (Finset.mem_product.mp h).2, rfl⟩
  · rintro ⟨a,ha,b,hb,rfl⟩
    exact ⟨(a,b), Finset.mem_product.mpr ⟨ha,hb⟩, rfl⟩

private abbrev SIS4 := Equiv.Perm (Fin 4)
private abbrev SIS3 := Equiv.Perm (Fin 3)
private def siS4r : SIS4 := Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3
private def siS4s : SIS4 := Equiv.swap 0 2
private def siS4t : SIS4 := Equiv.swap 0 1
private def siS4u : SIS4 := Equiv.swap 1 3
private def siDoubleA : SIS4 := Equiv.swap 0 1 * Equiv.swap 2 3
private def siDoubleB : SIS4 := Equiv.swap 0 2 * Equiv.swap 1 3
private def siDoubleC : SIS4 := Equiv.swap 0 3 * Equiv.swap 1 2
private def siVSet : Finset SIS4 := {1, siDoubleA, siDoubleB, siDoubleC}
private def siStabilizerSet : Finset SIS4 := univ.filter (fun p => p 3 = 3)
private def siRSet : Finset SIS4 := {1, siS4r, siS4r^2, siS4r^3}
private def siDSet : Finset SIS4 := siRSet ∪ siRSet.image (fun r => r * siS4s)
private def siAltSet : Finset SIS4 := univ.filter (fun p => p.sign = 1)
private def siTranspositionSet : Finset SIS4 := {1, siS4t}

private def siV : Subgroup SIS4 := siFiniteSubgroup siVSet (by decide) (by decide) (by decide)
private def siStabilizer : Subgroup SIS4 :=
  siFiniteSubgroup siStabilizerSet (by decide) (by decide) (by decide)
private def siR : Subgroup SIS4 := siFiniteSubgroup siRSet (by decide) (by decide) (by decide)
private def siD : Subgroup SIS4 := siFiniteSubgroup siDSet (by decide) (by decide) (by decide)
private def siAlt : Subgroup SIS4 := siFiniteSubgroup siAltSet (by decide) (by decide) (by decide)
private def siTransposition : Subgroup SIS4 :=
  siFiniteSubgroup siTranspositionSet (by decide) (by decide) (by decide)

set_option maxHeartbeats 2000000 in
private theorem siVByCycleType (p : SIS4) :
    p ∈ siVSet ↔ p.cycleType = 0 ∨ p.cycleType = ({2,2} : Multiset ℕ) :=
  (by decide : ∀ p : SIS4, p ∈ siVSet ↔ p.cycleType = 0 ∨ p.cycleType = ({2,2} : Multiset ℕ)) p

private instance siVNormal : siV.Normal where
  conj_mem p hp q := by
    change p ∈ siVSet at hp
    change q * p * q⁻¹ ∈ siVSet
    rw [siVByCycleType, Equiv.Perm.cycleType_conj, ← siVByCycleType]
    exact hp

private theorem siStabilizerMeet : siStabilizer ⊓ siV = ⊥ := by
  ext x
  change (x ∈ siStabilizerSet ∧ x ∈ siVSet) ↔ x = 1
  exact (by decide : ∀ x : SIS4, (x ∈ siStabilizerSet ∧ x ∈ siVSet) ↔ x = 1) x

private theorem siStabilizerJoin : siStabilizer ⊔ siV = ⊤ := by
  have full : siFiniteProduct siStabilizerSet siVSet = univ := by decide
  ext x
  change x ∈ ((siStabilizer ⊔ siV : Subgroup SIS4) : Set SIS4) ↔ x ∈ (Set.univ : Set SIS4)
  rw [normalProductByProjectionIsJoin]
  change x ∈ (siStabilizerSet : Set SIS4) * (siVSet : Set SIS4) ↔ _
  rw [← siFiniteProductCarrier, full, Finset.coe_univ]

private def siExtendS3 (p : SIS3) : SIS4 :=
  (finSumFinEquiv : Fin 3 ⊕ Fin 1 ≃ Fin 4).permCongr (Equiv.sumCongr p (Equiv.refl _))

private def siExtendS3Hom : SIS3 →* siStabilizer where
  toFun x := ⟨siExtendS3 x, (by decide : ∀ x : SIS3, siExtendS3 x ∈ siStabilizerSet) x⟩
  map_one' := Subtype.ext (by decide)
  map_mul' x y := Subtype.ext ((by decide : ∀ x y, siExtendS3 (x*y) = siExtendS3 x * siExtendS3 y) x y)

private noncomputable def siFixFourthIsS3 : siStabilizer ≃* SIS3 :=
  (MulEquiv.ofBijective siExtendS3Hom ⟨by
    intro x y he
    exact (by decide : ∀ x y : SIS3, siExtendS3 x = siExtendS3 y → x = y)
      x y (congrArg (fun p : siStabilizer => p.val) he),
  by
    intro x
    obtain ⟨p,hp⟩ := (by decide : ∀ x : SIS4, x ∈ siStabilizerSet → ∃ p : SIS3, siExtendS3 p = x)
      x.val x.property
    exact ⟨p, Subtype.ext hp⟩⟩).symm

noncomputable def secondIsoS4OverKleinIsStabilizer : SIS4 ⧸ siV ≃* siStabilizer :=
  complementIsoOfWholeProduct siStabilizer siV siStabilizerMeet siStabilizerJoin

noncomputable def secondIsoS4OverKleinIsS3 : SIS4 ⧸ siV ≃* SIS3 :=
  secondIsoS4OverKleinIsStabilizer.trans siFixFourthIsS3

theorem secondIsoS4OpeningFactorization :
    Nat.card siStabilizer = 6 ∧ Nat.card siV = 4 ∧
    Function.Injective (fun p : siStabilizer × siV => p.1.val * p.2.val) ∧
    Function.Surjective (fun p : siStabilizer × siV => p.1.val * p.2.val) ∧
    Nat.card (SIS4 ⧸ siV) = 6 := by
  have hcard : Nat.card siStabilizer = 6 := (Nat.card_eq_finsetCard siStabilizerSet).trans (by decide)
  have ncard : Nat.card siV = 4 := (Nat.card_eq_finsetCard siVSet).trans (by decide)
  have inj : Function.Injective (fun p : siStabilizer × siV => p.1.val * p.2.val) := by
    rintro ⟨h,n⟩ ⟨h',n'⟩ e
    have H := (congrArg (fun x : SIS4 => h'.val⁻¹ * x * n.val⁻¹) e)
    have identified : h'.val⁻¹ * h.val = n'.val * n.val⁻¹ := by
      simpa only [mul_assoc, mul_inv_cancel, mul_one, inv_mul_cancel_left] using H
    have member : h'.val⁻¹ * h.val ∈ siStabilizer ⊓ siV :=
      ⟨siStabilizer.mul_mem (siStabilizer.inv_mem h'.property) h.property,
        identified ▸ siV.mul_mem n'.property (siV.inv_mem n.property)⟩
    rw [siStabilizerMeet, Subgroup.mem_bot] at member
    have he : h = h' := Subtype.ext (inv_mul_eq_one.mp member).symm
    subst h'
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel e))
  have onto : Function.Surjective (fun p : siStabilizer × siV => p.1.val * p.2.val) := by
    intro g
    have hg : g ∈ ((siStabilizer ⊔ siV : Subgroup SIS4) : Set SIS4) := by rw [siStabilizerJoin]; trivial
    rw [normalProductByProjectionIsJoin] at hg
    obtain ⟨h,hh,n,hn,e⟩ := hg
    exact ⟨(⟨h,hh⟩,⟨n,hn⟩),e⟩
  exact ⟨hcard, ncard, inj, onto, (Nat.card_congr secondIsoS4OverKleinIsStabilizer.toEquiv).trans hcard⟩

theorem secondIsoS4OpeningCoset :
    siS4r • (siV : Set SIS4) = {siS4r, siS4s, siS4u, siS4r⁻¹} ∧
    ∀ x : SIS4, x ∈ siS4r • (siV : Set SIS4) → x 3 = 3 → x = siS4s := by
  constructor
  · ext x
    rw [mem_leftCoset_iff]
    change siS4r⁻¹ * x ∈ siVSet ↔ x ∈ ({siS4r, siS4s, siS4u, siS4r⁻¹} : Set SIS4)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    exact (by decide : ∀ x : SIS4, siS4r⁻¹*x ∈ siVSet ↔
      x = siS4r ∨ x = siS4s ∨ x = siS4u ∨ x = siS4r⁻¹) x
  · intro x hx fix
    rw [mem_leftCoset_iff] at hx
    exact (by decide : ∀ x : SIS4, siS4r⁻¹*x ∈ siVSet → x 3 = 3 → x = siS4s) x hx fix

end SquarePermutationsExamples

end

section

section S4SubgroupTable

open Finset Subgroup
open scoped Pointwise

private theorem siFourthPower : orderOf siS4r = 4 := by
  apply orderOf_eq_of_pow_and_pow_div_prime
  · decide
  · intro p prime d
    have le : p ≤ 4 := Nat.le_of_dvd (by decide) d
    have lower := prime.two_le
    interval_cases p
    · decide
    · exact ((by decide : ¬ (3 : ℕ) ∣ 4) d).elim
    · exact ((by decide : ¬ Nat.Prime 4) prime).elim

private theorem siRGenerated : siR = zpowers siS4r := by
  ext x
  change x ∈ siRSet ↔ x ∈ zpowers siS4r
  rw [Subgroup.mem_zpowers_iff]
  constructor
  · intro hx
    obtain ⟨k, hk⟩ := (by decide : ∀ x : SIS4, x ∈ siRSet →
      ∃ k : Fin 4, siS4r ^ k.val = x) x hx
    exact ⟨k.val, by exact_mod_cast hk⟩
  · rintro ⟨k, rfl⟩
    rw [← zpow_mod_orderOf siS4r, siFourthPower]
    have low : 0 ≤ k % (4 : ℤ) := Int.emod_nonneg _ (by decide)
    have high : k % (4 : ℤ) < 4 := Int.emod_lt_of_pos _ (by decide)
    let j : Fin 4 := ⟨(k % 4).toNat, by omega⟩
    have jVal : (j.val : ℤ) = k % 4 := Int.toNat_of_nonneg low
    change siS4r ^ (k % (4 : ℤ)) ∈ siRSet
    rw [← jVal, zpow_natCast]
    exact (by decide : ∀ j : Fin 4, siS4r ^ j.val ∈ siRSet) j

private theorem siDGenerated : siD = closure ({siS4r, siS4s} : Set SIS4) := by
  have r : siS4r ∈ closure ({siS4r, siS4s} : Set SIS4) := subset_closure (by simp)
  have s : siS4s ∈ closure ({siS4r, siS4s} : Set SIS4) := subset_closure (by simp)
  apply le_antisymm
  · intro x hx
    change x ∈ siDSet at hx
    obtain ⟨k, rfl | rfl⟩ := (by decide : ∀ x : SIS4, x ∈ siDSet →
      ∃ k : Fin 4, x = siS4r ^ k.val ∨ x = siS4r ^ k.val * siS4s) x hx
    · exact (Subgroup.closure _).pow_mem r _
    · exact (Subgroup.closure _).mul_mem ((Subgroup.closure _).pow_mem r _) s
  · rw [Subgroup.closure_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact (by decide : siS4r ∈ siDSet)
    · exact (by decide : siS4s ∈ siDSet)

private theorem siOnProductCount (H : Subgroup SIS4) :
    Nat.card ((H ⊔ siV : Subgroup SIS4) ⧸ siV.subgroupOf (H ⊔ siV)) =
      Nat.card H / Nat.card (H ⊓ siV : Subgroup SIS4) := by
  let e : (siV.subgroupOf H) ≃ (H ⊓ siV : Subgroup SIS4) :=
    { toFun := fun x => ⟨x.val.val, x.val.property, x.property⟩
      invFun := fun x => ⟨⟨x.val, x.property.1⟩, x.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have m := (Nat.card_congr (secondIsoByRestriction H siV).toEquiv).symm
  rw [m, ← Subgroup.index_eq_card, Subgroup.index_eq_card_div, Nat.card_congr e]

private theorem siRJoin : siR ⊔ siV = siD := by
  ext x
  change x ∈ ((siR ⊔ siV : Subgroup SIS4) : Set SIS4) ↔ x ∈ (siDSet : Set SIS4)
  rw [normalProductByProjectionIsJoin]
  change x ∈ (siRSet : Set SIS4) * (siVSet : Set SIS4) ↔ _
  rw [← siFiniteProductCarrier, show siFiniteProduct siRSet siVSet = siDSet by decide]

private theorem siRMeetCarrier : ((siR ⊓ siV : Subgroup SIS4) : Set SIS4) = ({1, siDoubleB} : Finset SIS4) := by
  ext x
  change (x ∈ siRSet ∧ x ∈ siVSet) ↔ x ∈ ({1, siDoubleB} : Finset SIS4)
  exact (by decide : ∀ x : SIS4, (x ∈ siRSet ∧ x ∈ siVSet) ↔ x ∈ ({1, siDoubleB} : Finset SIS4)) x

private theorem siRMeetSize : Nat.card (siR ⊓ siV : Subgroup SIS4) = 2 := by
  let e : (siR ⊓ siV : Subgroup SIS4) ≃ ({1, siDoubleB} : Finset SIS4) :=
    Equiv.subtypeEquivProp (funext fun x => propext (by
      change x ∈ ((siR ⊓ siV : Subgroup SIS4) : Set SIS4) ↔ x ∈ ({1, siDoubleB} : Finset SIS4)
      rw [siRMeetCarrier]
      rfl))
  exact (Nat.card_congr e).trans ((Nat.card_eq_finsetCard _).trans (by decide))

private theorem siVInAlt : siV ≤ siAlt :=
  (by decide : ∀ x : SIS4, x ∈ siVSet → x ∈ siAltSet)

private theorem siVInD : siV ≤ siD :=
  (by decide : ∀ x : SIS4, x ∈ siVSet → x ∈ siDSet)

theorem secondIsoS4Table :
    siR = zpowers siS4r ∧ siD = closure ({siS4r, siS4s} : Set SIS4) ∧ siAlt = alternatingGroup (Fin 4) ∧
    ((siR ⊓ siV : Subgroup SIS4) : Set SIS4) = ({1, siDoubleB} : Finset SIS4) ∧
    siR ⊔ siV = siD ∧ Nat.card siR = 4 ∧ Nat.card siD = 8 ∧ Nat.card siAlt = 12 ∧
    Nat.card ((siR ⊔ siV : Subgroup SIS4) ⧸ siV.subgroupOf (siR ⊔ siV)) = 2 ∧
    siAlt ⊓ siV = siV ∧ siAlt ⊔ siV = siAlt ∧
    Nat.card ((siAlt ⊔ siV : Subgroup SIS4) ⧸ siV.subgroupOf (siAlt ⊔ siV)) = 3 ∧
    siD ⊓ siV = siV ∧ siD ⊔ siV = siD ∧
    Nat.card ((siD ⊔ siV : Subgroup SIS4) ⧸ siV.subgroupOf (siD ⊔ siV)) = 2 ∧
    siS4r^2 = siDoubleB ∧ ((siS4r^2 : SIS4) : SIS4 ⧸ siV) = 1 := by
  have ncard := secondIsoS4OpeningFactorization.2.1
  have rcard : Nat.card siR = 4 := (Nat.card_eq_finsetCard siRSet).trans (by decide)
  have dcard : Nat.card siD = 8 := (Nat.card_eq_finsetCard siDSet).trans (by decide)
  have acard : Nat.card siAlt = 12 := (Nat.card_eq_finsetCard siAltSet).trans (by decide)
  have alt : siAlt = alternatingGroup (Fin 4) := by
    ext x
    change x ∈ siAltSet ↔ x.sign = 1
    simp [siAltSet]
  have square : siS4r^2 = siDoubleB := by decide
  refine ⟨siRGenerated, siDGenerated, alt, siRMeetCarrier, siRJoin, rcard, dcard, acard, ?_,
    inf_of_le_right siVInAlt, sup_of_le_left siVInAlt, ?_,
    inf_of_le_right siVInD, sup_of_le_left siVInD, ?_, square, ?_⟩
  · rw [siOnProductCount, rcard, siRMeetSize]
  · rw [siOnProductCount, inf_of_le_right siVInAlt, acard, ncard]
  · rw [siOnProductCount, inf_of_le_right siVInD, dcard, ncard]
  · rw [square, QuotientGroup.eq_one_iff]
    exact (by decide : siDoubleB ∈ siVSet)

private theorem siTransMeet : siTransposition ⊓ siV = ⊥ := by
  ext x
  change (x ∈ siTranspositionSet ∧ x ∈ siVSet) ↔ x = 1
  exact (by decide : ∀ x : SIS4, (x ∈ siTranspositionSet ∧ x ∈ siVSet) ↔ x = 1) x

theorem secondIsoS4SmallSubgroupEvenWithoutWholeQuotient :
    siTransposition ⊓ siV = ⊥ ∧
    Function.Injective (restrictedProjection siTransposition siV) ∧
    ¬ Function.Surjective (restrictedProjection siTransposition siV) ∧
    siTransposition ⊔ siV ≠ ⊤ := by
  have inj : Function.Injective (restrictedProjection siTransposition siV) := by
    apply (MonoidHom.ker_eq_bot_iff _).mp
    rw [restrictedProjectionKernel]
    ext x
    change (x : SIS4) ∈ siV ↔ x = 1
    have iff : (x : SIS4) ∈ (siTransposition ⊓ siV : Subgroup SIS4) ↔ (x : SIS4) = 1 := by
      rw [siTransMeet, Subgroup.mem_bot]
    exact ⟨fun h => Subtype.ext (iff.mp ⟨x.property, h⟩), fun e => e.symm ▸ siV.one_mem⟩
  have notOnto : ¬ Function.Surjective (restrictedProjection siTransposition siV) := by
    intro onto
    have size := Nat.card_congr (Equiv.ofBijective _ ⟨inj, onto⟩)
    have small : Nat.card siTransposition = 2 := (Nat.card_eq_finsetCard siTranspositionSet).trans (by decide)
    rw [small, secondIsoS4OpeningFactorization.2.2.2.2] at size
    omega
  refine ⟨siTransMeet, inj, notOnto, ?_⟩
  intro full
  have card : Nat.card (SIS4 ⧸ siV) = Nat.card siTransposition :=
    Nat.card_congr (complementIsoOfWholeProduct siTransposition siV siTransMeet full).toEquiv
  have small : Nat.card siTransposition = 2 := (Nat.card_eq_finsetCard siTranspositionSet).trans (by decide)
  rw [small, secondIsoS4OpeningFactorization.2.2.2.2] at card
  omega

end S4SubgroupTable

end

section

section IntegerDiamondExamples

open Subgroup
open scoped Pointwise

private abbrev SIZ := Multiplicative ℤ
private abbrev SIResidue (n : ℕ) := Multiplicative (ZMod n)
private def siZ (m : ℕ) : Subgroup SIZ := (AddSubgroup.zmultiples (m : ℤ)).toSubgroup

private theorem siMemZ (m : ℕ) (x : SIZ) : x ∈ siZ m ↔ (m : ℤ) ∣ x.toAdd :=
  Int.mem_zmultiples_iff

private theorem siZSum (a b : ℕ) : siZ a ⊔ siZ b = siZ (Nat.gcd a b) := by
  change (AddSubgroup.zmultiples (a : ℤ)).toSubgroup ⊔ (AddSubgroup.zmultiples (b : ℤ)).toSubgroup =
    (AddSubgroup.zmultiples (↑(a.gcd b) : ℤ)).toSubgroup
  rw [← AddSubgroup.toSubgroup.map_sup, Int.zmultiples_sup]
  rfl

private theorem siZMeet (a b : ℕ) : siZ a ⊓ siZ b = siZ (Nat.lcm a b) := by
  change (AddSubgroup.zmultiples (a : ℤ)).toSubgroup ⊓ (AddSubgroup.zmultiples (b : ℤ)).toSubgroup =
    (AddSubgroup.zmultiples (↑(a.lcm b) : ℤ)).toSubgroup
  rw [← AddSubgroup.toSubgroup.map_inf, Int.zmultiples_inf]
  rfl

private theorem siZProduct (a b : ℕ) :
    (siZ a : Set SIZ) * (siZ b : Set SIZ) = siZ (Nat.gcd a b) := by
  rw [← normalProductByProjectionIsJoin, siZSum]

private noncomputable def siZUnscale (a : ℕ) (ha : a ≠ 0) : siZ a ≃* SIZ :=
  (AddSubgroup.zmultiplesEquivInt (by exact_mod_cast ha : (a : ℤ) ≠ 0)).toMultiplicative

private theorem siZUnscaleCoordinate (a : ℕ) (ha : a ≠ 0) (x : siZ a) :
    x.val.toAdd = (a : ℤ) * (siZUnscale a ha x).toAdd := by
  have eq := AddSubgroup.coe_zmultiplesEquivInt_symm_apply (a := (a : ℤ))
    (by exact_mod_cast ha) (siZUnscale a ha x).toAdd
  have he : ((AddSubgroup.zmultiplesEquivInt (a := (a : ℤ)) (by exact_mod_cast ha)).symm
      (siZUnscale a ha x).toAdd : ℤ) = x.val.toAdd := by
    exact congrArg (fun y : siZ a => y.val.toAdd) ((siZUnscale a ha).symm_apply_apply x)
  rw [he, zsmul_eq_mul, mul_comm] at eq
  exact eq

private noncomputable def siZReduced (a b : ℕ) (ha : a ≠ 0) : siZ a →* SIResidue (b/a) :=
  ((Int.castAddHom (ZMod (b/a))).toMultiplicative).comp (siZUnscale a ha).toMonoidHom

private theorem siZReducedKernel (a b : ℕ) (ha : a ≠ 0) (d : a ∣ b) :
    (siZReduced a b ha).ker = (siZ b).subgroupOf (siZ a) := by
  ext x
  change (((siZUnscale a ha x).toAdd : ℤ) : ZMod (b/a)) = 0 ↔ (x.val : SIZ) ∈ siZ b
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, siMemZ, siZUnscaleCoordinate a ha x]
  have e : (b : ℤ) = (a : ℤ) * (↑(b/a) : ℤ) := by exact_mod_cast (Nat.mul_div_cancel' d).symm
  rw [e, mul_dvd_mul_iff_left (by exact_mod_cast ha : (a : ℤ) ≠ 0)]

private theorem siZReducedOnto (a b : ℕ) (ha : a ≠ 0) :
    Function.Surjective (siZReduced a b ha) := by
  intro t
  obtain ⟨x, e⟩ := ZMod.intCast_surjective t.toAdd
  refine ⟨(siZUnscale a ha).symm (Multiplicative.ofAdd x), ?_⟩
  change Multiplicative.ofAdd (↑((siZUnscale a ha)
    ((siZUnscale a ha).symm (Multiplicative.ofAdd x))).toAdd : ZMod (b/a)) = t
  rw [MulEquiv.apply_symm_apply]
  exact congrArg Multiplicative.ofAdd e

private noncomputable def siZQuotientModel (a b : ℕ) (ha : a ≠ 0) (d : a ∣ b) :
    siZ a ⧸ (siZ b).subgroupOf (siZ a) ≃* SIResidue (b/a) :=
  (QuotientGroup.quotientMulEquivOfEq (siZReducedKernel a b ha d).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (siZReduced a b ha) (siZReducedOnto a b ha))

private theorem siZQuotientSize (a b : ℕ) (ha : a ≠ 0) (d : a ∣ b) :
    Nat.card (siZ a ⧸ (siZ b).subgroupOf (siZ a)) = b/a :=
  (Nat.card_congr (siZQuotientModel a b ha d).toEquiv).trans (Nat.card_zmod (b/a))

private theorem siZSubgroupOfLCM (a b : ℕ) :
    (siZ b).subgroupOf (siZ a) = (siZ (a.lcm b)).subgroupOf (siZ a) := by
  ext x
  change x.val ∈ siZ b ↔ x.val ∈ siZ (a.lcm b)
  rw [← siZMeet]
  exact ⟨fun h => ⟨x.property,h⟩, fun h => h.2⟩

theorem secondIsoGcdAndLcmByDiamond (a b : ℕ) (apos : 0 < a) (_bpos : 0 < b) :
    (siZ a : Set SIZ) * (siZ b : Set SIZ) = siZ (a.gcd b) ∧ siZ a ⊓ siZ b = siZ (a.lcm b) ∧
    b / a.gcd b = a.lcm b / a ∧ a.gcd b * a.lcm b = a * b := by
  have card := diamondIndicesByMatchedCosets (siZ a) (siZ b) (siZ (a.gcd b)) (siZProduct a b).symm
  have gcdPos : 0 < a.gcd b := Nat.gcd_pos_of_pos_left _ apos
  rw [Subgroup.index_eq_card, Subgroup.index_eq_card, siZSubgroupOfLCM,
    siZQuotientSize a _ apos.ne' (Nat.dvd_lcm_left a b),
    siZQuotientSize _ b gcdPos.ne' (Nat.gcd_dvd_right a b)] at card
  refine ⟨siZProduct a b, siZMeet a b, card.symm, ?_⟩
  have eB := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
  have eL := Nat.mul_div_cancel' (Nat.dvd_lcm_left a b)
  calc
    a.gcd b * a.lcm b = a.gcd b * (a * (a.lcm b / a)) := congrArg _ eL.symm
    _ = a * (a.gcd b * (b / a.gcd b)) := by rw [card]; ac_rfl
    _ = a * b := congrArg _ eB

theorem secondIsoIntegerExampleTwelveAndEighteen :
    (siZ 12 : Set SIZ) * (siZ 18 : Set SIZ) = siZ 6 ∧ siZ 12 ⊓ siZ 18 = siZ 36 ∧
    Nat.card (siZ 6 ⧸ (siZ 18).subgroupOf (siZ 6)) = 3 ∧
    Nat.card (siZ 12 ⧸ (siZ 36).subgroupOf (siZ 12)) = 3 := by
  exact ⟨siZProduct 12 18, siZMeet 12 18,
    siZQuotientSize 6 18 (by decide) (by decide),
    siZQuotientSize 12 36 (by decide) (by decide)⟩

theorem secondIsoIntegerOpeningFourAndSix :
    (siZ 4 : Set SIZ) * (siZ 6 : Set SIZ) = siZ 2 ∧ siZ 4 ⊓ siZ 6 = siZ 12 ∧
    (∃ x y : ℤ, (2 : ℤ) = 4*x + 6*y) ∧
    Nat.card (siZ 2 ⧸ (siZ 6).subgroupOf (siZ 2)) = 3 ∧
    Nat.card (siZ 4 ⧸ (siZ 12).subgroupOf (siZ 4)) = 3 := by
  exact ⟨siZProduct 4 6, siZMeet 4 6, ⟨2, -1, by decide⟩,
    siZQuotientSize 2 6 (by decide) (by decide), siZQuotientSize 4 12 (by decide) (by decide)⟩

private def siIntegerModularImages : SIResidue 12 → SIResidue 6 :=
  fun x => Multiplicative.ofAdd (x.toAdd.val : ZMod 6)

theorem secondIsoIntegerOpeningValues :
    siIntegerModularImages (Multiplicative.ofAdd 0) = Multiplicative.ofAdd 0 ∧
    siIntegerModularImages (Multiplicative.ofAdd 4) = Multiplicative.ofAdd 4 ∧
    siIntegerModularImages (Multiplicative.ofAdd 8) = Multiplicative.ofAdd 2 ∧
    (∀ k : ℤ, siIntegerModularImages (Multiplicative.ofAdd ((4*k : ℤ) : ZMod 12)) =
      Multiplicative.ofAdd ((4*k : ℤ) : ZMod 6)) := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro k
  change (((↑(4*k : ℤ) : ZMod 12).val : ℕ) : ZMod 6) = ↑(4*k : ℤ)
  rw [← ZMod.cast_eq_val]
  exact ZMod.cast_intCast (by decide : 6 ∣ 12) _

theorem secondIsoIntegerOpeningOnCosets (k : ℤ) :
    let h : siZ 4 := ⟨Multiplicative.ofAdd (4*k), (siMemZ 4 _).mpr ⟨k,rfl⟩⟩
    secondIsoByRestriction (siZ 4) (siZ 6) h =
      (⟨h.val, Subgroup.mem_sup_left h.property⟩ : ↥(siZ 4 ⊔ siZ 6 : Subgroup SIZ)) :=
  secondIsoByRestriction_apply _ _ _

end IntegerDiamondExamples

end

section

section DihedralExamples

open Subgroup
open scoped Pointwise

private abbrev SID (n : ℕ) := DihedralGroup n
private abbrev SIC2 := Multiplicative (ZMod 2)
private def siReflection (n : ℕ) : SID n := DihedralGroup.sr 0
private def siRotation (n : ℕ) : SID n := DihedralGroup.r 1
private def siBit : SIC2 := Multiplicative.ofAdd 1

private def siDParityValue (n : ℕ) : SID n → SIC2
  | .r _ => 1
  | .sr _ => siBit

private def siDParity (n : ℕ) : SID n →* SIC2 where
  toFun := siDParityValue n
  map_one' := rfl
  map_mul' x y := by
    cases x <;> cases y <;> first | rfl | (change (1 : SIC2) = siBit * siBit; decide)

private def siDRotations (n : ℕ) := (siDParity n).ker

private theorem siDRotationsGenerated (n : ℕ) :
    siDRotations n = zpowers (siRotation n) := by
  ext x
  rw [Subgroup.mem_zpowers_iff]
  cases x with
  | r i =>
    have mi : DihedralGroup.r i ∈ siDRotations n := rfl
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective i
    exact ⟨fun _ => ⟨k, DihedralGroup.r_one_zpow k⟩, fun _ => mi⟩
  | sr i =>
    have no : DihedralGroup.sr i ∉ siDRotations n :=
      (by decide : siBit ≠ 1)
    exact ⟨fun hx => (no hx).elim, by
      rintro ⟨k,h⟩
      change (DihedralGroup.r (1 : ZMod n)) ^ k = DihedralGroup.sr i at h
      rw [DihedralGroup.r_one_zpow] at h
      cases h⟩

private def siDRotationsCoordinate (n : ℕ) : Multiplicative (ZMod n) ≃* siDRotations n where
  toFun x := ⟨DihedralGroup.r x.toAdd, rfl⟩
  invFun x := match x.val with
    | .r i => Multiplicative.ofAdd i
    | .sr _ => 1
  left_inv _ := rfl
  right_inv x := by
    rcases x with ⟨x,h⟩
    cases x with
    | r i => rfl
    | sr i => exact ((by decide : siBit ≠ 1) h).elim
  map_mul' _ _ := rfl

private theorem siReflectionOrder (n : ℕ) : orderOf (siReflection n) = 2 := by
  apply orderOf_eq_prime (p := 2)
  · change DihedralGroup.sr (0 : ZMod n) ^ 2 = 1
    rw [pow_two, DihedralGroup.sr_mul_sr, sub_self]
    rfl
  · intro h
    change DihedralGroup.sr (0 : ZMod n) = DihedralGroup.r 0 at h
    cases h

private theorem siReflectionMem (n : ℕ) (g : SID n) :
    g ∈ zpowers (siReflection n) ↔ g = 1 ∨ g = siReflection n := by
  rw [Subgroup.mem_zpowers_iff]
  constructor
  · rintro ⟨k, rfl⟩
    rw [← zpow_mod_orderOf, siReflectionOrder]
    have r : k % 2 = 0 ∨ k % 2 = 1 := by omega
    rcases r with r | r <;> simp [r]
  · rintro (rfl | rfl)
    · exact ⟨0, zpow_zero _⟩
    · exact ⟨1, zpow_one _⟩

private theorem siDComplementMeet (n : ℕ) : zpowers (siReflection n) ⊓ siDRotations n = ⊥ := by
  ext x
  change (x ∈ zpowers (siReflection n) ∧ x ∈ siDRotations n) ↔ x = 1
  rw [siReflectionMem]
  constructor
  · rintro ⟨rfl | rfl,h⟩
    · rfl
    · exact ((by decide : siBit ≠ 1) h).elim
  · rintro rfl
    exact ⟨Or.inl rfl, (siDRotations n).one_mem⟩

private theorem siDComplementJoin (n : ℕ) : zpowers (siReflection n) ⊔ siDRotations n = ⊤ := by
  let : (siDRotations n).Normal := by change (siDParity n).ker.Normal; infer_instance
  apply top_unique
  intro x _
  change x ∈ ((zpowers (siReflection n) ⊔ siDRotations n : Subgroup (SID n)) : Set (SID n))
  rw [normalProductByProjectionIsJoin]
  cases x with
  | r i =>
    exact ⟨1, (zpowers _).one_mem, DihedralGroup.r i, rfl, one_mul _⟩
  | sr i =>
    exact ⟨siReflection n, mem_zpowers _, DihedralGroup.r i, rfl, by
      change DihedralGroup.sr (0 : ZMod n) * DihedralGroup.r i = DihedralGroup.sr i
      rw [DihedralGroup.sr_mul_r, zero_add]⟩

private instance siDRotationsNormal (n : ℕ) : (siDRotations n).Normal := by
  change (siDParity n).ker.Normal
  infer_instance

noncomputable def secondIsoDihedralOverRotations (n : ℕ) :
    SID n ⧸ siDRotations n ≃* zpowers (siReflection n) :=
  complementIsoOfWholeProduct _ _ (siDComplementMeet n) (siDComplementJoin n)

theorem secondIsoDihedralRotations (n : ℕ) (positive : 0 < n) :
    Nat.card (SID n) = 2*n ∧ orderOf (siRotation n) = n ∧
    siDRotations n = zpowers (siRotation n) ∧ (siDRotations n).index = 2 ∧
    Nat.card (zpowers (siReflection n)) = 2 ∧
    zpowers (siReflection n) ⊓ siDRotations n = ⊥ ∧
    zpowers (siReflection n) ⊔ siDRotations n = ⊤ := by
  have ncard : Nat.card (siDRotations n) = n :=
    (Nat.card_congr (siDRotationsCoordinate n).toEquiv).symm.trans (Nat.card_zmod n)
  have size := (siDRotations n).card_mul_index
  rw [ncard, DihedralGroup.nat_card, Nat.mul_comm 2 n] at size
  exact ⟨DihedralGroup.nat_card, DihedralGroup.orderOf_r_one, siDRotationsGenerated n,
    Nat.eq_of_mul_eq_mul_left positive size, (Nat.card_zpowers _).trans (siReflectionOrder n),
    siDComplementMeet n, siDComplementJoin n⟩

private def siD6NSet : Finset (SID 6) := {1, (siRotation 6)^2, (siRotation 6)^4}
private def siD6HSet : Finset (SID 6) := {1, (siRotation 6)^3, siReflection 6, (siRotation 6)^3 * siReflection 6}
private def siD6N : Subgroup (SID 6) := siFiniteSubgroup siD6NSet (by decide) (by decide) (by decide)
private def siD6H : Subgroup (SID 6) := siFiniteSubgroup siD6HSet (by decide) (by decide) (by decide)

private instance siD6NNormal : siD6N.Normal where
  conj_mem n hn g :=
    (by decide : ∀ n : SID 6, n ∈ siD6NSet → ∀ g : SID 6, g*n*g⁻¹ ∈ siD6NSet) n hn g

private theorem siD6Meet : siD6H ⊓ siD6N = ⊥ := by
  ext x
  change (x ∈ siD6HSet ∧ x ∈ siD6NSet) ↔ x = 1
  exact (by decide : ∀ x : SID 6, (x ∈ siD6HSet ∧ x ∈ siD6NSet) ↔ x = 1) x

private theorem siD6Join : siD6H ⊔ siD6N = ⊤ := by
  have sizeH : Nat.card siD6H = 4 := (Nat.card_eq_finsetCard siD6HSet).trans (by decide)
  have sizeN : Nat.card siD6N = 3 := (Nat.card_eq_finsetCard siD6NSet).trans (by decide)
  have meetSize : Nat.card (siD6H ⊓ siD6N : Subgroup (SID 6)) = 1 := by
    rw [siD6Meet, Subgroup.card_bot]
  have count := diamondSizeByCosetCount siD6H siD6N
  rw [sizeH, sizeN, meetSize, ← normalProductByProjectionIsJoin] at count
  have all := DihedralGroup.nat_card (n := 6)
  apply Subgroup.eq_top_of_card_eq
  exact (Nat.card_coe_set_eq _).trans (count.trans all.symm)

noncomputable def secondIsoD6OverEvenRotations :
    SID 6 ⧸ siD6N ≃* siD6H :=
  complementIsoOfWholeProduct _ _ siD6Meet siD6Join

theorem secondIsoD6KleinComplementFacts :
    siReflection 6 * (siRotation 6)^2 * (siReflection 6)⁻¹ = (siRotation 6)^4 ∧
    siReflection 6 * (siRotation 6)^3 = (siRotation 6)^3 * siReflection 6 ∧
    orderOf ((siRotation 6)^3) = 2 ∧ orderOf (siReflection 6) = 2 ∧
    orderOf ((siRotation 6)^3 * siReflection 6) = 2 ∧
    Nat.card siD6N = 3 ∧ Nat.card siD6H = 4 ∧
    IsKleinFour siD6H ∧ siD6H ⊓ siD6N = ⊥ ∧ siD6H ⊔ siD6N = ⊤ := by
  have four : Nat.card siD6H = 4 := (Nat.card_eq_finsetCard siD6HSet).trans (by decide)
  refine ⟨by decide, by decide, orderOf_eq_prime (p:=2) (by decide) (by decide),
    siReflectionOrder 6, orderOf_eq_prime (p:=2) (by decide) (by decide),
    (Nat.card_eq_finsetCard siD6NSet).trans (by decide), four, ?_, siD6Meet, siD6Join⟩
  constructor
  · exact four
  · let : Nontrivial siD6H := ⟨⟨1, ⟨siReflection 6, (by decide : siReflection 6 ∈ siD6HSet)⟩,
      fun h => (by decide : (1 : SID 6) ≠ siReflection 6) (congrArg (fun x : siD6H => x.val) h)⟩⟩
    apply (Monoid.exponent_eq_prime_iff Nat.prime_two).mpr
    intro x h
    exact orderOf_eq_prime (p := 2)
      (Subtype.ext ((by decide : ∀ x : SID 6, x ∈ siD6HSet → x^2 = 1) x.val x.property)) h

end DihedralExamples

end

section

section S3Counterexamples

open Finset Subgroup
open scoped Pointwise

private def siS3t : SIS3 := Equiv.swap 0 1
private def siS3u : SIS3 := Equiv.swap 0 2
private def siS3v : SIS3 := Equiv.swap 1 2
private def siS3p : SIS3 := siS3t * siS3v
private def siS3TSet : Finset SIS3 := {1, siS3t}
private def siS3USet : Finset SIS3 := {1, siS3u}
private def siS3ThreeSet : Finset SIS3 := {1, siS3p, siS3p^2}
private def siS3T : Subgroup SIS3 := siFiniteSubgroup siS3TSet (by decide) (by decide) (by decide)
private def siS3U : Subgroup SIS3 := siFiniteSubgroup siS3USet (by decide) (by decide) (by decide)
private def siS3Three : Subgroup SIS3 := siFiniteSubgroup siS3ThreeSet (by decide) (by decide) (by decide)

private theorem siS3ProductTable : siFiniteProduct siS3TSet siS3USet = {1, siS3t, siS3u, siS3p⁻¹} := by decide

theorem secondIsoFalseProductOfSubgroups :
    (siS3T : Set SIS3) * (siS3U : Set SIS3) = (({1, siS3t, siS3u, siS3p⁻¹} : Finset SIS3) : Set SIS3) ∧
    ((siS3T : Set SIS3) * (siS3U : Set SIS3)).ncard = 4 ∧
    Nat.card SIS3 = 6 ∧
    siS3u * siS3t = siS3p ∧ siS3u * siS3t ∉ (siS3T : Set SIS3) * (siS3U : Set SIS3) ∧
    siS3t⁻¹ * siS3u * siS3t = siS3v ∧ siS3v ∉ siS3U ∧
    (siS3T : Set SIS3) * (siS3U : Set SIS3) =
      (siS3U : Set SIS3) ∪ siS3t • (siS3U : Set SIS3) ∧
    ¬ ∃ S : Subgroup SIS3, (S : Set SIS3) = (siS3T : Set SIS3) * (siS3U : Set SIS3) := by
  have table : (siS3T : Set SIS3) * (siS3U : Set SIS3) =
      (({1, siS3t, siS3u, siS3p⁻¹} : Finset SIS3) : Set SIS3) := by
    change (siS3TSet : Set SIS3) * (siS3USet : Set SIS3) = _
    rw [← siFiniteProductCarrier, siS3ProductTable]
  have four : ((siS3T : Set SIS3) * (siS3U : Set SIS3)).ncard = 4 := by
    rw [table, Set.ncard_coe_finset]
    decide
  have six : Nat.card SIS3 = 6 := Nat.card_eq_fintype_card.trans (by decide)
  refine ⟨table, four, six, by decide, ?_, by decide, (by decide : siS3v ∉ siS3USet), ?_, ?_⟩
  · rw [table]
    exact (by decide : siS3u * siS3t ∉ ({1, siS3t, siS3u, siS3p⁻¹} : Finset SIS3))
  · rw [table]
    ext x
    simp only [Set.mem_union, mem_leftCoset_iff]
    change x ∈ ({1, siS3t, siS3u, siS3p⁻¹} : Finset SIS3) ↔ x ∈ siS3USet ∨ siS3t⁻¹*x ∈ siS3USet
    exact (by decide : ∀ x : SIS3, x ∈ ({1, siS3t, siS3u, siS3p⁻¹} : Finset SIS3) ↔
      x ∈ siS3USet ∨ siS3t⁻¹*x ∈ siS3USet) x
  · rintro ⟨S, h⟩
    have d := S.card_subgroup_dvd_card
    have size : Nat.card S = 4 := by
      change Nat.card (S : Set SIS3) = 4
      rw [h]
      exact (Nat.card_coe_set_eq _).trans four
    rw [size, six] at d
    exact (by decide : ¬ (4 : ℕ) ∣ 6) d

private instance siS3ThreeNormal : siS3Three.Normal where
  conj_mem n hn g :=
    (by decide : ∀ n : SIS3, n ∈ siS3ThreeSet → ∀ g : SIS3, g*n*g⁻¹ ∈ siS3ThreeSet) n hn g

private theorem siS3Join : siS3T ⊔ siS3Three = ⊤ := by
  ext x
  change x ∈ ((siS3T ⊔ siS3Three : Subgroup SIS3) : Set SIS3) ↔ x ∈ (Set.univ : Set SIS3)
  rw [normalProductByProjectionIsJoin]
  change x ∈ (siS3TSet : Set SIS3) * (siS3ThreeSet : Set SIS3) ↔ _
  rw [← siFiniteProductCarrier, show siFiniteProduct siS3TSet siS3ThreeSet = univ by decide,
    Finset.coe_univ]

private theorem siS3Meet : siS3T ⊓ siS3Three = ⊥ := by
  ext x
  change (x ∈ siS3TSet ∧ x ∈ siS3ThreeSet) ↔ x = 1
  exact (by decide : ∀ x : SIS3, (x ∈ siS3TSet ∧ x ∈ siS3ThreeSet) ↔ x = 1) x

theorem secondIsoFalseOtherSideOfDiamond :
    siS3T ⊔ siS3Three = ⊤ ∧ siS3T ⊓ siS3Three = ⊥ ∧
    siS3T.index = 3 ∧ (siS3T.subgroupOf siS3Three).index = 3 ∧
    siS3p * siS3t * siS3p⁻¹ = siS3v ∧ siS3v ∉ siS3T ∧
    ¬ siS3T.Normal ∧
    siS3u • (siS3T : Set SIS3) = {siS3u, siS3p} ∧
    siS3p • (siS3T : Set SIS3) = {siS3u, siS3p} ∧
    siS3u * siS3u = 1 ∧ siS3p * siS3u = siS3v ∧
    ((siS3u * siS3u : SIS3) : SIS3 ⧸ siS3T) ≠ (siS3p * siS3u : SIS3 ⧸ siS3T) := by
  have three : Nat.card siS3Three = 3 := (Nat.card_eq_finsetCard siS3ThreeSet).trans (by decide)
  have two : Nat.card siS3T = 2 := (Nat.card_eq_finsetCard siS3TSet).trans (by decide)
  have six : Nat.card SIS3 = 6 := Nat.card_eq_fintype_card.trans (by decide)
  have conj : siS3p * siS3t * siS3p⁻¹ = siS3v := by decide
  have vOut : siS3v ∉ siS3T := (by decide : siS3v ∉ siS3TSet)
  refine ⟨siS3Join, siS3Meet, ?_, ?_, conj, vOut, ?_, ?_, ?_, by decide, by decide, ?_⟩
  · rw [Subgroup.index_eq_card_div, six, two]
  · have zero : siS3T.subgroupOf siS3Three = ⊥ := by
      ext x
      change x.val ∈ siS3T ↔ x = 1
      constructor
      · intro hx
        have both : x.val ∈ siS3T ⊓ siS3Three := ⟨hx,x.property⟩
        rw [siS3Meet, Subgroup.mem_bot] at both
        exact Subtype.ext both
      · rintro rfl
        exact siS3T.one_mem
    rw [zero, Subgroup.index_bot, three]
  · intro hn
    have inside := hn.conj_mem _ (by change siS3t ∈ siS3TSet; decide) siS3p
    rw [conj] at inside
    exact vOut inside
  · ext x
    rw [mem_leftCoset_iff]
    change siS3u⁻¹*x ∈ siS3TSet ↔ x ∈ ({siS3u, siS3p} : Set SIS3)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    exact (by decide : ∀ x : SIS3, siS3u⁻¹*x ∈ siS3TSet ↔ x = siS3u ∨ x = siS3p) x
  · ext x
    rw [mem_leftCoset_iff]
    change siS3p⁻¹*x ∈ siS3TSet ↔ x ∈ ({siS3u, siS3p} : Set SIS3)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    exact (by decide : ∀ x : SIS3, siS3p⁻¹*x ∈ siS3TSet ↔ x = siS3u ∨ x = siS3p) x
  · intro equality
    exact (by decide : (siS3u * siS3u)⁻¹ * (siS3p * siS3u) ∉ siS3TSet) (QuotientGroup.eq.mp equality)

end S3Counterexamples

end

section

section FractionAnalogies

open Subgroup
open scoped Pointwise

private abbrev SIC4 := Multiplicative (ZMod 4)
private abbrev SIAbelian8 := SIC4 × SIC2
private def siC4a : SIC4 := Multiplicative.ofAdd 1
private def siC4NSet : Finset SIC4 := {1, siC4a ^ 2}
private def siC4N : Subgroup SIC4 := siFiniteSubgroup siC4NSet (by decide) (by decide) (by decide)

theorem secondIsoEqualQuotientsCanHaveUnequalDenominators :
    ∃ H K : Subgroup SIAbelian8, Nonempty ((SIAbelian8 ⧸ H) ≃* (SIAbelian8 ⧸ K)) ∧
      ¬ Nonempty (H ≃* K) :=
  ⟨_, _, FirstIsomorphism.firstIsoDistinctOrderFourSubgroupsIsomorphicQuotients.1,
    FirstIsomorphism.firstIsoDistinctOrderFourSubgroupsIsomorphicQuotients.2.2.2⟩

theorem secondIsoEqualDenominatorsCanGiveUnequalQuotients :
    ∃ H K : Subgroup SIAbelian8, Nonempty (H ≃* K) ∧
      ¬ Nonempty ((SIAbelian8 ⧸ H) ≃* (SIAbelian8 ⧸ K)) :=
  ⟨_, _, FirstIsomorphism.firstIsoIsomorphicOrderTwoSubgroupsDistinctQuotients.2.2.2.2.1,
    FirstIsomorphism.firstIsoIsomorphicOrderTwoSubgroupsDistinctQuotients.2.2.2.2.2⟩

private def siMixedA : SIAbelian8 := (siC4a, 1)
private def siMixedB : SIAbelian8 := (1, siBit)
private def siCommonSet : Finset SIAbelian8 := {1, siMixedA ^ 2}
private def siFirstFourSet : Finset SIAbelian8 := {1, siMixedA, siMixedA ^ 2, siMixedA ^ 3}
private def siSecondFourSet : Finset SIAbelian8 := {1, siMixedA ^ 2, siMixedB, siMixedA ^ 2 * siMixedB}
private def siCommon : Subgroup SIAbelian8 := siFiniteSubgroup siCommonSet (by decide) (by decide) (by decide)
private def siFirstFour : Subgroup SIAbelian8 := siFiniteSubgroup siFirstFourSet (by decide) (by decide) (by decide)
private def siSecondFour : Subgroup SIAbelian8 := siFiniteSubgroup siSecondFourSet (by decide) (by decide) (by decide)

private theorem siCommonLeFirst : siCommon ≤ siFirstFour :=
  (by decide : ∀ x : SIAbelian8, x ∈ siCommonSet → x ∈ siFirstFourSet)

private theorem siCommonLeSecond : siCommon ≤ siSecondFour :=
  (by decide : ∀ x : SIAbelian8, x ∈ siCommonSet → x ∈ siSecondFourSet)

private theorem siFourToQuotientCount (H : Subgroup SIAbelian8) (subset : siCommon ≤ H)
    (card : Nat.card H = 4) : Nat.card (H ⧸ siCommon.subgroupOf H) = 2 := by
  have two : Nat.card siCommon = 2 := (Nat.card_eq_finsetCard siCommonSet).trans (by decide)
  rw [← Subgroup.index_eq_card, Subgroup.index_eq_card_div, card,
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe subset).toEquiv, two]

theorem secondIsoCrossMultiplyingFails :
    Nonempty (siCommon.subgroupOf siFirstFour ≃* siCommon.subgroupOf siSecondFour) ∧
    Nat.card (siFirstFour ⧸ siCommon.subgroupOf siFirstFour) = 2 ∧
    Nat.card (siSecondFour ⧸ siCommon.subgroupOf siSecondFour) = 2 ∧
    Nonempty ((siFirstFour ⧸ siCommon.subgroupOf siFirstFour) ≃*
      (siSecondFour ⧸ siCommon.subgroupOf siSecondFour)) ∧
    ¬ Nonempty (siFirstFour ≃* siSecondFour) := by
  have c1 : Nat.card siFirstFour = 4 := (Nat.card_eq_finsetCard siFirstFourSet).trans (by decide)
  have c2 : Nat.card siSecondFour = 4 := (Nat.card_eq_finsetCard siSecondFourSet).trans (by decide)
  have q1 := siFourToQuotientCount siFirstFour siCommonLeFirst c1
  have q2 := siFourToQuotientCount siSecondFour siCommonLeSecond c2
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨⟨(Subgroup.subgroupOfEquivOfLe siCommonLeFirst).trans
    (Subgroup.subgroupOfEquivOfLe siCommonLeSecond).symm⟩, q1, q2,
    ⟨mulEquivOfPrimeCardEq q1 q2⟩, ?_⟩
  rintro ⟨e⟩
  let a : siFirstFour := ⟨siMixedA, (by decide : siMixedA ∈ siFirstFourSet)⟩
  have all : ∀ x : SIAbelian8, x ∈ siSecondFourSet → x^2 = 1 := by decide
  have square : e a ^ 2 = 1 := Subtype.ext (all _ (e a).property)
  have impossible : a ^ 2 = 1 := e.injective (by rw [map_pow, map_one, square])
  exact (by decide : siMixedA ^ 2 ≠ 1) (congrArg (fun x : siFirstFour => x.val) impossible)

theorem secondIsoOverlapCannotBeCancelled :
    (⊤ : Subgroup SIC4) ⊔ siC4N = ⊤ ∧ (⊤ : Subgroup SIC4) ⊓ siC4N = siC4N ∧
    Nat.card siC4N = 2 ∧ Nat.card (SIC4 ⧸ siC4N) = 2 ∧
    ((siC4a^2 : SIC4) : SIC4 ⧸ siC4N) = 1 ∧ siC4a^2 ≠ 1 ∧
    ¬ Nonempty ((SIC4 ⧸ siC4N) ≃* SIC4) := by
  have card : Nat.card SIC4 = 4 := Nat.card_zmod 4
  have ncard : Nat.card siC4N = 2 := (Nat.card_eq_finsetCard siC4NSet).trans (by decide)
  have qcard : Nat.card (SIC4 ⧸ siC4N) = 2 := by
    rw [← Subgroup.index_eq_card, Subgroup.index_eq_card_div, card, ncard]
  refine ⟨top_sup_eq _, top_inf_eq _, ncard, qcard, ?_, by decide, ?_⟩
  · rw [QuotientGroup.eq_one_iff]
    exact (by decide : siC4a ^ 2 ∈ siC4NSet)
  · rintro ⟨e⟩
    have impossible := Nat.card_congr e.toEquiv
    rw [card,qcard] at impossible
    omega

theorem secondIsoFiniteCancellationForcesTrivialOverlap {G : Type*} [Group G] [Finite G]
    (H N : Subgroup G) [N.Normal]
    (e : ((H ⊔ N : Subgroup G) ⧸ N.subgroupOf (H ⊔ N)) ≃* H) :
    H ⊓ N = ⊥ := by
  have size := Nat.card_congr ((secondIsoByRestriction H N).trans e).toEquiv
  rw [← Subgroup.index_eq_card] at size
  have identity := (N.subgroupOf H).card_mul_index
  rw [size] at identity
  have one : Nat.card (N.subgroupOf H) = 1 := by
    have pos : 0 < Nat.card H := Nat.card_pos
    exact Nat.eq_of_mul_eq_mul_right pos (identity.trans (one_mul _).symm)
  have trivial := Subgroup.eq_bot_of_card_eq (N.subgroupOf H) one
  ext x
  constructor
  · rintro hx
    have inside : (⟨x,hx.1⟩ : H) ∈ N.subgroupOf H := hx.2
    rw [trivial, Subgroup.mem_bot] at inside
    exact Subgroup.mem_bot.mpr (congrArg (fun y : H => y.val) inside)
  · intro hx
    rw [Subgroup.mem_bot] at hx
    subst x
    exact (H ⊓ N).one_mem

end FractionAnalogies

end

section

section SupplementalNamedClaims

open Subgroup
open scoped Pointwise

private def siIntegerRepresentative (a : ℕ) (k : ℤ) : siZ a :=
  ⟨Multiplicative.ofAdd ((a : ℤ) * k), (siMemZ a _).mpr ⟨k, rfl⟩⟩

private theorem siIntegerRepresentativeModel (a b : ℕ) (a0 : a ≠ 0) (ab : a ∣ b) (k : ℤ) :
    siZQuotientModel a b a0 ab (siIntegerRepresentative a k) = Multiplicative.ofAdd (k : ZMod (b/a)) := by
  unfold siZQuotientModel
  rw [MulEquiv.trans_apply, QuotientGroup.quotientMulEquivOfEq_mk]
  change Multiplicative.ofAdd (↑(siZUnscale a a0 (siIntegerRepresentative a k)).toAdd : ZMod (b/a)) = _
  have coord := siZUnscaleCoordinate a a0 (siIntegerRepresentative a k)
  change (a : ℤ)*k = (a : ℤ)*_ at coord
  rw [← mul_left_cancel₀ (by exact_mod_cast a0 : (a : ℤ) ≠ 0) coord]

private theorem siIntegerRepresentativesWhenThree (a b : ℕ) (a0 : a ≠ 0) (ab : a ∣ b)
    (three : b/a = 3) (q : siZ a ⧸ (siZ b).subgroupOf (siZ a)) :
    q = (siIntegerRepresentative a 0 : siZ a ⧸ (siZ b).subgroupOf (siZ a)) ∨
    q = (siIntegerRepresentative a 1 : siZ a ⧸ (siZ b).subgroupOf (siZ a)) ∨
    q = (siIntegerRepresentative a 2 : siZ a ⧸ (siZ b).subgroupOf (siZ a)) := by
  have finite : ∀ x : SIResidue (b/a), x = Multiplicative.ofAdd ((0 : ℤ) : ZMod (b/a)) ∨
      x = Multiplicative.ofAdd ((1 : ℤ) : ZMod (b/a)) ∨ x = Multiplicative.ofAdd ((2 : ℤ) : ZMod (b/a)) := by
    rw [three]
    decide
  let e := siZQuotientModel a b a0 ab
  rcases finite (e q) with h | h | h
  · exact Or.inl (e.injective (h.trans (siIntegerRepresentativeModel a b a0 ab 0).symm))
  · exact Or.inr (Or.inl (e.injective (h.trans (siIntegerRepresentativeModel a b a0 ab 1).symm)))
  · exact Or.inr (Or.inr (e.injective (h.trans (siIntegerRepresentativeModel a b a0 ab 2).symm)))

theorem secondIsoOpeningIntegerCosetLists :
    (∀ q : siZ 4 ⧸ (siZ 12).subgroupOf (siZ 4),
      q = (siIntegerRepresentative 4 0 : siZ 4 ⧸ (siZ 12).subgroupOf (siZ 4)) ∨
      q = (siIntegerRepresentative 4 1 : siZ 4 ⧸ (siZ 12).subgroupOf (siZ 4)) ∨
      q = (siIntegerRepresentative 4 2 : siZ 4 ⧸ (siZ 12).subgroupOf (siZ 4))) ∧
    (∀ q : siZ 2 ⧸ (siZ 6).subgroupOf (siZ 2),
      q = (siIntegerRepresentative 2 0 : siZ 2 ⧸ (siZ 6).subgroupOf (siZ 2)) ∨
      q = (siIntegerRepresentative 2 1 : siZ 2 ⧸ (siZ 6).subgroupOf (siZ 2)) ∨
      q = (siIntegerRepresentative 2 2 : siZ 2 ⧸ (siZ 6).subgroupOf (siZ 2))) :=
  ⟨siIntegerRepresentativesWhenThree 4 12 (by decide) (by decide) (by decide),
    siIntegerRepresentativesWhenThree 2 6 (by decide) (by decide) (by decide)⟩

theorem secondIsoD6EvenRotationsGenerated :
    siD6N = zpowers ((siRotation 6)^2) := by
  ext x
  change x ∈ siD6NSet ↔ x ∈ zpowers ((siRotation 6)^2)
  have order : orderOf ((siRotation 6)^2) = 3 :=
    orderOf_eq_prime (p := 3) (by decide) (by decide)
  rw [mem_zpowers_iff]
  constructor
  · intro hx
    obtain ⟨k,hk⟩ := (by decide : ∀ x : SID 6, x ∈ siD6NSet →
      ∃ k : Fin 3, ((siRotation 6)^2)^k.val = x) x hx
    exact ⟨k.val, by exact_mod_cast hk⟩
  · rintro ⟨k,rfl⟩
    rw [← zpow_mod_orderOf, order]
    change ((siRotation 6)^2) ^ (k % (3 : ℤ)) ∈ siD6NSet
    have low : 0 ≤ k % (3 : ℤ) := Int.emod_nonneg _ (by decide)
    have high : k % (3 : ℤ) < 3 := Int.emod_lt_of_pos _ (by decide)
    let j : Fin 3 := ⟨(k % 3).toNat, by omega⟩
    have eq : (j.val : ℤ) = k % 3 := Int.toNat_of_nonneg low
    rw [← eq, zpow_natCast]
    exact (by decide : ∀ k : Fin 3, ((siRotation 6)^2)^k.val ∈ siD6NSet) j

theorem secondIsoFalseProductNoSmaller [Group G] [Finite G]
    (h : Nat.card G ≤ 5) (H N : Subgroup G) : ∃ P : Subgroup G, (P : Set G) = (H : Set G) * (N : Set G) :=
  Arche.Lessons.Cosets.SubgroupProducts.exercise02NoSmallerCounterexample h H N

end SupplementalNamedClaims

end

section

section SecondIsoExercise01

open AddSubgroup

private abbrev secondIsoEx01H := zmultiples (10 : ℤ)
private abbrev secondIsoEx01N := zmultiples (15 : ℤ)
private abbrev secondIsoEx01P := secondIsoEx01H ⊔ secondIsoEx01N

private theorem secondIsoEx01MemMultiples (m x : ℤ) :
    x ∈ zmultiples m ↔ m ∣ x := by
  rw [mem_zmultiples_iff, dvd_def]
  exact ⟨fun ⟨k, h⟩ => ⟨k, h.symm.trans (Int.mul_comm _ _)⟩,
    fun ⟨k, h⟩ => ⟨k, (Int.mul_comm _ _).trans h.symm⟩⟩

theorem secondIsoEx01SumAndIntersection :
    secondIsoEx01P = zmultiples (5 : ℤ) ∧ secondIsoEx01H ⊓ secondIsoEx01N = zmultiples (30 : ℤ) := by
  constructor
  · ext x
    rw [AddSubgroup.mem_sup, secondIsoEx01MemMultiples]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      have ha' := (secondIsoEx01MemMultiples _ _).mp ha
      have hb' := (secondIsoEx01MemMultiples _ _).mp hb
      exact dvd_add (dvd_trans (by decide : (5 : ℤ) ∣ 10) ha')
        (dvd_trans (by decide : (5 : ℤ) ∣ 15) hb')
    · rintro ⟨k, rfl⟩
      have one : (5 : ℤ) = 10 * (-1) + 15 * 1 := by decide
      refine ⟨10 * (-k), (secondIsoEx01MemMultiples _ _).mpr ⟨-k, rfl⟩,
        15 * k, (secondIsoEx01MemMultiples _ _).mpr ⟨k, rfl⟩, ?_⟩
      linarith
  · ext x
    change (x ∈ secondIsoEx01H ∧ x ∈ secondIsoEx01N) ↔ _
    rw [secondIsoEx01MemMultiples, secondIsoEx01MemMultiples, secondIsoEx01MemMultiples]
    omega

private abbrev SecondIsoEx01QH := secondIsoEx01H ⧸ secondIsoEx01N.addSubgroupOf secondIsoEx01H
private abbrev SecondIsoEx01QP := secondIsoEx01P ⧸ secondIsoEx01N.addSubgroupOf secondIsoEx01P

private def secondIsoEx01Inc : secondIsoEx01H →+ secondIsoEx01P :=
  AddSubgroup.inclusion le_sup_left

private abbrev secondIsoEx01F : secondIsoEx01H →+ SecondIsoEx01QP :=
  (QuotientAddGroup.mk' _).comp secondIsoEx01Inc

private theorem secondIsoEx01FKer : secondIsoEx01F.ker = secondIsoEx01N.addSubgroupOf secondIsoEx01H := by
  ext h
  change QuotientAddGroup.mk' (secondIsoEx01N.addSubgroupOf secondIsoEx01P) (secondIsoEx01Inc h) = 0 ↔
    (h : ℤ) ∈ secondIsoEx01N
  exact QuotientAddGroup.eq_zero_iff _

private theorem secondIsoEx01FOnto : Function.Surjective secondIsoEx01F := by
  intro q
  obtain ⟨⟨x, hx⟩, rfl⟩ := QuotientAddGroup.mk'_surjective (secondIsoEx01N.addSubgroupOf secondIsoEx01P) q
  obtain ⟨a, ha, b, hb, rfl⟩ := AddSubgroup.mem_sup.mp hx
  refine ⟨⟨a, ha⟩, ?_⟩
  change ((⟨a, AddSubgroup.mem_sup_left ha⟩ : secondIsoEx01P) : SecondIsoEx01QP) =
    ((⟨a + b, hx⟩ : secondIsoEx01P) : SecondIsoEx01QP)
  rw [QuotientAddGroup.eq]
  change -a + (a + b) ∈ secondIsoEx01N
  simpa only [← add_assoc, neg_add_cancel, zero_add] using hb

noncomputable def secondIsoEx01ByRepresentatives : SecondIsoEx01QH ≃+ SecondIsoEx01QP :=
  (QuotientAddGroup.quotientAddEquivOfEq secondIsoEx01FKer.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective secondIsoEx01F secondIsoEx01FOnto)

theorem secondIsoEx01ByRepresentatives_apply (h : secondIsoEx01H) :
    secondIsoEx01ByRepresentatives (h : SecondIsoEx01QH) = (secondIsoEx01Inc h : SecondIsoEx01QP) := rfl

private noncomputable def secondIsoEx01ThreeCosets {A : Type*} [AddGroup A] (B : AddSubgroup A) [B.Normal]
    (a : A) (gen : ∀ x : A, ∃ k : ℤ, k • a = x)
    (period : ∀ k : ℤ, k • a ∈ B ↔ (3 : ℤ) ∣ k) : Fin 3 ≃ (A ⧸ B) := by
  let rep : Fin 3 → A ⧸ B := fun i => QuotientAddGroup.mk' B ((i.val : ℤ) • a)
  have same (x y : ℤ) :
      QuotientAddGroup.mk' B (x • a) = QuotientAddGroup.mk' B (y • a) ↔ (3 : ℤ) ∣ -x + y := by
    change ((x • a : A) : A ⧸ B) = ((y • a : A) : A ⧸ B) ↔ _
    rw [QuotientAddGroup.eq, ← neg_zsmul, ← add_zsmul, period]
  refine Equiv.ofBijective rep ⟨?_, ?_⟩
  · intro i j eq
    have d := (same i.val j.val).mp eq
    apply Fin.ext
    have il := i.isLt
    have jl := j.isLt
    omega
  · intro q
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective B q
    obtain ⟨k, rfl⟩ := gen x
    let j := (k % 3).toNat
    have jEq : (j : ℤ) = k % 3 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
    have less : j < 3 := by
      have := Int.emod_lt_of_pos k (by decide : (0 : ℤ) < 3)
      omega
    refine ⟨⟨j, less⟩, (same j k).mpr ?_⟩
    rw [jEq]
    omega

private def secondIsoEx01HOf (k : ℤ) : secondIsoEx01H :=
  ⟨k * 10, mem_zmultiples_iff.mpr ⟨k, Int.zsmul_eq_mul _ _⟩⟩

private def secondIsoEx01POf (k : ℤ) : secondIsoEx01P :=
  ⟨k * 5, secondIsoEx01SumAndIntersection.1.symm ▸
    (mem_zmultiples_iff.mpr ⟨k, Int.zsmul_eq_mul _ _⟩ : k * 5 ∈ zmultiples (5 : ℤ))⟩

private noncomputable def secondIsoEx01SourceCosets : Fin 3 ≃ SecondIsoEx01QH := by
  refine secondIsoEx01ThreeCosets _ (secondIsoEx01HOf 1) ?_ ?_
  · intro x
    obtain ⟨k, h⟩ := mem_zmultiples_iff.mp x.property
    exact ⟨k, Subtype.ext h⟩
  · intro k
    change k * 10 ∈ secondIsoEx01N ↔ _
    rw [secondIsoEx01MemMultiples]
    omega

private noncomputable def secondIsoEx01TargetCosets : Fin 3 ≃ SecondIsoEx01QP := by
  refine secondIsoEx01ThreeCosets _ (secondIsoEx01POf 1) ?_ ?_
  · intro x
    let y : ℤ := x.val
    have mem : y ∈ secondIsoEx01P := x.property
    have small : y ∈ zmultiples (5 : ℤ) := secondIsoEx01SumAndIntersection.1 ▸ mem
    obtain ⟨k, h⟩ := mem_zmultiples_iff.mp small
    exact ⟨k, Subtype.ext h⟩
  · intro k
    change k * 5 ∈ secondIsoEx01N ↔ _
    rw [secondIsoEx01MemMultiples]
    omega

theorem secondIsoEx01BothHaveThreeCosets :
    Nat.card SecondIsoEx01QH = 3 ∧ Nat.card SecondIsoEx01QP = 3 :=
  ⟨(Nat.card_congr secondIsoEx01SourceCosets.symm).trans (Nat.card_fin 3),
    (Nat.card_congr secondIsoEx01TargetCosets.symm).trans (Nat.card_fin 3)⟩

theorem secondIsoEx01ReadOffThreeImages :
    secondIsoEx01ByRepresentatives (0 : SecondIsoEx01QH) = 0 ∧
    secondIsoEx01ByRepresentatives (secondIsoEx01HOf 1 : SecondIsoEx01QH) =
      (secondIsoEx01POf 2 : SecondIsoEx01QP) ∧
    secondIsoEx01ByRepresentatives (secondIsoEx01HOf 2 : SecondIsoEx01QH) =
      (secondIsoEx01POf 1 : SecondIsoEx01QP) := by
  refine ⟨map_zero _, rfl, ?_⟩
  rw [secondIsoEx01ByRepresentatives_apply, QuotientAddGroup.eq]
  change (-20 : ℤ) + 5 ∈ secondIsoEx01N
  exact (secondIsoEx01MemMultiples _ _).mpr (by decide)

theorem secondIsoEx01DisplayedAddition :
    (secondIsoEx01HOf 1 : SecondIsoEx01QH) + (secondIsoEx01HOf 2 : SecondIsoEx01QH) = 0 ∧
    (secondIsoEx01POf 2 : SecondIsoEx01QP) + (secondIsoEx01POf 1 : SecondIsoEx01QP) = 0 := by
  constructor
  · rw [← QuotientAddGroup.mk_add, QuotientAddGroup.eq_zero_iff]
    change (30 : ℤ) ∈ secondIsoEx01N
    exact (secondIsoEx01MemMultiples _ _).mpr (by decide)
  · rw [← QuotientAddGroup.mk_add, QuotientAddGroup.eq_zero_iff]
    change (15 : ℤ) ∈ secondIsoEx01N
    exact (secondIsoEx01MemMultiples _ _).mpr (by decide)

end SecondIsoExercise01
section SecondIsoExercise02

open Subgroup
open scoped Pointwise

private theorem secondIsoExFiniteProductCard {G : Type*} [Group G] [Finite G]
    (H N : Subgroup G) [N.Normal] :
    Nat.card (H ⊔ N : Subgroup G) = Nat.card H * Nat.card N / Nat.card (H ⊓ N : Subgroup G) := by
  have formula := diamondSizeByCosetCount H N
  rw [← normalProductByProjectionIsJoin H N] at formula
  exact formula

private theorem secondIsoExFiniteQuotientCard {G : Type*} [Group G] [Finite G]
    (H N : Subgroup G) :
    Nat.card ((H ⊔ N : Subgroup G) ⧸ N.subgroupOf (H ⊔ N)) =
      Nat.card (H ⊔ N : Subgroup G) / Nat.card N := by
  have eq : Nat.card (N.subgroupOf (H ⊔ N)) = Nat.card N :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe (show N ≤ H ⊔ N from le_sup_right)).toEquiv
  rw [← Subgroup.index_eq_card, Subgroup.index_eq_card_div, eq]

private theorem secondIsoExCardOfSet {G : Type*} [Group G] (H : Subgroup G)
    (S : Finset G) (eq : (H : Set G) = S) : Nat.card H = S.card := by
  change Nat.card (↑(H : Set G)) = _
  rw [eq]
  exact Nat.card_eq_finsetCard S

private theorem secondIsoExZpowersByOrder {G : Type*} [Group G] [Finite G] [DecidableEq G]
    (a : G) {n : ℕ} (size : orderOf a = n) :
    (zpowers a : Set G) = (Finset.range n).image (a ^ ·) := by
  ext x
  change x ∈ zpowers a ↔ x ∈ (Finset.range n).image (a ^ ·)
  rw [mem_zpowers_iff_mem_range_orderOf, size]

private def secondIsoExD4R : DihedralGroup 4 := DihedralGroup.r 1
private def secondIsoExD4S : DihedralGroup 4 := DihedralGroup.sr 0
private abbrev secondIsoExD4N := center (DihedralGroup 4)
private abbrev secondIsoExD4Rotation := zpowers secondIsoExD4R
private abbrev secondIsoExD4Reflection := zpowers secondIsoExD4S
private def secondIsoExD4NSet : Finset (DihedralGroup 4) := {1, secondIsoExD4R ^ 2}
private def secondIsoExD4SSet : Finset (DihedralGroup 4) := {1, secondIsoExD4S}
private def secondIsoExD4RSet : Finset (DihedralGroup 4) :=
  {1, secondIsoExD4R, secondIsoExD4R ^ 2, secondIsoExD4R ^ 3}
private def secondIsoExD4ProductSet : Finset (DihedralGroup 4) :=
  {1, secondIsoExD4S, secondIsoExD4R ^ 2, secondIsoExD4R ^ 2 * secondIsoExD4S}

theorem secondIsoEx02HalfTurnCentral :
    secondIsoExD4S * secondIsoExD4R ^ 2 * secondIsoExD4S⁻¹ = secondIsoExD4R ^ 2 ∧
      secondIsoExD4R ^ 2 ∈ secondIsoExD4N := by
  have conjugates : secondIsoExD4S * secondIsoExD4R ^ 2 * secondIsoExD4S⁻¹ = secondIsoExD4R ^ 2 := by decide
  refine ⟨conjugates, mem_center_iff.mpr (fun x => ?_)⟩
  have rotation : Commute secondIsoExD4R (secondIsoExD4R ^ 2) := (Commute.refl _).pow_right _
  have reflect : Commute secondIsoExD4S (secondIsoExD4R ^ 2) := by
    change secondIsoExD4S * secondIsoExD4R ^ 2 = secondIsoExD4R ^ 2 * secondIsoExD4S
    have := congrArg (· * secondIsoExD4S) conjugates
    simpa only [mul_assoc, inv_mul_cancel, mul_one] using this
  have normalForm : ∀ x : DihedralGroup 4, ∃ i : Fin 4,
      x = secondIsoExD4R ^ i.val ∨ x = secondIsoExD4R ^ i.val * secondIsoExD4S := by decide
  obtain ⟨i, rfl | rfl⟩ := normalForm x
  · exact (rotation.pow_left _).eq
  · exact ((rotation.pow_left _).mul_left reflect).eq

private theorem secondIsoExD4NCarrier :
    (secondIsoExD4N : Set (DihedralGroup 4)) = secondIsoExD4NSet := by
  have central : ∀ x : DihedralGroup 4, (∀ y : DihedralGroup 4, y * x = x * y) ↔ x ∈ secondIsoExD4NSet := by decide
  exact Set.ext fun x => mem_center_iff.trans (central x)

private theorem secondIsoExD4SCarrier :
    (secondIsoExD4Reflection : Set (DihedralGroup 4)) = secondIsoExD4SSet :=
  (secondIsoExZpowersByOrder secondIsoExD4S (DihedralGroup.orderOf_sr 0)).trans
    (congrArg (fun S : Finset (DihedralGroup 4) => (S : Set (DihedralGroup 4))) (by decide))

private theorem secondIsoExD4RCarrier :
    (secondIsoExD4Rotation : Set (DihedralGroup 4)) = secondIsoExD4RSet :=
  (secondIsoExZpowersByOrder secondIsoExD4R DihedralGroup.orderOf_r_one).trans
    (congrArg (fun S : Finset (DihedralGroup 4) => (S : Set (DihedralGroup 4))) (by decide))

private def secondIsoExD4CornerAction : DihedralGroup 4 → ZMod 4 → ZMod 4
  | .r i => fun x => i + x
  | .sr i => fun x => -(i + x)

theorem secondIsoEx02NamedPermutations :
    (∀ x : ZMod 4, secondIsoExD4CornerAction (secondIsoExD4R ^ 2) x =
      (Equiv.swap (0 : ZMod 4) 2 * Equiv.swap 1 3 : Equiv.Perm (ZMod 4)) x) ∧
    (∀ x : ZMod 4, secondIsoExD4CornerAction (secondIsoExD4R ^ 2 * secondIsoExD4S) x =
      Equiv.swap (0 : ZMod 4) 2 x) := by
  exact ⟨by decide, by decide⟩

private theorem secondIsoEx02ReflectionMeet : secondIsoExD4Reflection ⊓ secondIsoExD4N = ⊥ := by
  apply SetLike.coe_injective
  change (secondIsoExD4Reflection : Set (DihedralGroup 4)) ∩ (secondIsoExD4N : Set (DihedralGroup 4)) =
    ((⊥ : Subgroup (DihedralGroup 4)) : Set (DihedralGroup 4))
  rw [secondIsoExD4SCarrier, secondIsoExD4NCarrier, ← Finset.coe_inter, coe_bot]
  exact (congrArg (fun S : Finset (DihedralGroup 4) => (S : Set (DihedralGroup 4)))
    (by decide : secondIsoExD4SSet ∩ secondIsoExD4NSet = {1})).trans (by simp)

theorem secondIsoEx02ReflectionCase :
    secondIsoExD4Reflection ⊓ secondIsoExD4N = ⊥ ∧
    ((secondIsoExD4Reflection ⊔ secondIsoExD4N : Subgroup (DihedralGroup 4)) : Set (DihedralGroup 4)) =
      secondIsoExD4ProductSet ∧
    Nat.card ((secondIsoExD4Reflection ⊔ secondIsoExD4N : Subgroup (DihedralGroup 4)) ⧸
      secondIsoExD4N.subgroupOf (secondIsoExD4Reflection ⊔ secondIsoExD4N)) = 2 ∧
    Nonempty (((secondIsoExD4Reflection ⊔ secondIsoExD4N : Subgroup (DihedralGroup 4)) ⧸
      secondIsoExD4N.subgroupOf (secondIsoExD4Reflection ⊔ secondIsoExD4N)) ≃* secondIsoExD4Reflection) := by
  have product : ((secondIsoExD4Reflection ⊔ secondIsoExD4N : Subgroup (DihedralGroup 4)) :
      Set (DihedralGroup 4)) = (secondIsoExD4ProductSet : Set (DihedralGroup 4)) := by
    rw [normalProductByProjectionIsJoin, secondIsoExD4SCarrier, secondIsoExD4NCarrier, ← Finset.coe_mul]
    exact congrArg (fun S : Finset (DihedralGroup 4) => (S : Set (DihedralGroup 4)))
      (by decide : secondIsoExD4SSet * secondIsoExD4NSet = secondIsoExD4ProductSet)
  have size := (secondIsoExCardOfSet _ _ product).trans (by decide : secondIsoExD4ProductSet.card = 4)
  have nSize : Nat.card secondIsoExD4N = 2 := (secondIsoExCardOfSet _ _ secondIsoExD4NCarrier).trans (by decide)
  refine ⟨secondIsoEx02ReflectionMeet, product, ?_, ?_⟩
  · rw [secondIsoExFiniteQuotientCard, size, nSize]
  · exact ⟨complementIsoByChoosingRepresentative _ _ secondIsoEx02ReflectionMeet⟩

theorem secondIsoEx02RotationCase :
    secondIsoExD4Rotation ⊓ secondIsoExD4N = secondIsoExD4N ∧
    secondIsoExD4Rotation ⊔ secondIsoExD4N = secondIsoExD4Rotation ∧
    Nat.card ((secondIsoExD4Rotation ⊔ secondIsoExD4N : Subgroup (DihedralGroup 4)) ⧸
      secondIsoExD4N.subgroupOf (secondIsoExD4Rotation ⊔ secondIsoExD4N)) = 2 ∧
    ¬ Nonempty (((secondIsoExD4Rotation ⊔ secondIsoExD4N : Subgroup (DihedralGroup 4)) ⧸
      secondIsoExD4N.subgroupOf (secondIsoExD4Rotation ⊔ secondIsoExD4N)) ≃* secondIsoExD4Rotation) := by
  have inc : secondIsoExD4N ≤ secondIsoExD4Rotation := by
    intro x hx
    change x ∈ (secondIsoExD4N : Set (DihedralGroup 4)) at hx
    change x ∈ (secondIsoExD4Rotation : Set (DihedralGroup 4))
    rw [secondIsoExD4NCarrier] at hx
    rw [secondIsoExD4RCarrier]
    exact (by decide : secondIsoExD4NSet ⊆ secondIsoExD4RSet) hx
  have meet := inf_eq_right.mpr inc
  have join := sup_eq_left.mpr inc
  have hSize : Nat.card secondIsoExD4Rotation = 4 :=
    (secondIsoExCardOfSet _ _ secondIsoExD4RCarrier).trans (by decide)
  have nSize : Nat.card secondIsoExD4N = 2 := (secondIsoExCardOfSet _ _ secondIsoExD4NCarrier).trans (by decide)
  have qSize : Nat.card ((secondIsoExD4Rotation ⊔ secondIsoExD4N : Subgroup (DihedralGroup 4)) ⧸
      secondIsoExD4N.subgroupOf (secondIsoExD4Rotation ⊔ secondIsoExD4N)) = 2 := by
    rw [secondIsoExFiniteQuotientCard, join, hSize, nSize]
  refine ⟨meet, join, qSize, ?_⟩
  rintro ⟨iso⟩
  have same := Nat.card_congr iso.toEquiv
  rw [qSize, hSize] at same
  contradiction

end SecondIsoExercise02
section SecondIsoExercises03And06

open Subgroup
open scoped Pointwise

variable {G : Type*} [Group G]

/-- Exercise 3 obtains the kernel by rewriting hN = N as h ∈ N. -/
theorem secondIsoEx03KernelStep (H N : Subgroup G) [N.Normal] :
    (restrictedProjection H N).ker = N.subgroupOf H := by
  ext h
  change ((h : G) : G ⧸ N) = 1 ↔ (h : G) ∈ N
  exact QuotientGroup.eq_one_iff _

theorem secondIsoEx03KernelNormal (H N : Subgroup G) [N.Normal] : (N.subgroupOf H).Normal :=
  secondIsoEx03KernelStep H N ▸ inferInstanceAs ((restrictedProjection H N).ker.Normal)

theorem secondIsoEx03ImageStep (H N : Subgroup G) [N.Normal] :
    (restrictedProjection (H ⊔ N) N).range = (restrictedProjection H N).range := by
  ext q
  constructor
  · rintro ⟨⟨x, hx⟩, eq⟩
    change x ∈ ((H ⊔ N : Subgroup G) : Set G) at hx
    rw [normalProductByProjectionIsJoin H N] at hx
    obtain ⟨h, hh, n, hn, rfl⟩ := hx
    refine ⟨⟨h, hh⟩, ?_⟩
    change (h : G ⧸ N) = q
    change ((h * n : G) : G ⧸ N) = q at eq
    rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff n).mpr hn, mul_one] at eq
    exact eq
  · rintro ⟨⟨h, hh⟩, eq⟩
    exact ⟨⟨h, Subgroup.mem_sup_left hh⟩, eq⟩

theorem secondIsoEx03Conclusion (H N : Subgroup G) [N.Normal] :
    ∃ e : (H ⧸ N.subgroupOf H) ≃* (H ⊔ N : Subgroup G) ⧸ N.subgroupOf (H ⊔ N),
      ∀ h : H, e h = (⟨(h : G), Subgroup.mem_sup_left h.property⟩ : ↥(H ⊔ N : Subgroup G)) :=
  ⟨secondIsoByRestriction H N, secondIsoByRestriction_apply H N⟩

/-- Exercise 6 proves closure in the given order, retaining the middle conjugate. -/
def secondIsoEx06ByOrderedLines (H N : Subgroup G)
    (norm : ∀ h ∈ H, ∀ n ∈ N, h * n * h⁻¹ ∈ N) : Subgroup G where
  carrier := (H : Set G) * (N : Set G)
  one_mem' := ⟨1, H.one_mem, 1, N.one_mem, one_mul _⟩
  mul_mem' := by
    rintro _ _ ⟨h, hh, n, hn, rfl⟩ ⟨h', hh', n', hn', rfl⟩
    have B : (h * n) * (h' * n') = (h * h') * ((h'⁻¹ * n * h') * n') := by group
    have moved : h'⁻¹ * n * h' ∈ N := by
      simpa only [inv_inv] using norm h'⁻¹ (H.inv_mem hh') n hn
    exact ⟨h * h', H.mul_mem hh hh', (h'⁻¹ * n * h') * n', N.mul_mem moved hn', B.symm⟩
  inv_mem' := by
    rintro _ ⟨h, hh, n, hn, rfl⟩
    have D : (h * n)⁻¹ = h⁻¹ * (h * n⁻¹ * h⁻¹) := by group
    exact ⟨h⁻¹, H.inv_mem hh, h * n⁻¹ * h⁻¹, norm h hh n⁻¹ (N.inv_mem hn), D.symm⟩

private def secondIsoEx06Permitted (p : Equiv.Perm (Fin 4)) : Prop :=
  p.symm 0 < p.symm 1 ∧ p.symm 2 < p.symm 3

private instance (p : Equiv.Perm (Fin 4)) : Decidable (secondIsoEx06Permitted p) := by
  unfold secondIsoEx06Permitted
  infer_instance

/-- B,C,D,E are labelled 0,1,2,3. A and F stay at the two ends. -/
theorem secondIsoEx06SixInterleavings :
    ((Finset.univ.filter secondIsoEx06Permitted).image
      (fun p : Equiv.Perm (Fin 4) => List.ofFn p)) =
      ({[0, 1, 2, 3], [0, 2, 1, 3], [0, 2, 3, 1], [2, 0, 1, 3], [2, 0, 3, 1], [2, 3, 0, 1]} :
        Finset (List (Fin 4))) := by decide

private abbrev SecondIsoEx06S3 := Equiv.Perm (Fin 3)
private def secondIsoEx06t : SecondIsoEx06S3 := Equiv.swap 0 1
private def secondIsoEx06c : SecondIsoEx06S3 := Equiv.swap 0 1 * Equiv.swap 1 2
private abbrev secondIsoEx06A3 := alternatingGroup (Fin 3)

theorem secondIsoEx06AsymmetryAndNoncommutation :
    zpowers secondIsoEx06t ≤ normalizer secondIsoEx06A3 ∧
    ¬ secondIsoEx06A3 ≤ normalizer (zpowers secondIsoEx06t) ∧
    secondIsoEx06t * secondIsoEx06c ≠ secondIsoEx06c * secondIsoEx06t := by
  have normal : secondIsoEx06A3.Normal := inferInstance
  have cA : secondIsoEx06c ∈ secondIsoEx06A3 := Equiv.Perm.mem_alternatingGroup.mpr (by decide)
  refine ⟨?_, ?_, by decide⟩
  · rw [normalizer_eq_top]
    exact le_top
  · intro reverse
    have test := (mem_set_normalizer_iff.mp (reverse cA) secondIsoEx06t).mp (mem_zpowers _)
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have tOrder : orderOf secondIsoEx06t = 2 := orderOf_eq_prime (by decide) (by decide)
    change secondIsoEx06c * secondIsoEx06t * secondIsoEx06c⁻¹ ∈ zpowers secondIsoEx06t at test
    rw [mem_zpowers_iff_mem_range_orderOf, tOrder] at test
    exact (by decide : secondIsoEx06c * secondIsoEx06t * secondIsoEx06c⁻¹ ∉
      (Finset.range 2).image (secondIsoEx06t ^ ·)) test

end SecondIsoExercises03And06
section SecondIsoExercises04And05And07

open Subgroup
open scoped Pointwise

private abbrev SecondIsoExS4 := Equiv.Perm (Fin 4)
private def secondIsoExS4t : SecondIsoExS4 := Equiv.swap 0 1
private def secondIsoExS4u : SecondIsoExS4 := Equiv.swap 2 3
private def secondIsoExS4c : SecondIsoExS4 := Equiv.swap 0 1 * Equiv.swap 1 2
private def secondIsoExS4r : SecondIsoExS4 := Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3
private def secondIsoExS4d : SecondIsoExS4 := Equiv.swap 0 2 * Equiv.swap 2 1 * Equiv.swap 1 3
private def secondIsoExS4doubleA : SecondIsoExS4 := secondIsoExS4t * secondIsoExS4u
private def secondIsoExS4doubleB : SecondIsoExS4 := Equiv.swap 0 2 * Equiv.swap 1 3
private def secondIsoExS4doubleC : SecondIsoExS4 := Equiv.swap 0 3 * Equiv.swap 1 2
private def secondIsoExS4VSet : Finset SecondIsoExS4 :=
  {1, secondIsoExS4doubleA, secondIsoExS4doubleB, secondIsoExS4doubleC}

private def secondIsoExS4V : Subgroup SecondIsoExS4 :=
  Subgroup.ofDiv secondIsoExS4VSet ⟨1, by decide⟩
    (by decide : ∀ a ∈ secondIsoExS4VSet, ∀ b ∈ secondIsoExS4VSet, a / b ∈ secondIsoExS4VSet)

private instance : secondIsoExS4V.Normal :=
  ⟨(by decide : ∀ a ∈ secondIsoExS4VSet, ∀ b : SecondIsoExS4, b * a * b⁻¹ ∈ secondIsoExS4VSet)⟩

private theorem secondIsoExS4VCard : Nat.card secondIsoExS4V = 4 :=
  (secondIsoExCardOfSet _ secondIsoExS4VSet rfl).trans (by decide)

private theorem secondIsoExS4Card : Nat.card SecondIsoExS4 = 24 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  decide

private def secondIsoExS4Fix : Subgroup SecondIsoExS4 where
  carrier := {g | g 3 = 3}
  one_mem' := rfl
  mul_mem' {a b} ha hb := by change a (b 3) = 3; rw [show b 3 = 3 from hb]; exact ha
  inv_mem' {a} ha := a.symm_apply_eq.mpr ha.symm

private def secondIsoExS4FixSet : Finset SecondIsoExS4 := Finset.univ.filter fun p => p 3 = 3

private theorem secondIsoExS4FixCarrier : (secondIsoExS4Fix : Set SecondIsoExS4) = secondIsoExS4FixSet := by
  ext x
  change x 3 = 3 ↔ x ∈ secondIsoExS4FixSet
  simp [secondIsoExS4FixSet]

private theorem secondIsoExS4FixMeet : secondIsoExS4Fix ⊓ secondIsoExS4V = ⊥ := by
  ext g
  change (g 3 = 3 ∧ g ∈ secondIsoExS4VSet) ↔ _
  rw [Subgroup.mem_bot]
  exact (by decide : ∀ g : SecondIsoExS4, (g 3 = 3 ∧ g ∈ secondIsoExS4VSet) ↔ g = 1) g

private theorem secondIsoExS4FixCard : Nat.card secondIsoExS4Fix = 6 :=
  (secondIsoExCardOfSet _ _ secondIsoExS4FixCarrier).trans (by decide)

private theorem secondIsoExS4FixJoin : secondIsoExS4Fix ⊔ secondIsoExS4V = ⊤ := by
  apply (Subgroup.card_eq_iff_eq_top _).mp
  rw [secondIsoExFiniteProductCard, secondIsoExS4FixCard, secondIsoExS4VCard, secondIsoExS4FixMeet,
    Subgroup.card_bot, secondIsoExS4Card]

theorem secondIsoEx04FullProductButNonNormal :
    secondIsoExS4Fix ⊔ secondIsoExS4V = ⊤ ∧ ¬ secondIsoExS4Fix.Normal ∧
    Nonempty ((SecondIsoExS4 ⧸ secondIsoExS4V) ≃* secondIsoExS4Fix) := by
  refine ⟨secondIsoExS4FixJoin, ?_,
    ⟨complementIsoOfWholeProduct _ _ secondIsoExS4FixMeet secondIsoExS4FixJoin⟩⟩
  intro normal
  let g : SecondIsoExS4 := Equiv.swap 0 3
  have tFix : secondIsoExS4t ∈ secondIsoExS4Fix := by
    change secondIsoExS4t 3 = 3
    decide
  have conjugated := normal.conj_mem secondIsoExS4t tFix g
  change (g * secondIsoExS4t * g⁻¹) 3 = 3 at conjugated
  have conjugate : g * secondIsoExS4t * g⁻¹ = Equiv.swap 1 3 := by decide
  rw [conjugate] at conjugated
  exact (by decide : Equiv.swap (1 : Fin 4) 3 (3 : Fin 4) ≠ 3) conjugated

variable {G : Type*} [Group G]

private abbrev SecondIsoEx05Q (H N : Subgroup G) :=
  (H ⊔ N : Subgroup G) ⧸ N.subgroupOf (H ⊔ N)

private def secondIsoEx05HCoset (H N : Subgroup G) (h : H) : SecondIsoEx05Q H N :=
  (⟨(h : G), Subgroup.mem_sup_left h.property⟩ : ↥(H ⊔ N : Subgroup G))

theorem secondIsoEx05CosetEquality (H N : Subgroup G) (h h' : H) :
    secondIsoEx05HCoset H N h = secondIsoEx05HCoset H N h' ↔
      (h : G)⁻¹ * (h' : G) ∈ (H ⊓ N : Subgroup G) := by
  rw [secondIsoEx05HCoset, secondIsoEx05HCoset, QuotientGroup.eq]
  exact ⟨fun hn => ⟨H.mul_mem (H.inv_mem h.property) h'.property, hn⟩, fun hhn => hhn.2⟩

theorem secondIsoEx05WellDefinedIffTrivialMeet (H N : Subgroup G) [N.Normal] :
    (∃ ψ : SecondIsoEx05Q H N → H, ∀ h : H, ψ (secondIsoEx05HCoset H N h) = h) ↔
      H ⊓ N = ⊥ := by
  constructor
  · rintro ⟨ψ, hψ⟩
    apply le_antisymm ?_ bot_le
    intro x hx
    let h : H := ⟨x, hx.1⟩
    have eq : secondIsoEx05HCoset H N 1 = secondIsoEx05HCoset H N h :=
      (secondIsoEx05CosetEquality H N 1 h).mpr (by simpa only [Subgroup.coe_one, inv_one, one_mul] using hx)
    have one := congrArg ψ eq
    rw [hψ, hψ] at one
    exact Subgroup.mem_bot.mpr (congrArg Subtype.val one).symm
  · intro meet
    let e := complementIsoByRestriction H N meet
    refine ⟨e, fun h => ?_⟩
    exact complementIsoByRestriction_selects H N meet h

theorem secondIsoEx05RepairedTarget (H N : Subgroup G) [N.Normal] :
    ∃ e : SecondIsoEx05Q H N ≃* H ⧸ N.subgroupOf H,
      ∀ h : H, e (secondIsoEx05HCoset H N h) = (h : H ⧸ N.subgroupOf H) := by
  refine ⟨(secondIsoByRestriction H N).symm, fun h => ?_⟩
  apply (secondIsoByRestriction H N).injective
  rw [MulEquiv.apply_symm_apply, secondIsoByRestriction_apply]
  rfl

private theorem secondIsoExOrderFour {G : Type*} [Group G] {a : G} (four : a ^ 4 = 1)
    (two : a ^ 2 ≠ 1) : orderOf a = 4 := by
  have dvd := orderOf_dvd_of_pow_eq_one four
  have not2 : ¬ orderOf a ∣ 2 := fun hd => two (orderOf_dvd_iff_pow_eq_one.mp hd)
  have opts : ∀ i : Fin 5, i.val ∣ 4 → ¬ i.val ∣ 2 → i.val = 4 := by decide
  exact opts ⟨orderOf a, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) dvd)⟩ dvd not2

private abbrev secondIsoExS4H4 := zpowers secondIsoExS4r

theorem secondIsoEx05S4ConflictAndOrders :
    secondIsoExS4r ^ 2 = secondIsoExS4doubleB ∧ secondIsoExS4r ^ 2 ≠ 1 ∧
    (((⟨secondIsoExS4r ^ 2, npow_mem_zpowers _ 2⟩ : secondIsoExS4H4) : SecondIsoExS4) :
      SecondIsoExS4 ⧸ secondIsoExS4V) = 1 ∧
    ¬ (∃ ψ : SecondIsoEx05Q secondIsoExS4H4 secondIsoExS4V → secondIsoExS4H4,
      ∀ h, ψ (secondIsoEx05HCoset secondIsoExS4H4 secondIsoExS4V h) = h) ∧
    Nat.card secondIsoExS4H4 = 4 ∧ Nat.card (SecondIsoEx05Q secondIsoExS4H4 secondIsoExS4V) = 2 := by
  have square : secondIsoExS4r ^ 2 = secondIsoExS4doubleB := by decide
  have nonid : secondIsoExS4r ^ 2 ≠ 1 := by decide
  have inV : secondIsoExS4r ^ 2 ∈ secondIsoExS4V := by change secondIsoExS4r ^ 2 ∈ secondIsoExS4VSet; decide
  have ord : orderOf secondIsoExS4r = 4 := secondIsoExOrderFour (by decide) nonid
  have size : Nat.card secondIsoExS4H4 = 4 := (Nat.card_zpowers _).trans ord
  have meetSize : Nat.card (secondIsoExS4H4 ⊓ secondIsoExS4V : Subgroup SecondIsoExS4) = 2 := by
    apply (secondIsoExCardOfSet _ ({1, secondIsoExS4r ^ 2} : Finset SecondIsoExS4) ?_).trans (by decide)
    ext x
    change (x ∈ secondIsoExS4H4 ∧ x ∈ secondIsoExS4VSet) ↔ _
    rw [mem_zpowers_iff_mem_range_orderOf, ord]
    exact (by decide : ∀ x : SecondIsoExS4, (x ∈ (Finset.range 4).image (secondIsoExS4r ^ ·) ∧
      x ∈ secondIsoExS4VSet) ↔ x ∈ ({1, secondIsoExS4r ^ 2} : Finset SecondIsoExS4)) x
  refine ⟨square, nonid, (QuotientGroup.eq_one_iff _).mpr inV, ?_, size, ?_⟩
  · intro existsMap
    have eq := (secondIsoEx05WellDefinedIffTrivialMeet _ _).mp existsMap
    rw [eq, Subgroup.card_bot] at meetSize
    contradiction
  · rw [secondIsoExFiniteQuotientCard, secondIsoExFiniteProductCard, size, secondIsoExS4VCard, meetSize]

theorem secondIsoEx05S4OrdersRuleOutIsomorphism :
    ¬ Nonempty ((SecondIsoEx05Q secondIsoExS4H4 secondIsoExS4V) ≃* secondIsoExS4H4) := by
  rintro ⟨e⟩
  have eq := Nat.card_congr e.toEquiv
  obtain ⟨_, _, _, _, hSize, qSize⟩ := secondIsoEx05S4ConflictAndOrders
  rw [hSize, qSize] at eq
  contradiction

private def secondIsoExS4H (i : Fin 4) : Subgroup SecondIsoExS4 :=
  ![zpowers secondIsoExS4t, zpowers secondIsoExS4c,
    closure ({secondIsoExS4t, secondIsoExS4u} : Set SecondIsoExS4),
    closure ({secondIsoExS4c, secondIsoExS4t} : Set SecondIsoExS4)] i

private def secondIsoExS4HSet (i : Fin 4) : Finset SecondIsoExS4 :=
  ![{1, secondIsoExS4t}, {1, secondIsoExS4c, secondIsoExS4c ^ 2},
    {1, secondIsoExS4t, secondIsoExS4u, secondIsoExS4doubleA}, secondIsoExS4FixSet] i

private theorem secondIsoExTwoGeneratorCarrier (a b : SecondIsoExS4) (m n : ℕ) (S : Finset SecondIsoExS4)
    (ha : a ∈ S) (hb : b ∈ S)
    (closed : ∀ x ∈ S, ∀ y ∈ S, x / y ∈ S)
    (spans : ∀ x ∈ S, ∃ i : Fin m, ∃ j : Fin n, x = a ^ i.val * b ^ j.val) :
    (closure ({a, b} : Set SecondIsoExS4) : Set SecondIsoExS4) = S := by
  let K := Subgroup.ofDiv S ⟨a, ha⟩ closed
  have le : closure ({a, b} : Set SecondIsoExS4) ≤ K := by
    apply (Subgroup.closure_le _).mpr
    rintro x (rfl | rfl)
    · exact ha
    · exact hb
  have ac : a ∈ closure ({a, b} : Set SecondIsoExS4) := subset_closure (Or.inl rfl)
  have bc : b ∈ closure ({a, b} : Set SecondIsoExS4) := subset_closure (Or.inr rfl)
  ext x
  constructor
  · intro hx
    exact le hx
  · intro hx
    obtain ⟨i, j, rfl⟩ := spans x hx
    exact mul_mem (pow_mem ac _) (pow_mem bc _)

private theorem secondIsoExS4HCarriers (i : Fin 4) :
    (secondIsoExS4H i : Set SecondIsoExS4) = secondIsoExS4HSet i := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have tOrd : orderOf secondIsoExS4t = 2 := orderOf_eq_prime (by decide) (by decide)
  have cOrd : orderOf secondIsoExS4c = 3 := orderOf_eq_prime (by decide) (by decide)
  fin_cases i
  · exact (secondIsoExZpowersByOrder _ tOrd).trans
      (congrArg (fun S : Finset SecondIsoExS4 => (S : Set SecondIsoExS4))
        (by decide : (Finset.range 2).image (secondIsoExS4t ^ ·) = secondIsoExS4HSet 0))
  · exact (secondIsoExZpowersByOrder _ cOrd).trans
      (congrArg (fun S : Finset SecondIsoExS4 => (S : Set SecondIsoExS4))
        (by decide : (Finset.range 3).image (secondIsoExS4c ^ ·) = secondIsoExS4HSet 1))
  · exact secondIsoExTwoGeneratorCarrier _ _ 2 2 (secondIsoExS4HSet 2)
      (by decide) (by decide) (by decide) (by decide)
  · exact secondIsoExTwoGeneratorCarrier _ _ 3 2 (secondIsoExS4HSet 3)
      (by decide) (by decide) (by decide) (by decide)

private theorem secondIsoExS4HCSize (i : Fin 4) : Nat.card (secondIsoExS4H i) = (![2, 3, 4, 6] : Fin 4 → ℕ) i :=
  (secondIsoExCardOfSet _ _ (secondIsoExS4HCarriers i)).trans
    ((by decide : ∀ i : Fin 4, (secondIsoExS4HSet i).card = (![2, 3, 4, 6] : Fin 4 → ℕ) i) i)

private def secondIsoExS4IntersectionSet (i : Fin 4) : Finset SecondIsoExS4 :=
  ![{1}, {1}, {1, secondIsoExS4doubleA}, {1}] i

theorem secondIsoEx07Intersections (i : Fin 4) :
    ((secondIsoExS4H i ⊓ secondIsoExS4V : Subgroup SecondIsoExS4) : Set SecondIsoExS4) =
      (secondIsoExS4IntersectionSet i : Set SecondIsoExS4) := by
  change (secondIsoExS4H i : Set SecondIsoExS4) ∩ ↑secondIsoExS4VSet = _
  rw [secondIsoExS4HCarriers, ← Finset.coe_inter]
  exact congrArg (fun S : Finset SecondIsoExS4 => (S : Set SecondIsoExS4))
    ((by decide : ∀ i : Fin 4, secondIsoExS4HSet i ∩ secondIsoExS4VSet = secondIsoExS4IntersectionSet i) i)

theorem secondIsoEx07NumericalTable (i : Fin 4) :
    Nat.card (secondIsoExS4H i ⊓ secondIsoExS4V : Subgroup SecondIsoExS4) = (![1, 1, 2, 1] : Fin 4 → ℕ) i ∧
    Nat.card (secondIsoExS4H i ⊔ secondIsoExS4V : Subgroup SecondIsoExS4) = (![8, 12, 8, 24] : Fin 4 → ℕ) i ∧
    Nat.card (SecondIsoEx05Q (secondIsoExS4H i) secondIsoExS4V) = (![2, 3, 2, 6] : Fin 4 → ℕ) i := by
  have intersection : Nat.card (secondIsoExS4H i ⊓ secondIsoExS4V : Subgroup SecondIsoExS4) =
      (![1, 1, 2, 1] : Fin 4 → ℕ) i :=
    (secondIsoExCardOfSet _ _ (secondIsoEx07Intersections i)).trans
      ((by decide : ∀ i : Fin 4, (secondIsoExS4IntersectionSet i).card = (![1, 1, 2, 1] : Fin 4 → ℕ) i) i)
  have product : Nat.card (secondIsoExS4H i ⊔ secondIsoExS4V : Subgroup SecondIsoExS4) =
      (![8, 12, 8, 24] : Fin 4 → ℕ) i := by
    rw [secondIsoExFiniteProductCard, intersection, secondIsoExS4HCSize, secondIsoExS4VCard]
    exact (by decide : ∀ i : Fin 4, (![2, 3, 4, 6] : Fin 4 → ℕ) i * 4 /
      (![1, 1, 2, 1] : Fin 4 → ℕ) i = (![8, 12, 8, 24] : Fin 4 → ℕ) i) i
  refine ⟨intersection, product, ?_⟩
  rw [secondIsoExFiniteQuotientCard, product, secondIsoExS4VCard]
  exact (by decide : ∀ i : Fin 4, (![8, 12, 8, 24] : Fin 4 → ℕ) i / 4 = (![2, 3, 2, 6] : Fin 4 → ℕ) i) i

private def secondIsoExS4Block1 : Finset (Fin 4) := {0, 1}
private def secondIsoExS4Block2 : Finset (Fin 4) := {2, 3}
private def secondIsoExS4Partition : Finset (Finset (Fin 4)) := {secondIsoExS4Block1, secondIsoExS4Block2}

private def secondIsoExS4PartitionSet : Finset SecondIsoExS4 :=
  Finset.univ.filter fun p => secondIsoExS4Partition.image (Finset.image p) = secondIsoExS4Partition

private def secondIsoExS4PartitionStabilizer : Subgroup SecondIsoExS4 :=
  Subgroup.ofDiv secondIsoExS4PartitionSet ⟨1, by decide⟩
    (by decide : ∀ a ∈ secondIsoExS4PartitionSet, ∀ b ∈ secondIsoExS4PartitionSet,
      a / b ∈ secondIsoExS4PartitionSet)

private def secondIsoExS4FixBoth : Finset SecondIsoExS4 :=
  Finset.univ.filter fun x =>
    secondIsoExS4Block1.image x = secondIsoExS4Block1 ∧ secondIsoExS4Block2.image x = secondIsoExS4Block2

private def secondIsoExS4ExchangeBoth : Finset SecondIsoExS4 :=
  Finset.univ.filter fun x =>
    secondIsoExS4Block1.image x = secondIsoExS4Block2 ∧ secondIsoExS4Block2.image x = secondIsoExS4Block1

theorem secondIsoEx07PartitionFourAndFour :
    secondIsoExS4FixBoth = {1, secondIsoExS4t, secondIsoExS4u, secondIsoExS4doubleA} ∧
    secondIsoExS4FixBoth.card = 2 * 2 ∧
    secondIsoExS4ExchangeBoth.card = 2 * 2 ∧
    Disjoint secondIsoExS4FixBoth secondIsoExS4ExchangeBoth ∧
    secondIsoExS4PartitionSet = secondIsoExS4FixBoth ∪ secondIsoExS4ExchangeBoth := by
  exact ⟨by decide, by decide, by decide, by decide, by decide⟩

private theorem secondIsoExS4PartitionCard : Nat.card secondIsoExS4PartitionStabilizer = 8 := by
  obtain ⟨_, fix, exch, dis, join⟩ := secondIsoEx07PartitionFourAndFour
  rw [secondIsoExCardOfSet _ secondIsoExS4PartitionSet rfl, join, Finset.card_union_of_disjoint dis,
    fix, exch]

private abbrev secondIsoExS4FirstProduct := secondIsoExS4H 0 ⊔ secondIsoExS4V

private def secondIsoExS4OddCoset : Finset SecondIsoExS4 :=
  {secondIsoExS4t, secondIsoExS4u, secondIsoExS4d, secondIsoExS4d⁻¹}

theorem secondIsoEx07FirstProductCoset :
    secondIsoExS4t • (secondIsoExS4V : Set SecondIsoExS4) = (secondIsoExS4OddCoset : Set SecondIsoExS4) ∧
    (secondIsoExS4FirstProduct : Set SecondIsoExS4) =
      (secondIsoExS4VSet ∪ secondIsoExS4OddCoset : Finset SecondIsoExS4) := by
  constructor
  · ext x
    rw [mem_leftCoset_iff]
    change secondIsoExS4t⁻¹ * x ∈ secondIsoExS4VSet ↔ x ∈ secondIsoExS4OddCoset
    exact (by decide : ∀ x : SecondIsoExS4,
      secondIsoExS4t⁻¹ * x ∈ secondIsoExS4VSet ↔ x ∈ secondIsoExS4OddCoset) x
  · rw [normalProductByProjectionIsJoin, secondIsoExS4HCarriers]
    change (↑(secondIsoExS4HSet 0) : Set SecondIsoExS4) * ↑secondIsoExS4VSet = _
    rw [← Finset.coe_mul]
    exact congrArg (fun S : Finset SecondIsoExS4 => (S : Set SecondIsoExS4))
      (by decide : secondIsoExS4HSet 0 * secondIsoExS4VSet = secondIsoExS4VSet ∪ secondIsoExS4OddCoset)

theorem secondIsoEx07FirstProductStabilizes :
    secondIsoExS4FirstProduct = secondIsoExS4PartitionStabilizer := by
  apply Subgroup.eq_of_le_of_card_ge
  · intro x hx
    change x ∈ (secondIsoExS4FirstProduct : Set SecondIsoExS4) at hx
    rw [secondIsoEx07FirstProductCoset.2] at hx
    exact (by decide : secondIsoExS4VSet ∪ secondIsoExS4OddCoset ⊆ secondIsoExS4PartitionSet) hx
  · rw [secondIsoExS4PartitionCard, (secondIsoEx07NumericalTable 0).2.1]
    exact le_rfl

theorem secondIsoEx07DihedralGeneratorsAndRelations :
    secondIsoExS4d ^ 2 = secondIsoExS4doubleA ∧ orderOf secondIsoExS4d = 4 ∧
    secondIsoExS4t * secondIsoExS4d * secondIsoExS4t⁻¹ = secondIsoExS4d⁻¹ ∧
    closure ({secondIsoExS4d, secondIsoExS4t} : Set SecondIsoExS4) = secondIsoExS4FirstProduct := by
  have ord : orderOf secondIsoExS4d = 4 := secondIsoExOrderFour (by decide) (by decide)
  refine ⟨by decide, ord, by decide, ?_⟩
  let L := closure ({secondIsoExS4d, secondIsoExS4t} : Set SecondIsoExS4)
  have incl : L ≤ secondIsoExS4FirstProduct := by
    apply (Subgroup.closure_le _).mpr
    rintro x (rfl | rfl) <;>
      rw [secondIsoEx07FirstProductCoset.2] <;> decide
  have rot : zpowers secondIsoExS4d ≤ L := zpowers_le_of_mem (subset_closure (Or.inl rfl))
  have outside : secondIsoExS4t ∉ zpowers secondIsoExS4d := by
    rw [mem_zpowers_iff_mem_range_orderOf, ord]
    decide
  have strict : zpowers secondIsoExS4d < L := lt_of_le_of_ne rot (fun e =>
    outside (e.symm ▸ (subset_closure (Or.inr rfl) : secondIsoExS4t ∈ L)))
  have cap := Subgroup.card_dvd_of_le incl
  have floor := Subgroup.card_dvd_of_le rot
  have more := Subgroup.card_lt_of_lt strict
  have rotCount : Nat.card (zpowers secondIsoExS4d) = 4 := (Nat.card_zpowers _).trans ord
  have ambient : Nat.card secondIsoExS4FirstProduct = 8 := (secondIsoEx07NumericalTable 0).2.1
  rw [ambient] at cap
  have bound : Nat.card L ≤ 8 := Nat.le_of_dvd (by decide) cap
  rw [rotCount] at floor more
  have LCount : Nat.card L = 8 := by omega
  exact Subgroup.eq_of_le_of_card_ge incl (ambient.trans LCount.symm).le

theorem secondIsoEx07ConjugateBlockStabilizer :
    let c : SecondIsoExS4 := Equiv.swap 1 2
    let B : Finset (Finset (Fin 4)) := {{0, 2}, {1, 3}}
    ∀ x : SecondIsoExS4, x ∈ secondIsoExS4PartitionSet ↔
      B.image (Finset.image (c * x * c⁻¹)) = B := by decide

private def secondIsoExS4DihedralWord : DihedralGroup 4 → SecondIsoExS4
  | .r i => secondIsoExS4d ^ i.val
  | .sr i => secondIsoExS4t * secondIsoExS4d ^ i.val

noncomputable def secondIsoEx07ActualDihedralModel : DihedralGroup 4 ≃* secondIsoExS4PartitionStabilizer := by
  have carrier : ∀ x : DihedralGroup 4, secondIsoExS4DihedralWord x ∈ secondIsoExS4PartitionSet := by decide
  have mul : ∀ a b : DihedralGroup 4,
      secondIsoExS4DihedralWord (a * b) = secondIsoExS4DihedralWord a * secondIsoExS4DihedralWord b := by decide
  let F : DihedralGroup 4 →* secondIsoExS4PartitionStabilizer :=
    { toFun := fun x => ⟨secondIsoExS4DihedralWord x, carrier x⟩
      map_one' := Subtype.ext (by decide : secondIsoExS4DihedralWord 1 = 1)
      map_mul' := fun a b => Subtype.ext (mul a b) }
  have inj : ∀ a b : DihedralGroup 4, secondIsoExS4DihedralWord a = secondIsoExS4DihedralWord b → a = b := by decide
  have surj : ∀ x ∈ secondIsoExS4PartitionSet, ∃ d : DihedralGroup 4, secondIsoExS4DihedralWord d = x := by decide
  exact MulEquiv.ofBijective F
    ⟨fun a b eq => inj a b (congrArg Subtype.val eq),
      fun x => let ⟨a, ha⟩ := surj x.val x.property; ⟨a, Subtype.ext ha⟩⟩

theorem secondIsoEx07NamedProducts :
    secondIsoExS4H 0 ⊔ secondIsoExS4V = secondIsoExS4PartitionStabilizer ∧
    secondIsoExS4H 1 ⊔ secondIsoExS4V = alternatingGroup (Fin 4) ∧
    secondIsoExS4H 2 ⊔ secondIsoExS4V = secondIsoExS4PartitionStabilizer ∧
    secondIsoExS4H 3 ⊔ secondIsoExS4V = ⊤ := by
  refine ⟨secondIsoEx07FirstProductStabilizes, ?_, ?_, ?_⟩
  · apply Subgroup.eq_of_le_of_card_ge
    · apply sup_le
      · intro x hx
        have even : ∀ x ∈ secondIsoExS4HSet 1, Equiv.Perm.sign x = 1 := by decide
        apply Equiv.Perm.mem_alternatingGroup.mpr
        have m : x ∈ (secondIsoExS4H 1 : Set SecondIsoExS4) := hx
        rw [secondIsoExS4HCarriers] at m
        exact even x m
      · intro x hx
        have even : ∀ x ∈ secondIsoExS4VSet, Equiv.Perm.sign x = 1 := by decide
        exact Equiv.Perm.mem_alternatingGroup.mpr (even x hx)
    · rw [(secondIsoEx07NumericalTable 1).2.1, Nat.card_eq_fintype_card]
      decide
  · apply Subgroup.eq_of_le_of_card_ge
    · apply sup_le
      · rw [← secondIsoEx07FirstProductStabilizes]
        apply (Subgroup.closure_le _).mpr
        rintro x (rfl | rfl) <;>
          rw [secondIsoEx07FirstProductCoset.2] <;> decide
      · rw [← secondIsoEx07FirstProductStabilizes]
        exact le_sup_right
    · rw [secondIsoExS4PartitionCard, (secondIsoEx07NumericalTable 2).2.1]
      exact le_rfl
  · exact (Subgroup.card_eq_iff_eq_top _).mp ((secondIsoEx07NumericalTable 3).2.1.trans secondIsoExS4Card.symm)

theorem secondIsoEx07FourthIsPointStabilizer : secondIsoExS4H 3 = secondIsoExS4Fix := by
  apply SetLike.coe_injective
  rw [secondIsoExS4HCarriers, secondIsoExS4FixCarrier]
  rfl

end SecondIsoExercises04And05And07
section SecondIsoExercise07Ancillary

open Subgroup

theorem secondIsoEx07ExactlyThreeDihedralSubgroupsOfOrderEight :
    Nat.card {H : Subgroup SecondIsoExS4 // Nat.card H = 8} = 3 ∧
      ∀ H : Subgroup SecondIsoExS4, Nat.card H = 8 → Nonempty (DihedralGroup 4 ≃* H) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have power : 2 ^ (Nat.card SecondIsoExS4).factorization 2 = 8 := by
    rw [secondIsoExS4Card, show (24 : ℕ) = 2 ^ 3 * 3 by decide,
      Nat.factorization_mul (by decide : (2 : ℕ) ^ 3 ≠ 0) (by decide : (3 : ℕ) ≠ 0),
      Finsupp.add_apply, Nat.factorization_pow_self Nat.prime_two]
    have zero : Nat.factorization 3 2 = 0 := by
      rw [Nat.prime_three.factorization, Finsupp.single_eq_of_ne (by decide : (2 : ℕ) ≠ 3)]
    rw [zero]
    decide
  let P : Sylow 2 SecondIsoExS4 := Sylow.ofCard secondIsoExS4PartitionStabilizer
    (secondIsoExS4PartitionCard.trans power.symm)
  let e : {H : Subgroup SecondIsoExS4 // Nat.card H = 8} ≃ Sylow 2 SecondIsoExS4 :=
    { toFun := fun H => Sylow.ofCard H.val (H.property.trans power.symm)
      invFun := fun Q => ⟨Q.toSubgroup, Q.card_eq_multiplicity.trans power⟩
      left_inv := fun _ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  have notNormal : ¬ secondIsoExS4PartitionStabilizer.Normal := by
    intro hn
    let s : SecondIsoExS4 := Equiv.swap 1 2
    have mem : secondIsoExS4t ∈ secondIsoExS4PartitionStabilizer := by
      change secondIsoExS4t ∈ secondIsoExS4PartitionSet
      decide
    have out := hn.conj_mem secondIsoExS4t mem s
    exact (by decide : s * secondIsoExS4t * s⁻¹ ∉ secondIsoExS4PartitionSet) out
  let M := normalizer (secondIsoExS4PartitionStabilizer : Set SecondIsoExS4)
  have size : Nat.card M = 8 := by
    have incl : secondIsoExS4PartitionStabilizer ≤ M := Subgroup.le_normalizer
    have d1 := Subgroup.card_dvd_of_le incl
    rw [secondIsoExS4PartitionCard] at d1
    have d2 := M.card_subgroup_dvd_card
    rw [secondIsoExS4Card] at d2
    have bound : Nat.card M < 25 := Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) d2)
    have possibilities : ∀ i : Fin 25, 8 ∣ i.val → i.val ∣ 24 → i.val = 8 ∨ i.val = 24 := by decide
    rcases possibilities ⟨Nat.card M, bound⟩ d1 d2 with h | h
    · exact h
    · have eq : M = ⊤ := (M.card_eq_iff_eq_top).mp (h.trans secondIsoExS4Card.symm)
      exact False.elim (notNormal (Subgroup.normalizer_eq_top_iff.mp eq))
  constructor
  · rw [Nat.card_congr e, P.card_eq_index_normalizer]
    change M.index = 3
    rw [Subgroup.index_eq_card_div, secondIsoExS4Card, size]
  · intro H h
    let Q := Sylow.ofCard H (h.trans power.symm)
    exact ⟨secondIsoEx07ActualDihedralModel.trans (P.equiv Q)⟩

end SecondIsoExercise07Ancillary

end

section

open Arche.Lessons.Homomorphisms.KernelsAndProjections
open Arche.Lessons.Homomorphisms.FirstIsomorphism

section SmallIndices
variable {G : Type*} [Group G]

private theorem indexAsRestrictedImageOrder (H N : Subgroup G) [N.Normal] :
    (N.subgroupOf H).index = Nat.card (restrictedProjection H N).range := by
  change Nat.card (H ⧸ N.comap H.subtype) = _
  rw [← restrictedProjectionKernel]
  exact Nat.card_congr (firstIsoByChecking (restrictedProjection H N)).toEquiv

-- x.grp.homs.second-isomorphism.08
theorem coprimeSubgroupOrderForcesInclusion (H N : Subgroup G) [N.Normal]
    [Hfinite : Finite H] [N.FiniteIndex] (coprime : (Nat.card H).Coprime N.index) : H ≤ N := by
  let image := (restrictedProjection H N).range
  have d₁ : Nat.card image ∣ Nat.card H := by
    change Nat.card (restrictedProjection H N).range ∣ Nat.card H
    rw [← indexAsRestrictedImageOrder]
    exact (N.subgroupOf H).index_dvd_card
  have d₂ : Nat.card image ∣ N.index := image.card_subgroup_dvd_card
  have gcd := Nat.dvd_gcd d₁ d₂
  rw [coprime.gcd_eq_one] at gcd
  let : Finite image := Finite.of_surjective (restrictedProjection H N).rangeRestrict
    (restrictedProjection H N).rangeRestrict_surjective
  have eqBot : image = ⊥ := Subgroup.eq_bot_of_card_eq image (Nat.dvd_one.mp gcd)
  intro x hx
  have mem : restrictedProjection H N ⟨x,hx⟩ ∈ image := ⟨⟨x,hx⟩,rfl⟩
  rw [eqBot] at mem
  have kills : ((⟨x,hx⟩ : H) : H) ∈ (restrictedProjection H N).ker := Subgroup.mem_bot.mp mem
  rw [restrictedProjectionKernel] at kills
  exact kills

theorem oddOrderPermIsEvenByIndex {n : ℕ} (σ : Equiv.Perm (Fin n)) (odd : Odd (orderOf σ)) :
    σ ∈ alternatingGroup (Fin n) := by
  by_cases hn : 2 ≤ n
  · have nt : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp (by simpa only [Fintype.card_fin])
    have coprime : (Nat.card (Subgroup.zpowers σ)).Coprime (alternatingGroup (Fin n)).index := by
      rw [Nat.card_zpowers,alternatingGroup.index_eq_two]
      exact odd.coprime_two_right
    exact coprimeSubgroupOrderForcesInclusion (Subgroup.zpowers σ) (alternatingGroup (Fin n))
      coprime (Subgroup.mem_zpowers σ)
  · have finSub : Subsingleton (Fin n) := by
      have hn' : n < 2 := by omega
      interval_cases n <;> infer_instance
    rw [show σ = 1 from Subsingleton.elim _ _]
    exact (alternatingGroup (Fin n)).one_mem

-- x.grp.homs.second-isomorphism.12
theorem primeIndexSubgroupOutsideIsEverything (H N : Subgroup G) [N.Normal]
    (prime : N.index.Prime) (outside : ¬ H ≤ N) : H ⊔ N = ⊤ ∧ (N.subgroupOf H).index = N.index := by
  let R := (restrictedProjection H N).range
  have finite : Finite (G ⧸ N) := Nat.finite_of_card_ne_zero prime.ne_zero
  have nontrivial : R ≠ ⊥ := by
    intro eq
    apply outside
    intro h hh
    have mem : restrictedProjection H N ⟨h,hh⟩ ∈ R := ⟨⟨h,hh⟩,rfl⟩
    rw [eq] at mem
    have ker : (⟨h,hh⟩ : H) ∈ (restrictedProjection H N).ker := Subgroup.mem_bot.mp mem
    rw [restrictedProjectionKernel] at ker
    exact ker
  have size := R.card_subgroup_dvd_card
  have rangeCard : Nat.card R = N.index := (Nat.dvd_prime prime).mp size |>.resolve_left
    (fun h => nontrivial (Subgroup.eq_bot_of_card_eq R h))
  have top : R = ⊤ := Subgroup.eq_top_of_card_eq _ rangeCard
  constructor
  · apply top_unique
    intro x _
    change x ∈ ((H ⊔ N : Subgroup G) : Set G)
    rw [normalProductByProjectionIsJoin, ← reimageOfRestrictedProjection]
    change canonicalProjection N x ∈ R
    rw [top]
    trivial
  · rw [indexAsRestrictedImageOrder]
    exact rangeCard

theorem subgroupOddElementForcesEqualSignCounts {n : ℕ} (H : Subgroup (Equiv.Perm (Fin n)))
    (oddSome : ∃ h : H, (h : Equiv.Perm (Fin n)) ∉ alternatingGroup (Fin n)) :
    Nat.card {h : H // (h : Equiv.Perm (Fin n)) ∈ alternatingGroup (Fin n)} =
      Nat.card {h : H // (h : Equiv.Perm (Fin n)) ∉ alternatingGroup (Fin n)} := by
  classical
  have nt : Nontrivial (Fin n) := by
    rcases subsingleton_or_nontrivial (Fin n) with small | large
    · obtain ⟨h,hh⟩ := oddSome
      exact False.elim (hh (show (h : Equiv.Perm (Fin n)) ∈ alternatingGroup (Fin n) from by
        rw [show (h : Equiv.Perm (Fin n)) = 1 from Subsingleton.elim _ _]
        exact (alternatingGroup (Fin n)).one_mem))
    · exact large
  let A := alternatingGroup (Fin n)
  have outs : ¬ H ≤ A := fun le => by obtain ⟨h,hh⟩ := oddSome; exact hh (le h.property)
  have prime : A.index.Prime := by
    change (alternatingGroup (Fin n)).index.Prime
    rw [alternatingGroup.index_eq_two]
    exact Nat.prime_two
  have ind := (primeIndexSubgroupOutsideIsEverything H A prime outs).2
  have ind' : (A.subgroupOf H).index = 2 := ind.trans (alternatingGroup.index_eq_two (α := Fin n))
  have ls := (A.subgroupOf H).index_mul_card
  rw [ind'] at ls
  let p := fun h : H => (h : Equiv.Perm (Fin n)) ∈ A
  have parts := Nat.card_congr (Equiv.sumCompl p)
  rw [Nat.card_sum] at parts
  change Nat.card {h : H // p h} = Nat.card {h : H // ¬ p h}
  change 2 * Nat.card {h : H // p h} = Nat.card H at ls
  omega

end SmallIndices

end

section

section CoprimeIndicesAndPrimePowers

open Arche.Lessons.Homomorphisms.KernelsAndProjections
open scoped Pointwise

variable {G : Type*} [Group G]

-- x.grp.homs.second-isomorphism.09
theorem coprimeIndexAndNormalOrderForceReverseInclusion [Finite G] (H N : Subgroup G)
    [N.Normal] (coprime : H.index.Coprime (Nat.card N)) : N ≤ H := by
  let P := H ⊔ N
  have product : (P : Set G) = (N : Set G) * (H : Set G) :=
    (normalProductByProjectionIsJoin H N).trans (normalProductPermutesByProjection H N)
  have matched : (H.subgroupOf N).index = (H.subgroupOf P).index :=
    diamondIndicesByMatchedCosets N H P product
  have leftDvd : (H.subgroupOf P).index ∣ H.index :=
    Subgroup.relIndex_dvd_index_of_le (show H ≤ P from le_sup_left)
  have rightDvd : (H.subgroupOf P).index ∣ Nat.card N := by
    rw [← matched]
    exact (H.subgroupOf N).index_dvd_card
  have both := Nat.dvd_gcd leftDvd rightDvd
  rw [coprime.gcd_eq_one] at both
  have one : (H.subgroupOf N).index = 1 := matched.trans (Nat.dvd_one.mp both)
  exact Subgroup.relIndex_eq_one.mp one

-- x.grp.homs.second-isomorphism.13
private theorem valuationWhenSecondFactorPrimeTo {p a m : ℕ} (prime : p.Prime)
    (tail : ¬ p ∣ m) : (p^a*m).factorization p = a := by
  have np : p^a ≠ 0 := pow_ne_zero _ prime.ne_zero
  have nm : m ≠ 0 := fun h => tail (h.symm ▸ dvd_zero p)
  rw [Nat.factorization_mul np nm, Finsupp.add_apply,
    Nat.factorization_pow_self prime, Nat.factorization_eq_zero_of_not_dvd tail, add_zero]

theorem sylowIntersectionAndImageByDiamond [Finite G] (P N : Subgroup G) [N.Normal]
    {p a m : ℕ} (prime : p.Prime) (cardG : Nat.card G = p^a * m) (tail : ¬ p ∣ m)
    (cardP : Nat.card P = p^a) :
    Nat.card (P ⊓ N : Subgroup G) = p ^ (Nat.card N).factorization p ∧
      Nat.card (restrictedProjection P N).range = p ^ (Nat.card (G ⧸ N)).factorization p := by
  let W := P ⊔ N
  let R := (restrictedProjection P N).range
  have indexP : P.index = m := by
    have h := P.index_mul_card
    rw [cardP,cardG,mul_comm (p^a) m] at h
    exact Nat.eq_of_mul_eq_mul_right (pow_pos prime.pos _) h
  have relPrime : ¬ p ∣ (P.subgroupOf W).index := fun d =>
    tail (d.trans (indexP ▸ Subgroup.relIndex_dvd_index_of_le (show P ≤ W from le_sup_left)))
  have WPrime : ¬ p ∣ W.index := fun d =>
    tail (d.trans (indexP ▸ Subgroup.index_dvd_of_le (show P ≤ W from le_sup_left)))
  have overlapOrderDvd : Nat.card (P ⊓ N : Subgroup G) ∣ p^a := by
    rw [← cardP]
    exact Subgroup.card_dvd_of_le inf_le_left
  obtain ⟨b,_,hB⟩ := (Nat.dvd_prime_pow prime).mp overlapOrderDvd
  have productLeft : (W : Set G) = (N : Set G) * (P : Set G) :=
    (normalProductByProjectionIsJoin P N).trans (normalProductPermutesByProjection P N)
  have diamond : (P.subgroupOf N).index = (P.subgroupOf W).index :=
    diamondIndicesByMatchedCosets N P W productLeft
  have hN := (P.subgroupOf N).index_mul_card
  let e : P.subgroupOf N ≃ (P ⊓ N : Subgroup G) :=
    ⟨fun x => ⟨x.val,x.property,x.val.property⟩,
      fun x => ⟨⟨x,x.property.2⟩,x.property.1⟩,fun _ => rfl,fun _ => rfl⟩
  rw [diamond,Nat.card_congr e,hB,mul_comm] at hN
  have vN : (Nat.card N).factorization p = b := by
    rw [← hN]
    exact valuationWhenSecondFactorPrimeTo prime relPrime
  refine ⟨hB.trans (congrArg (p ^ ·) vN.symm),?_⟩
  have imageOrderDvd : Nat.card R ∣ p^a := by
    rw [← cardP]
    change Nat.card (restrictedProjection P N).range ∣ Nat.card P
    rw [← indexAsRestrictedImageOrder]
    exact (N.subgroupOf P).index_dvd_card
  obtain ⟨c,_,hC⟩ := (Nat.dvd_prime_pow prime).mp imageOrderDvd
  have hW := (N.subgroupOf W).index_mul_card
  let en : N.subgroupOf W ≃* N := Subgroup.subgroupOfEquivOfLe (show N ≤ W from le_sup_right)
  rw [indexAsRestrictedImageOrder W N, sameRestrictedImageOnProduct P N,
    Nat.card_congr en.toEquiv] at hW
  have hq : (Nat.card (G ⧸ N)) * Nat.card N = Nat.card G := N.index_mul_card
  have hg := W.index_mul_card
  rw [← hW,← mul_assoc,← hq] at hg
  have r : W.index * Nat.card R = Nat.card (G ⧸ N) :=
    Nat.eq_of_mul_eq_mul_right Nat.card_pos hg
  rw [hC,mul_comm] at r
  have vQ : (Nat.card (G ⧸ N)).factorization p = c := by
    rw [← r]
    exact valuationWhenSecondFactorPrimeTo prime WPrime
  exact hC.trans (congrArg (p ^ ·) vQ.symm)

end CoprimeIndicesAndPrimePowers

end

section

section CoprimeIndexSquareExample

-- x.grp.homs.second-isomorphism.09, apply the count to the normal Klein four.
theorem secondIsoS4AllOrderEightContainKlein (H : Subgroup SIS4) (h : Nat.card H = 8) :
    siV ≤ H := by
  have cardS4 : Nat.card SIS4 = 24 := by
    rw [Nat.card_perm,Nat.card_fin]
    decide
  have cardV : Nat.card siV = 4 := by
    change Nat.card {x : SIS4 // x ∈ siVSet} = 4
    exact (Nat.card_eq_finsetCard siVSet).trans (by decide)
  apply coprimeIndexAndNormalOrderForceReverseInclusion H siV
  rw [Subgroup.index_eq_card_div,cardS4,h,cardV]
  decide

end CoprimeIndexSquareExample

end

section

open scoped Pointwise

section CancellationComplement
variable {G : Type*} [Group G]

-- x.grp.homs.second-isomorphism.10
theorem nestedSubgroupDeterminedByProductAndMeeting (H L N : Subgroup G) (inc : H ≤ L)
    (product : (H : Set G) * (N : Set G) = (L : Set G) * (N : Set G))
    (meeting : H ⊓ N = L ⊓ N) : H = L := by
  apply le_antisymm inc
  intro x hx
  have xs : x ∈ (H : Set G) * (N : Set G) := by
    rw [product]
    exact ⟨x,hx,1,N.one_mem,mul_one _⟩
  obtain ⟨h,hh,n,hn,e⟩ := xs
  have enx : n = h⁻¹*x := by rw [← e,inv_mul_cancel_left]
  have hw : n ∈ L := enx ▸ L.mul_mem (L.inv_mem (inc hh)) hx
  have hm : n ∈ (L ⊓ N : Subgroup G) := ⟨hw,hn⟩
  rw [← meeting] at hm
  rw [← e]
  exact H.mul_mem hh hm.1

theorem nestedSubgroupDeterminedByDedekind (H L N : Subgroup G) (inc : H ≤ L)
    (product : (H : Set G) * (N : Set G) = (L : Set G) * (N : Set G))
    (meeting : H ⊓ N = L ⊓ N) : H = L := by
  apply (Arche.Lessons.Cosets.DedekindLaw.dedekindCancelByAbsorption H N L inc product.symm ?_).symm
  simpa only [inf_comm N L,inf_comm N H] using meeting.symm

-- x.grp.homs.second-isomorphism.15
noncomputable def complementsAreIsomorphic (N A B : Subgroup G) [N.Normal]
    (aMeet : A ⊓ N = ⊥) (bMeet : B ⊓ N = ⊥) (aAll : A ⊔ N = ⊤) (bAll : B ⊔ N = ⊤) : A ≃* B :=
  (complementIsoOfWholeProduct A N aMeet aAll).symm.trans
    (complementIsoOfWholeProduct B N bMeet bAll)

end CancellationComplement

end

section

open Subgroup
open scoped Pointwise

private abbrev SecondIsoEx11D6 := DihedralGroup 6
private abbrev secondIsoEx11r : SecondIsoEx11D6 := DihedralGroup.r 1
private abbrev secondIsoEx11s : SecondIsoEx11D6 := DihedralGroup.sr 0
private abbrev secondIsoEx11z : SecondIsoEx11D6 := secondIsoEx11r^3

theorem secondIsoExercise11RotationAndReflectionTests (k : ZMod 6) :
    (secondIsoEx11s * DihedralGroup.r k * secondIsoEx11s⁻¹ = DihedralGroup.r (-k)) ∧
    (secondIsoEx11s * DihedralGroup.r k = DihedralGroup.r k * secondIsoEx11s ↔ 6 ∣ 2*k.val) ∧
    secondIsoEx11r * DihedralGroup.sr k = DihedralGroup.sr (k-1) ∧
    DihedralGroup.sr k * secondIsoEx11r = DihedralGroup.sr (k+1) ∧
    secondIsoEx11r * DihedralGroup.sr k ≠ DihedralGroup.sr k * secondIsoEx11r := by
  revert k
  decide

theorem secondIsoExercise11CentreExact (x : SecondIsoEx11D6) :
    x ∈ center SecondIsoEx11D6 ↔ x=1 ∨ x=secondIsoEx11z := by
  constructor
  · intro hx
    cases x with
    | r k =>
      have test := (secondIsoExercise11RotationAndReflectionTests k).2.1.mp (mem_center_iff.mp hx secondIsoEx11s)
      exact (by decide : ∀ k : ZMod 6, 6 ∣ 2*k.val → DihedralGroup.r k=1 ∨ DihedralGroup.r k=secondIsoEx11z) k test
    | sr k =>
      exact ((secondIsoExercise11RotationAndReflectionTests k).2.2.2.2 (mem_center_iff.mp hx secondIsoEx11r)).elim
  · rintro (rfl | rfl)
    · exact (center _).one_mem
    · exact mem_center_iff.mpr (by decide : ∀ y : SecondIsoEx11D6, y*secondIsoEx11z=secondIsoEx11z*y)

private def secondIsoEx11HSet : Finset SecondIsoEx11D6 :=
  {1,secondIsoEx11r^2,secondIsoEx11r^4,secondIsoEx11s,
    secondIsoEx11s*secondIsoEx11r^2,secondIsoEx11s*secondIsoEx11r^4}

private def secondIsoEx11H : Subgroup SecondIsoEx11D6 :=
  ofDiv secondIsoEx11HSet ⟨1,by decide⟩ (by decide)

theorem secondIsoExercise11NamedSubgroup :
    secondIsoEx11H = closure {secondIsoEx11r^2,secondIsoEx11s} ∧ Nat.card secondIsoEx11H = 6 ∧
    orderOf (secondIsoEx11r^2) = 3 ∧
    secondIsoEx11s*(secondIsoEx11r^2)*secondIsoEx11s⁻¹ = (secondIsoEx11r^2)⁻¹ := by
  refine ⟨?_,(Nat.card_eq_finsetCard secondIsoEx11HSet).trans (by decide),?_,by decide⟩
  · have gens : ({secondIsoEx11r^2,secondIsoEx11s} : Set SecondIsoEx11D6) ⊆ secondIsoEx11H := by
      intro x hx
      rcases hx with e | e
      · exact e.symm ▸ (by decide : secondIsoEx11r^2 ∈ secondIsoEx11HSet)
      · exact e.symm ▸ (by decide : secondIsoEx11s ∈ secondIsoEx11HSet)
    apply le_antisymm ?_ ((closure_le _).mpr gens)
    intro x hx
    change x ∈ secondIsoEx11HSet at hx
    obtain ⟨k,h⟩ := (by decide : ∀ x ∈ secondIsoEx11HSet, ∃ k : Fin 3,
      x=(secondIsoEx11r^2)^k.val ∨ x=secondIsoEx11s*(secondIsoEx11r^2)^k.val) x hx
    have rMem : secondIsoEx11r^2 ∈ closure ({secondIsoEx11r^2,secondIsoEx11s} : Set SecondIsoEx11D6) :=
      subset_closure (by simp)
    have sMem : secondIsoEx11s ∈ closure ({secondIsoEx11r^2,secondIsoEx11s} : Set SecondIsoEx11D6) :=
      subset_closure (by simp)
    rcases h with e | e
    · rw [e]
      exact pow_mem rMem _
    · rw [e]
      exact mul_mem sMem (pow_mem rMem _)
  · exact orderOf_eq_prime (by decide) (by decide)

private def secondIsoEx11D3Label (x : DihedralGroup 3) : SecondIsoEx11D6 :=
  match x with
  | .r i => DihedralGroup.r ((2*i.val : ℕ) : ZMod 6)
  | .sr i => DihedralGroup.sr ((2*i.val : ℕ) : ZMod 6)

private def secondIsoEx11D3Hom : DihedralGroup 3 →* secondIsoEx11H where
  toFun x := ⟨secondIsoEx11D3Label x,(by decide : ∀ x : DihedralGroup 3, secondIsoEx11D3Label x ∈ secondIsoEx11HSet) x⟩
  map_one' := Subtype.ext (by decide)
  map_mul' x y := Subtype.ext ((by decide : ∀ a b : DihedralGroup 3,
    secondIsoEx11D3Label (a*b)=secondIsoEx11D3Label a*secondIsoEx11D3Label b) x y)

private noncomputable def secondIsoEx11HAsDihedral : DihedralGroup 3 ≃* secondIsoEx11H := by
  have inj : Function.Injective secondIsoEx11D3Hom := by
    intro x y he
    exact (by decide : ∀ a b : DihedralGroup 3, secondIsoEx11D3Label a=secondIsoEx11D3Label b → a=b) x y
       (congrArg Subtype.val he)
  have onto : Function.Surjective secondIsoEx11D3Hom := by
    rintro ⟨x,hx⟩
    obtain ⟨y,e⟩ := (by decide : ∀ x ∈ secondIsoEx11HSet, ∃ y : DihedralGroup 3, secondIsoEx11D3Label y=x) x hx
    exact ⟨y,Subtype.ext e⟩
  exact MulEquiv.ofBijective secondIsoEx11D3Hom ⟨inj,onto⟩

private theorem secondIsoEx11CentreIntersection : secondIsoEx11H ⊓ center SecondIsoEx11D6 = ⊥ := by
  ext x
  rw [mem_bot]
  constructor
  · rintro ⟨h,z⟩
    rcases (secondIsoExercise11CentreExact x).mp z with rfl | rfl
    · rfl
    · exact (by decide : secondIsoEx11z ∉ secondIsoEx11HSet) h |>.elim
  · rintro rfl
    exact (secondIsoEx11H ⊓ center SecondIsoEx11D6).one_mem

theorem secondIsoExercise11ComplementProductAndOrder :
    ((secondIsoEx11H : Set SecondIsoEx11D6)*(center SecondIsoEx11D6 : Set SecondIsoEx11D6)).ncard = 12 ∧
    (secondIsoEx11H : Set SecondIsoEx11D6)*(center SecondIsoEx11D6 : Set SecondIsoEx11D6) = Set.univ := by
  let Z := center SecondIsoEx11D6
  have setEq : (Z : Set SecondIsoEx11D6) = ↑({1,secondIsoEx11z} : Finset SecondIsoEx11D6) := by
    ext x
    change x ∈ center SecondIsoEx11D6 ↔ x ∈ ({1,secondIsoEx11z} : Finset SecondIsoEx11D6)
    simpa only [Finset.mem_insert,Finset.mem_singleton] using secondIsoExercise11CentreExact x
  have zcard : Nat.card Z=2 := (congrArg Set.ncard setEq).trans ((Set.ncard_coe_finset _).trans (by decide))
  have card := (Arche.Lessons.Cosets.SubgroupProducts.productCountByMultiplicationFibres secondIsoEx11H Z).1
  rw [secondIsoExercise11NamedSubgroup.2.1,zcard,show secondIsoEx11H ⊓ Z = ⊥ from secondIsoEx11CentreIntersection,card_bot,mul_one] at card
  refine ⟨card.symm,Set.eq_of_subset_of_ncard_le (Set.subset_univ _) ?_⟩
  rw [Set.ncard_univ,← card]
  exact (Nat.card_eq_fintype_card.trans (by decide : Fintype.card SecondIsoEx11D6 = 6*2)).le

noncomputable def secondIsoExercise11CentreQuotientAsS3 :
    SecondIsoEx11D6 ⧸ center SecondIsoEx11D6 ≃* Equiv.Perm (ZMod 3) := by
  have full : secondIsoEx11H ⊔ center SecondIsoEx11D6 = ⊤ := by
    rw [sup_eq_closure_mul,secondIsoExercise11ComplementProductAndOrder.2,Subgroup.closure_univ]
  exact (complementIsoOfWholeProduct _ _ secondIsoEx11CentreIntersection full).trans
    (secondIsoEx11HAsDihedral.symm.trans Arche.Lessons.Homomorphisms.Isomorphisms.triangleNormalFormIsomorphism)

end

section

open Arche.Lessons.Homomorphisms.FirstIsomorphism

section Exercise14
variable {G : Type*} [Group G]

-- x.grp.homs.second-isomorphism.14, the finite obstruction
theorem finiteNontrivialOverlapSmallerQuotient [Finite G] (H K : Subgroup G) [K.Normal]
    (overlap : H ⊓ K ≠ ⊥) :
    Nat.card ((H ⊔ K : Subgroup G) ⧸ K.subgroupOf (H ⊔ K)) < Nat.card H := by
  rw [← Nat.card_congr (secondIsoByRestriction H K).toEquiv]
  change (K.subgroupOf H).index < Nat.card H
  have asOrd : Nat.card (K.subgroupOf H) ≠ 1 := by
    intro ht
    apply overlap
    have eq := Subgroup.eq_bot_of_card_eq (K.subgroupOf H) ht
    rw [Subgroup.eq_bot_iff_forall]
    intro x hx
    have mem : (⟨x,hx.1⟩ : H) ∈ K.subgroupOf H := hx.2
    rw [eq] at mem
    exact congrArg Subtype.val (Subgroup.mem_bot.mp mem)
  have nonzero : 0 < Nat.card (K.subgroupOf H) := Nat.card_pos
  have idxPos : 0 < (K.subgroupOf H).index := (K.subgroupOf H).index_ne_zero_of_finite.pos
  have prod := (K.subgroupOf H).index_mul_card
  calc
    (K.subgroupOf H).index = (K.subgroupOf H).index*1 := (mul_one _).symm
    _ < (K.subgroupOf H).index * Nat.card (K.subgroupOf H) :=
      Nat.mul_lt_mul_of_pos_left (by omega) idxPos
    _ = Nat.card H := prod

private abbrev BinarySequences := ℕ →₀ ZMod 2

private noncomputable def shiftFiniteSupport : BinarySequences →+ BinarySequences :=
  Finsupp.comapDomain.addMonoidHom Nat.succ_injective

private noncomputable def prependedZero (s : BinarySequences) : BinarySequences :=
  Finsupp.embDomain ⟨Nat.succ,Nat.succ_injective⟩ s

private theorem shiftSurjective : Function.Surjective shiftFiniteSupport :=
  fun s => ⟨prependedZero s, Finsupp.comapDomain_embDomain ⟨Nat.succ,Nat.succ_injective⟩ s⟩

private def onlyFirstTerm : AddSubgroup BinarySequences where
  carrier := {x | ∀ n : ℕ, x (Nat.succ n) = 0}
  zero_mem' := fun _ => rfl
  add_mem' {x y} hx hy n := by
    change x (Nat.succ n) + y (Nat.succ n) = 0
    rw [hx n,hy n,add_zero]
  neg_mem' {x} hx n := by
    change -x (Nat.succ n) = 0
    rw [hx n,neg_zero]

private theorem shiftKernel : shiftFiniteSupport.ker = onlyFirstTerm := by
  ext x
  constructor
  · intro hx n
    exact DFunLike.congr_fun hx n
  · intro hx
    apply Finsupp.ext
    exact hx

private theorem oneTermNeZero : (Finsupp.single 0 (1 : ZMod 2) : BinarySequences) ≠ 0 := by
  intro e
  have h := DFunLike.congr_fun e 0
  exact one_ne_zero (show (1 : ZMod 2) = 0 by simpa only [Finsupp.single_eq_same,Finsupp.zero_apply] using h)

theorem finiteSupportFirstTermHasOrderTwo : Nat.card onlyFirstTerm = 2 := by
  let e : onlyFirstTerm ≃ ZMod 2 :=
    { toFun := fun x => x.val 0
      invFun := fun t => ⟨Finsupp.single 0 t,fun n => by simp⟩
      left_inv := fun x => Subtype.ext (Finsupp.ext (fun n => by
        cases n with
        | zero => simp
        | succ n => exact (Finsupp.single_eq_of_ne (Nat.succ_ne_zero n)).trans (x.property n).symm))
      right_inv := fun t => Finsupp.single_eq_same }
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,ZMod.card]

theorem finiteSupportFirstTermNontrivial : onlyFirstTerm ≠ ⊥ := by
  intro h
  have mem : (Finsupp.single 0 (1 : ZMod 2) : BinarySequences) ∈ onlyFirstTerm := fun n => by simp
  rw [h] at mem
  exact oneTermNeZero (AddSubgroup.mem_bot.mp mem)

noncomputable def finiteSupportQuotientIsSameGroup :
    BinarySequences ⧸ onlyFirstTerm ≃+ BinarySequences := by
  exact (QuotientAddGroup.quotientAddEquivOfEq shiftKernel.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective shiftFiniteSupport shiftSurjective)

end Exercise14

end

section

section Prufer
private abbrev RationalsModIntegers := ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)

private abbrev rationalClass : ℚ →+ RationalsModIntegers :=
  QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ))

private theorem rationalClassZero (q : ℚ) :
    rationalClass q = 0 ↔ ∃ z : ℤ, q = (z : ℚ) := by
  change (q : RationalsModIntegers) = (0 : RationalsModIntegers) ↔ _
  rw [eq_comm]
  change ((0 : ℚ) : RationalsModIntegers) = q ↔ _
  rw [QuotientAddGroup.eq,neg_zero,zero_add,AddSubgroup.mem_zmultiples_iff]
  exact ⟨fun ⟨z,hz⟩ => ⟨z,by simpa only [zsmul_eq_mul,mul_one] using hz.symm⟩,
    fun ⟨z,hz⟩ => ⟨z,by simpa only [zsmul_eq_mul,mul_one] using hz.symm⟩⟩

private def pPrimaryClasses (p : ℕ) : AddSubgroup RationalsModIntegers where
  carrier := {x | ∃ j : ℕ, (p^j) • x = 0}
  zero_mem' := ⟨0,nsmul_zero _⟩
  add_mem' {x y} := by
    rintro ⟨j,hj⟩ ⟨k,hk⟩
    refine ⟨j+k,?_⟩
    have hx : (p^(j+k)) • x = 0 := by
      rw [pow_add,mul_comm (p^j) (p^k),mul_smul,hj,smul_zero]
    have hy : (p^(j+k)) • y = 0 := by rw [pow_add,mul_smul,hk,smul_zero]
    rw [nsmul_add,hx,hy,add_zero]
  neg_mem' {x} := by
    rintro ⟨j,hj⟩
    exact ⟨j,by rw [smul_neg,hj,neg_zero]⟩

theorem pruferMembershipByOrder (p : ℕ) (prime : p.Prime) (x : RationalsModIntegers) :
    x ∈ pPrimaryClasses p ↔ ∃ j : ℕ, addOrderOf x = p^j := by
  constructor
  · rintro ⟨j,hj⟩
    obtain ⟨k,_,e⟩ := (Nat.dvd_prime_pow prime).mp (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hj)
    exact ⟨k,e⟩
  · rintro ⟨j,hj⟩
    exact ⟨j,hj ▸ addOrderOf_nsmul_eq_zero x⟩

private def pruferTimesPrime (p : ℕ) : pPrimaryClasses p →+ pPrimaryClasses p :=
  nsmulAddMonoidHom (α := pPrimaryClasses p) p

private theorem pruferTimesPrimeSurjective (p : ℕ) (hp : 0 < p) :
    Function.Surjective (pruferTimesPrime p) := by
  have pq : (p : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hp
  intro x
  obtain ⟨q,hq⟩ := QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1 : ℚ)) x.val
  have oneLayer : p • rationalClass (q / (p : ℚ)) = x.val := by
    rw [← map_nsmul,nsmul_eq_mul,mul_div_cancel₀ _ pq]
    exact hq
  obtain ⟨j,hj⟩ := x.property
  refine ⟨⟨rationalClass (q / (p : ℚ)),⟨j+1,?_⟩⟩,Subtype.ext oneLayer⟩
  rw [pow_succ,mul_smul,oneLayer,hj]

private theorem classOfPrimeFractionKilled (p : ℕ) (hp : 0 < p) (z : ℤ) :
    p • rationalClass ((z : ℚ) / (p : ℚ)) = 0 := by
  have pq : (p : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hp
  rw [← map_nsmul,nsmul_eq_mul,mul_div_cancel₀ _ pq]
  exact (rationalClassZero _).mpr ⟨z,rfl⟩

private def pruferResidue (p : ℕ) (hp : 0 < p) (i : Fin p) :
    (pruferTimesPrime p).ker := by
  have zero := classOfPrimeFractionKilled p hp (i.val : ℤ)
  change p • rationalClass ((i.val : ℚ)/(p : ℚ)) = 0 at zero
  refine ⟨⟨rationalClass ((i.val : ℚ)/(p : ℚ)),?_⟩,?_⟩
  · exact ⟨1,by simpa only [pow_one] using zero⟩
  · exact Subtype.ext zero

private theorem pruferResidueSurj (p : ℕ) (hp : 0 < p) :
    Function.Surjective (pruferResidue p hp) := by
  have pz : (0 : ℤ) < p := by exact_mod_cast hp
  have pq : (p : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hp
  intro x
  obtain ⟨q,hq⟩ := QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1 : ℚ)) x.val.val
  have killed : p • (x.val.val : RationalsModIntegers) = 0 :=
    congrArg Subtype.val x.property
  rw [← hq,← map_nsmul,nsmul_eq_mul] at killed
  obtain ⟨k,hk⟩ := (rationalClassZero _).mp killed
  have qEq : q = (k : ℚ)/(p : ℚ) := by
    apply (eq_div_iff pq).mpr
    rwa [mul_comm]
  let r := k % (p : ℤ)
  have rnonneg : 0 ≤ r := Int.emod_nonneg _ (ne_of_gt pz)
  have rlt : r < (p : ℤ) := Int.emod_lt_of_pos _ pz
  let i : Fin p := ⟨r.toNat,by exact_mod_cast (Int.toNat_of_nonneg rnonneg).symm ▸ rlt⟩
  refine ⟨i,Subtype.ext (Subtype.ext ?_)⟩
  change rationalClass ((r.toNat : ℚ)/(p : ℚ)) = x.val.val
  have rcast : (r.toNat : ℚ) = (r : ℚ) := by exact_mod_cast Int.toNat_of_nonneg rnonneg
  rw [← hq,qEq,rcast]
  have relation : rationalClass ((k : ℚ)/(p : ℚ) - (r : ℚ)/(p : ℚ)) = 0 := by
    apply (rationalClassZero _).mpr
    refine ⟨k/(p : ℤ),?_⟩
    rw [← sub_div]
    apply (div_eq_iff pq).mpr
    have e : k - r = (k/(p : ℤ))*(p : ℤ) := by
      dsimp [r]
      have h := Int.emod_add_mul_ediv k (p : ℤ)
      rw [mul_comm] at h
      omega
    exact_mod_cast e
  rw [map_sub,sub_eq_zero] at relation
  exact relation.symm

private theorem pruferResidueInjective (p : ℕ) (hp : 0 < p) :
    Function.Injective (pruferResidue p hp) := by
  intro i j e
  have pq : (0 : ℚ) < p := by exact_mod_cast hp
  have same := congrArg (fun x : (pruferTimesPrime p).ker => x.val.val) e
  change rationalClass ((i.val : ℚ)/(p : ℚ)) = rationalClass ((j.val : ℚ)/(p : ℚ)) at same
  have zero : rationalClass ((i.val : ℚ)/(p : ℚ) - (j.val : ℚ)/(p : ℚ)) = 0 := by
    rw [map_sub,same,sub_self]
  obtain ⟨z,hz⟩ := (rationalClassZero _).mp zero
  have i0 : 0 ≤ (i.val : ℚ)/(p : ℚ) := by positivity
  have j0 : 0 ≤ (j.val : ℚ)/(p : ℚ) := by positivity
  have i1 : (i.val : ℚ)/(p : ℚ) < 1 := (div_lt_one pq).mpr (by exact_mod_cast i.isLt)
  have j1 : (j.val : ℚ)/(p : ℚ) < 1 := (div_lt_one pq).mpr (by exact_mod_cast j.isLt)
  have lower : (-1 : ℤ) < z := by exact_mod_cast (show (-1 : ℚ) < (z : ℚ) by linarith)
  have upper : z < (1 : ℤ) := by exact_mod_cast (show (z : ℚ) < 1 by linarith)
  have z0 : z = 0 := by omega
  rw [z0,Int.cast_zero] at hz
  have eq := sub_eq_zero.mp hz
  apply Fin.ext
  have h := (eq_div_iff (ne_of_gt pq)).mp eq
  rw [div_mul_cancel₀ _ (ne_of_gt pq)] at h
  exact_mod_cast h

theorem pruferKernelOrder (p : ℕ) (prime : p.Prime) :
    Nat.card (pruferTimesPrime p).ker = p := by
  let e := Equiv.ofBijective (pruferResidue p prime.pos)
    ⟨pruferResidueInjective p prime.pos,pruferResidueSurj p prime.pos⟩
  rw [← Nat.card_congr e,Nat.card_fin]

noncomputable def pruferQuotientByOrderPrime (p : ℕ) (prime : p.Prime) :
    pPrimaryClasses p ⧸ (pruferTimesPrime p).ker ≃+ pPrimaryClasses p :=
  QuotientAddGroup.quotientKerEquivOfSurjective (pruferTimesPrime p)
    (pruferTimesPrimeSurjective p prime.pos)

end Prufer

end

section

open Subgroup
open scoped Pointwise

theorem secondIsoExercise16TwoNumberIdentity (a b : ℕ) (ap : 0 < a) (bp : 0 < b) :
    a.gcd b * a.lcm b = a*b :=
  (secondIsoGcdAndLcmByDiamond a b ap bp).2.2.2

theorem secondIsoExercise16NamedTripleComputations :
    ((2 : ℕ).gcd 2).gcd 2 = 2 ∧ ((2 : ℕ).lcm 2).lcm 2 = 2 ∧
    (((2 : ℕ).gcd 2).gcd 2) * (((2 : ℕ).lcm 2).lcm 2) = 4 ∧ 2*2*2 = 8 ∧
    ((4 : ℕ).gcd 6).gcd 10 = 2 ∧ ((4 : ℕ).lcm 6).lcm 10 = 60 ∧
    (((4 : ℕ).gcd 6).gcd 10) * (((4 : ℕ).lcm 6).lcm 10) = 120 ∧ 4*6*10 = 240 ∧
    (((4 : ℕ).lcm 6).lcm 10) * ((4 : ℕ).gcd 6) * ((6 : ℕ).gcd 10) * ((10 : ℕ).gcd 4) =
      4*6*10*(((4 : ℕ).gcd 6).gcd 10) := by decide

private theorem secondIsoExercise16GcdOfPairwiseGcds (a b c : ℕ) :
    (a.gcd c).gcd (b.gcd c) = (a.gcd b).gcd c := by
  calc
    (a.gcd c).gcd (b.gcd c) = (a.gcd b).gcd (c.gcd c) := by ac_rfl
    _ = _ := by rw [Nat.gcd_self]

private theorem secondIsoExercise16PrimeExponentRule (a b n : ℕ)
    (an : a ≠ 0) (bn : b ≠ 0) (nn : n ≠ 0) :
    (a.lcm b).gcd n = (a.gcd n).lcm (b.gcd n) := by
  have ag : a.gcd n ≠ 0 := (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero an)).ne'
  have bg : b.gcd n ≠ 0 := (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero bn)).ne'
  have ab : a.lcm b ≠ 0 := Nat.lcm_ne_zero an bn
  apply Nat.factorization_inj (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero ab)).ne'
    (Nat.lcm_ne_zero ag bg)
  rw [Nat.factorization_gcd ab nn,Nat.factorization_lcm an bn,Nat.factorization_lcm ag bg,
    Nat.factorization_gcd an nn,Nat.factorization_gcd bn nn]
  ext p
  simp only [Finsupp.inf_apply,Finsupp.sup_apply]
  change min (max (a.factorization p) (b.factorization p)) (n.factorization p) =
    max (min (a.factorization p) (n.factorization p)) (min (b.factorization p) (n.factorization p))
  rcases le_total (a.factorization p) (b.factorization p) with h | h
  · rw [max_eq_right h,max_eq_right (min_le_min_right _ h)]
  · rw [max_eq_left h,max_eq_left (min_le_min_right _ h)]

theorem secondIsoExercise16TripleFormula (a b c : ℕ) (ap : 0 < a) (bp : 0 < b) (cp : 0 < c) :
    (a.lcm b).lcm c * (a.gcd b) * (b.gcd c) * (c.gcd a) =
      a*b*c*((a.gcd b).gcd c) := by
  let L := a.lcm b
  let d := a.gcd b
  let x := a.gcd c
  let y := b.gcd c
  let g := d.gcd c
  have lp : 0 < L := Nat.pos_of_ne_zero (Nat.lcm_ne_zero ap.ne' bp.ne')
  have xp : 0 < x := Nat.gcd_pos_of_pos_left _ ap
  have yp : 0 < y := Nat.gcd_pos_of_pos_left _ bp
  have distr : L.gcd c = x.lcm y :=
    secondIsoExercise16PrimeExponentRule a b c ap.ne' bp.ne' cp.ne'
  have twoAB : d*L=a*b := secondIsoExercise16TwoNumberIdentity a b ap bp
  have twoLC : (L.gcd c)*(L.lcm c)=L*c := secondIsoExercise16TwoNumberIdentity L c lp cp
  have twoXY : g*(x.lcm y)=x*y := by
    change (a.gcd b).gcd c * (x.lcm y) = x*y
    rw [← secondIsoExercise16GcdOfPairwiseGcds a b c]
    exact secondIsoExercise16TwoNumberIdentity x y xp yp
  rw [Nat.gcd_comm c a]
  change (L.lcm c)*d*y*x = a*b*c*g
  calc
    _ = (L.lcm c)*d*(x*y) := by ac_rfl
    _ = (L.lcm c)*d*(g*(x.lcm y)) := by rw [twoXY]
    _ = ((L.gcd c)*(L.lcm c))*d*g := by rw [distr]; ac_rfl
    _ = (L*c)*d*g := by rw [twoLC]
    _ = (d*L)*c*g := by ac_rfl
    _ = _ := by rw [twoAB]

theorem secondIsoExercise16IntegerSubgroupsDistribute (a b c : ℕ) (ap : 0 < a) (bp : 0 < b) (cp : 0 < c) :
    (siZ a ⊓ siZ b : Subgroup SIZ) ⊔ siZ c = (siZ a ⊔ siZ c) ⊓ (siZ b ⊔ siZ c) := by
  rw [siZMeet,siZSum,siZSum,siZSum,siZMeet,
    secondIsoExercise16PrimeExponentRule _ _ _ ap.ne' bp.ne' cp.ne']

private abbrev SecondIsoV4 := Multiplicative (ZMod 2 × ZMod 2)
private abbrev secondIsoVa : SecondIsoV4 := Multiplicative.ofAdd (1,0)
private abbrev secondIsoVb : SecondIsoV4 := Multiplicative.ofAdd (0,1)
private abbrev secondIsoVc : SecondIsoV4 := Multiplicative.ofAdd (1,1)

private def secondIsoSubgroupOfList {G : Type*} [Group G] [DecidableEq G] (S : Finset G)
    (e : 1 ∈ S) (closed : ∀ a ∈ S, ∀ b ∈ S, a*b⁻¹ ∈ S) : Subgroup G :=
  ofDiv S ⟨1,e⟩ closed

private def secondIsoVaSet : Finset SecondIsoV4 := {1,secondIsoVa}
private def secondIsoVbSet : Finset SecondIsoV4 := {1,secondIsoVb}
private def secondIsoVcSet : Finset SecondIsoV4 := {1,secondIsoVc}
private def secondIsoVA : Subgroup SecondIsoV4 := secondIsoSubgroupOfList secondIsoVaSet (by decide) (by decide)
private def secondIsoVB : Subgroup SecondIsoV4 := secondIsoSubgroupOfList secondIsoVbSet (by decide) (by decide)
private def secondIsoVC : Subgroup SecondIsoV4 := secondIsoSubgroupOfList secondIsoVcSet (by decide) (by decide)

private theorem secondIsoVFourConcrete :
    secondIsoVA ⊓ secondIsoVB = ⊥ ∧ secondIsoVA ⊓ secondIsoVC = ⊥ ∧ secondIsoVB ⊓ secondIsoVC = ⊥ ∧
    (secondIsoVA : Set SecondIsoV4) * (secondIsoVB : Set SecondIsoV4) = Set.univ ∧
    (secondIsoVA : Set SecondIsoV4) * (secondIsoVC : Set SecondIsoV4) = Set.univ ∧
    (secondIsoVB : Set SecondIsoV4) * (secondIsoVC : Set SecondIsoV4) = Set.univ := by
  have meet (S T : Finset SecondIsoV4) (H K : Subgroup SecondIsoV4)
      (hs : (H : Set SecondIsoV4) = S) (ht : (K : Set SecondIsoV4) = T)
      (he : S ∩ T = {1}) : H ⊓ K = ⊥ := by
    apply SetLike.coe_injective
    change (H : Set SecondIsoV4) ∩ K = {1}
    rw [hs,ht,← Finset.coe_inter,he,Finset.coe_singleton]
  have prod (S T : Finset SecondIsoV4) (H K : Subgroup SecondIsoV4)
      (hs : (H : Set SecondIsoV4) = S) (ht : (K : Set SecondIsoV4) = T)
      (full : S*T = Finset.univ) : (H : Set SecondIsoV4)*(K : Set SecondIsoV4)=Set.univ := by
    rw [hs,ht,← Finset.coe_mul,full,Finset.coe_univ]
  exact ⟨meet _ _ _ _ rfl rfl (by decide),meet _ _ _ _ rfl rfl (by decide),meet _ _ _ _ rfl rfl (by decide),
    prod secondIsoVaSet secondIsoVbSet secondIsoVA secondIsoVB rfl rfl (by decide),
    prod secondIsoVaSet secondIsoVcSet secondIsoVA secondIsoVC rfl rfl (by decide),
    prod secondIsoVbSet secondIsoVcSet secondIsoVB secondIsoVC rfl rfl (by decide)⟩

theorem secondIsoExercise16KleinFourFailsDistributivity :
    (((secondIsoVA ⊓ secondIsoVB : Subgroup SecondIsoV4) : Set SecondIsoV4)*(secondIsoVC : Set SecondIsoV4) =
      (secondIsoVC : Set SecondIsoV4)) ∧
    ((secondIsoVA : Set SecondIsoV4)*(secondIsoVC : Set SecondIsoV4)) ∩ ((secondIsoVB : Set SecondIsoV4)*(secondIsoVC : Set SecondIsoV4)) = Set.univ ∧
    (secondIsoVC : Set SecondIsoV4) ≠ Set.univ := by
  refine ⟨?_,?_,?_⟩
  · rw [secondIsoVFourConcrete.1,Subgroup.coe_bot,Set.singleton_one,one_mul]
  · rw [secondIsoVFourConcrete.2.2.2.2.1,secondIsoVFourConcrete.2.2.2.2.2,Set.inter_self]
  · intro h
    have mem : secondIsoVa ∈ (secondIsoVC : Set SecondIsoV4) := h.symm ▸ Set.mem_univ _
    exact (by decide : secondIsoVa ∉ secondIsoVcSet) mem

end

section

open Subgroup
open scoped Pointwise

theorem secondIsoExercise10FiniteSizeOnly {G : Type*} [Group G] [Finite G]
    (H H' N : Subgroup G) (products : (H : Set G)*(N : Set G) = (H' : Set G)*(N : Set G))
    (meets : H ⊓ N = H' ⊓ N) :
    Nat.card H = Nat.card H' := by
  have a := (Arche.Lessons.Cosets.SubgroupProducts.productCountByMultiplicationFibres H N).1
  have b := (Arche.Lessons.Cosets.SubgroupProducts.productCountByMultiplicationFibres H' N).1
  rw [products,meets] at a
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos (a.trans b.symm)

theorem secondIsoExercise10KleinFourWitness :
    secondIsoVA.Normal ∧ secondIsoVB ≠ secondIsoVC ∧
    secondIsoVB ⊓ secondIsoVA = ⊥ ∧ secondIsoVC ⊓ secondIsoVA = ⊥ ∧
    (secondIsoVB : Set SecondIsoV4) * (secondIsoVA : Set SecondIsoV4) = Set.univ ∧
    (secondIsoVC : Set SecondIsoV4) * (secondIsoVA : Set SecondIsoV4) = Set.univ ∧
    Nat.card secondIsoVB = Nat.card secondIsoVC := by
  refine ⟨inferInstance,?_ ,?_ ,?_ ,?_ ,?_ ,?_⟩
  · intro eq
    have mem : secondIsoVb ∈ secondIsoVB := (by decide : secondIsoVb ∈ secondIsoVbSet)
    have vc : secondIsoVb ∈ secondIsoVC := eq ▸ mem
    exact (by decide : secondIsoVb ∉ secondIsoVcSet) vc
  · rw [inf_comm]; exact secondIsoVFourConcrete.1
  · rw [inf_comm]; exact secondIsoVFourConcrete.2.1
  · rw [mul_comm]; exact secondIsoVFourConcrete.2.2.2.1
  · rw [mul_comm]; exact secondIsoVFourConcrete.2.2.2.2.1
  · exact (Nat.card_eq_finsetCard secondIsoVbSet).trans
      ((by decide : secondIsoVbSet.card = secondIsoVcSet.card).trans (Nat.card_eq_finsetCard secondIsoVcSet).symm)

theorem secondIsoExercise15KleinFourComplementsNotConjugate :
    secondIsoVB ⊓ secondIsoVA = ⊥ ∧ secondIsoVC ⊓ secondIsoVA = ⊥ ∧
    secondIsoVB ⊔ secondIsoVA = ⊤ ∧ secondIsoVC ⊔ secondIsoVA = ⊤ ∧
    ¬ ∃ g : SecondIsoV4, secondIsoVB.map (MulAut.conj g).toMonoidHom = secondIsoVC := by
  have x := secondIsoExercise10KleinFourWitness
  refine ⟨x.2.2.1,x.2.2.2.1,?_ ,?_ ,?_⟩
  · rw [sup_eq_closure_mul,x.2.2.2.2.1,Subgroup.closure_univ]
  · rw [sup_eq_closure_mul,x.2.2.2.2.2.1,Subgroup.closure_univ]
  · rintro ⟨g,e⟩
    have id : (MulAut.conj g).toMonoidHom = MonoidHom.id SecondIsoV4 :=
      MonoidHom.ext (fun y => by change g*y*g⁻¹=y; rw [mul_comm g y,mul_assoc,mul_inv_cancel,mul_one])
    rw [id,Subgroup.map_id] at e
    exact x.2.1 e

private abbrev SecondIsoEx15S3 := Equiv.Perm (Fin 3)
private def secondIsoEx15t : Fin 3 → SecondIsoEx15S3 := ![Equiv.swap 0 1,Equiv.swap 0 2,Equiv.swap 1 2]
private abbrev secondIsoEx15cycle : SecondIsoEx15S3 := Equiv.swap 0 2 * Equiv.swap 0 1
private abbrev secondIsoEx15A3 := alternatingGroup (Fin 3)
private def secondIsoEx15EvenSet : Finset SecondIsoEx15S3 := {1,secondIsoEx15cycle,secondIsoEx15cycle⁻¹}
private def secondIsoEx15TSet (i : Fin 3) : Finset SecondIsoEx15S3 := {1,secondIsoEx15t i}
private def secondIsoEx15T (i : Fin 3) : Subgroup SecondIsoEx15S3 :=
  secondIsoSubgroupOfList (secondIsoEx15TSet i)
    ((by decide : ∀ i, 1 ∈ secondIsoEx15TSet i) i)
    ((by decide : ∀ i, ∀ a ∈ secondIsoEx15TSet i, ∀ b ∈ secondIsoEx15TSet i,
      a*b⁻¹ ∈ secondIsoEx15TSet i) i)

private theorem secondIsoEx15EvenCarrier : (secondIsoEx15A3 : Set SecondIsoEx15S3) = secondIsoEx15EvenSet := by
  ext x
  change x.sign = 1 ↔ x ∈ secondIsoEx15EvenSet
  exact (by decide : ∀ x : SecondIsoEx15S3, x.sign=1 ↔ x ∈ secondIsoEx15EvenSet) x

theorem secondIsoExercise15S3ThreeComplements :
    (∀ i : Fin 3, secondIsoEx15T i ⊓ secondIsoEx15A3 = ⊥ ∧
      (secondIsoEx15T i : Set SecondIsoEx15S3) * (secondIsoEx15A3 : Set SecondIsoEx15S3) = Set.univ ∧
      Nat.card (secondIsoEx15T i) = 2) ∧ Nat.card secondIsoEx15A3 = 3 ∧
    Function.Injective secondIsoEx15T := by
  refine ⟨?_,?_,?_⟩
  · intro i
    have setEq : (secondIsoEx15T i : Set SecondIsoEx15S3) = secondIsoEx15TSet i := rfl
    refine ⟨?_,?_,(Nat.card_eq_finsetCard (secondIsoEx15TSet i)).trans ((by decide : ∀ i, (secondIsoEx15TSet i).card=2) i)⟩
    · apply SetLike.coe_injective
      change ((secondIsoEx15T i : Set SecondIsoEx15S3) ∩ secondIsoEx15A3) = {1}
      rw [setEq,secondIsoEx15EvenCarrier,← Finset.coe_inter,
        (by decide : ∀ i, secondIsoEx15TSet i ∩ secondIsoEx15EvenSet = {1}) i,Finset.coe_singleton]
    · have h := (by decide : ∀ i, secondIsoEx15TSet i * secondIsoEx15EvenSet = Finset.univ) i
      rw [setEq,secondIsoEx15EvenCarrier,← Finset.coe_mul,h,Finset.coe_univ]
  · exact (congrArg Set.ncard secondIsoEx15EvenCarrier).trans ((Set.ncard_coe_finset _).trans (by decide))
  · intro i j h
    have hSet : (secondIsoEx15TSet i : Set SecondIsoEx15S3) = secondIsoEx15TSet j :=
      congrArg (fun S : Subgroup SecondIsoEx15S3 => (S : Set SecondIsoEx15S3)) h
    exact (by decide : ∀ i j, secondIsoEx15TSet i = secondIsoEx15TSet j → i=j) i j (Finset.coe_injective hSet)

theorem secondIsoExercise15S3Conjugacy :
    (secondIsoEx15T 0).map (MulAut.conj secondIsoEx15cycle).toMonoidHom = secondIsoEx15T 2 ∧
    ∀ i j : Fin 3, ∃ g : SecondIsoEx15S3, (secondIsoEx15T i).map (MulAut.conj g).toMonoidHom = secondIsoEx15T j := by
  have lift (g : SecondIsoEx15S3) (i j : Fin 3)
      (e : (secondIsoEx15TSet i).image (MulAut.conj g) = secondIsoEx15TSet j) :
      (secondIsoEx15T i).map (MulAut.conj g).toMonoidHom = secondIsoEx15T j := by
    apply SetLike.coe_injective
    change (MulAut.conj g) '' (secondIsoEx15TSet i : Set SecondIsoEx15S3) = secondIsoEx15TSet j
    rw [← Finset.coe_image,e]
  refine ⟨lift _ _ _ (by decide),?_⟩
  intro i j
  obtain ⟨g,hg⟩ := (by decide : ∀ i j : Fin 3, ∃ g : SecondIsoEx15S3,
    (secondIsoEx15TSet i).image (MulAut.conj g) = secondIsoEx15TSet j) i j
  exact ⟨g,lift g i j hg⟩

end

section

open Subgroup

private theorem secondIso15WholeProductSelects {G : Type*} [Group G]
    (H N : Subgroup G) [N.Normal] (meet : H ⊓ N = ⊥) (all : H ⊔ N = ⊤) (h : H) :
    complementIsoOfWholeProduct H N meet all ((h.val : G) : G ⧸ N) = h := by
  let a : (H ⊔ N : Subgroup G) := ⟨h.val,Subgroup.mem_sup_left h.property⟩
  have e : complementIsoByRestriction H N meet
      (a : (H ⊔ N : Subgroup G) ⧸ N.subgroupOf (H ⊔ N)) = h :=
    complementIsoByRestriction_selects H N meet h
  unfold complementIsoOfWholeProduct
  rw [MulEquiv.trans_apply]
  conv_rhs => rw [← e]
  congr 1

theorem secondIsoExercise15ComplementIsomorphismFormula {G : Type*} [Group G]
    (N A B : Subgroup G) [N.Normal]
    (aMeet : A ⊓ N = ⊥) (bMeet : B ⊓ N = ⊥) (aAll : A ⊔ N = ⊤) (bAll : B ⊔ N = ⊤)
    (a : A) :
    (((complementsAreIsomorphic N A B aMeet bMeet aAll bAll a).val : G) : G ⧸ N) =
      ((a.val : G) : G ⧸ N) := by
  let eB := complementIsoOfWholeProduct B N bMeet bAll
  let eA := complementIsoOfWholeProduct A N aMeet aAll
  have same : ((a.val : G) : G ⧸ N) = eA.symm a :=
    (MulEquiv.eq_symm_apply eA).mpr (secondIso15WholeProductSelects A N aMeet aAll a)
  apply eB.injective
  rw [secondIso15WholeProductSelects B N bMeet bAll]
  change eB (eA.symm a) = eB ((a.val : G) : G ⧸ N)
  rw [← same]

theorem secondIsoExercise15ComplementIsomorphismSelectsRepresentative {G : Type*} [Group G]
    (N A B : Subgroup G) [N.Normal]
    (aMeet : A ⊓ N = ⊥) (bMeet : B ⊓ N = ⊥) (aAll : A ⊔ N = ⊤) (bAll : B ⊔ N = ⊤)
    (a : A) :
    ∃! b : B, ((b.val : G) : G ⧸ N) = ((a.val : G) : G ⧸ N) := by
  let q := ((a.val : G) : G ⧸ N)
  let b := complementsAreIsomorphic N A B aMeet bMeet aAll bAll a
  let eB := complementIsoOfWholeProduct B N bMeet bAll
  have eb : eB q = b := by
    change eB q = eB ((complementIsoOfWholeProduct A N aMeet aAll).symm a)
    have same : q = (complementIsoOfWholeProduct A N aMeet aAll).symm a :=
      (MulEquiv.eq_symm_apply _).mpr (secondIso15WholeProductSelects A N aMeet aAll a)
    rw [same]
  refine ⟨b,?_,?_⟩
  · apply eB.injective
    rw [secondIso15WholeProductSelects B N bMeet bAll,eb]
  · intro c hc
    change ((c.val : G) : G ⧸ N) = q at hc
    exact (secondIso15WholeProductSelects B N bMeet bAll c).symm.trans (congrArg eB hc |>.trans eb)

end

end Arche.Lessons.Homomorphisms.SecondIsomorphism
