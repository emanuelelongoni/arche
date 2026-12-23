import Mathlib
import Arche.Lessons.Foundations.GeneratedSubgroup
import Arche.Lessons.Homomorphisms.KernelsAndProjections
import Arche.Lessons.Homomorphisms.FirstIsomorphism

import Mathlib.Data.ZMod.QuotientGroup
import Arche.Lessons.Homomorphisms.SecondIsomorphism
import Arche.Lessons.Cosets.NormalSubgroups
import Arche.Lessons.Cosets.CentreAndCentralisers
import Arche.Lessons.Cosets.Lagrange
namespace Arche.Lessons.Homomorphisms.Correspondence

open Subgroup
open Arche.Lessons.Homomorphisms.KernelsAndProjections
open Arche.Lessons.Homomorphisms.FirstIsomorphism
open scoped Pointwise

abbrev SubgroupsAbove {G : Type*} [Group G] (N : Subgroup G) := Set.Ici N

section Lattice
variable {G : Type*} [Group G] {I : Type*}

-- subgroups-above.proof-intersect-and-generate
def intersectionAbove (N : Subgroup G) (H : I → SubgroupsAbove N) : SubgroupsAbove N :=
  ⟨⨅ i, (H i).val, show N ≤ ⨅ i, (H i).val from le_iInf (fun i => (H i).property)⟩

def generatedJoinAbove [Nonempty I] (N : Subgroup G) (H : I → SubgroupsAbove N) :
    SubgroupsAbove N :=
  ⟨closure (⋃ i, ((H i).val : Set G)), by
    obtain ⟨i⟩ := ‹Nonempty I›
    intro x hx
    exact subset_closure (Set.mem_iUnion.mpr ⟨i,(H i).property hx⟩)⟩

theorem intersectionAboveIsGreatestLowerBound (N : Subgroup G) (H : I → SubgroupsAbove N) :
    IsGLB (Set.range H) (intersectionAbove N H) := by
  constructor
  · rintro _ ⟨i,rfl⟩
    change (⨅ i, (H i).val) ≤ (H i).val
    exact iInf_le (fun i => (H i).val) i
  · intro K lower
    change K.val ≤ ⨅ i, (H i).val
    exact le_iInf (fun i => show K.val ≤ (H i).val from lower ⟨i,rfl⟩)

theorem generatedJoinAboveIsLeastUpperBound [Nonempty I] (N : Subgroup G)
    (H : I → SubgroupsAbove N) : IsLUB (Set.range H) (generatedJoinAbove N H) := by
  constructor
  · rintro _ ⟨i,rfl⟩ x hx
    exact subset_closure (Set.mem_iUnion.mpr ⟨i,hx⟩)
  · intro K upper
    change closure (⋃ i, ((H i).val : Set G)) ≤ K.val
    rw [closure_le]
    intro x hx
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
    exact upper ⟨i,rfl⟩ hi

theorem emptyFamilyBoundsAbove (N : Subgroup G) :
    IsLUB (∅ : Set (SubgroupsAbove N)) ⟨N,show N ≤ N from le_rfl⟩ ∧
    IsGLB (∅ : Set (SubgroupsAbove N)) ⟨⊤,show N ≤ (⊤ : Subgroup G) from le_top⟩ := by
  constructor
  · exact ⟨fun _ h => False.elim h,fun K _ => K.property⟩
  · exact ⟨fun _ h => False.elim h,fun _ _ => le_top⟩

end Lattice

section OrderBounds
variable {P Q : Type*} [PartialOrder P] [PartialOrder Q] (f : P ≃o Q)

-- order-iso-preserves-bounds.proof-bounds-both-ways
theorem upperBoundAcrossOrderIso (S : Set P) (u : P) :
    u ∈ upperBounds S ↔ f u ∈ upperBounds (f '' S) :=
  by
    constructor
    · intro h y hy
      obtain ⟨x,hx,rfl⟩ := hy
      exact f.monotone (h hx)
    · intro h x hx
      exact f.le_iff_le.mp (h (show f x ∈ f '' S from ⟨x,hx,rfl⟩))

private theorem leastUpperBoundAcrossForward (S : Set P) (u : P) (hu : IsLUB S u) :
    IsLUB (f '' S) (f u) := by
  refine ⟨(upperBoundAcrossOrderIso f S u).mp hu.1,?_⟩
  intro v hv
  obtain ⟨w,rfl⟩ := f.surjective v
  exact f.monotone (hu.2 ((upperBoundAcrossOrderIso f S w).mpr hv))

theorem leastUpperBoundAcrossOrderIso (S : Set P) (u : P) :
    IsLUB S u ↔ IsLUB (f '' S) (f u) := by
  refine ⟨leastUpperBoundAcrossForward f S u, fun h => ?_⟩
  have inv := leastUpperBoundAcrossForward f.symm (f '' S) (f u) h
  simpa [Set.image_image] using inv

theorem lowerBoundAcrossOrderIso (S : Set P) (u : P) :
    u ∈ lowerBounds S ↔ f u ∈ lowerBounds (f '' S) :=
  by
    constructor
    · intro h y hy
      obtain ⟨x,hx,rfl⟩ := hy
      exact f.monotone (h hx)
    · intro h x hx
      exact f.le_iff_le.mp (h (show f x ∈ f '' S from ⟨x,hx,rfl⟩))

private theorem greatestLowerBoundAcrossForward (S : Set P) (u : P) (hu : IsGLB S u) :
    IsGLB (f '' S) (f u) := by
  refine ⟨(lowerBoundAcrossOrderIso f S u).mp hu.1,?_⟩
  intro v hv
  obtain ⟨w,rfl⟩ := f.surjective v
  exact f.monotone (hu.2 ((lowerBoundAcrossOrderIso f S w).mpr hv))

theorem greatestLowerBoundAcrossOrderIso (S : Set P) (u : P) :
    IsGLB S u ↔ IsGLB (f '' S) (f u) := by
  refine ⟨greatestLowerBoundAcrossForward f S u,fun h => ?_⟩
  have inv := greatestLowerBoundAcrossForward f.symm (f '' S) (f u) h
  simpa [Set.image_image] using inv

end OrderBounds

section Surjections
variable {G Q : Type*} [Group G] [Group Q]

-- correspondence-for-surjections.proof-image-preimage-formulas
private theorem saturatedSubgroupPreimageImage (f : G →* Q) (A : Subgroup G) (h : f.ker ≤ A) :
    (A.map f).comap f = A := by
  apply SetLike.coe_injective
  exact ((subgroupPreimageContainmentCycle f A).2.1 h).symm

private theorem ontoSubgroupImagePreimage (f : G →* Q) (surj : Function.Surjective f)
    (B : Subgroup Q) : (B.comap f).map f = B := by
  apply SetLike.coe_injective
  change f '' (f ⁻¹' (B : Set Q)) = B
  rw [imagePreimageByElements,Set.range_eq_univ.mpr surj,Set.inter_univ]

def surjectionCorrespondenceByFormulas (f : G →* Q) (surj : Function.Surjective f) :
    SubgroupsAbove f.ker ≃o Subgroup Q where
  toFun A := A.val.map f
  invFun B := ⟨B.comap f,subgroupPreimageContainsKernel f B⟩
  left_inv A := Subtype.ext (saturatedSubgroupPreimageImage f A A.property)
  right_inv := ontoSubgroupImagePreimage f surj
  map_rel_iff' {A B} := by
    constructor
    · intro h
      change A.val.map f ≤ B.val.map f at h
      have preimage := comap_mono (f := f) h
      rw [saturatedSubgroupPreimageImage f A A.property,
        saturatedSubgroupPreimageImage f B B.property] at preimage
      exact preimage
    · intro h
      rintro _ ⟨a,ha,rfl⟩
      exact ⟨a,h ha,rfl⟩

theorem membershipRecoveredFromImage (f : G →* Q) (A : Subgroup G) (h : f.ker ≤ A) (x : G) :
    x ∈ A ↔ f x ∈ A.map f := by
  change x ∈ A ↔ x ∈ (A.map f).comap f
  rw [saturatedSubgroupPreimageImage f A h]

def quotientCorrespondenceByTransportedProjection (N : Subgroup G) [N.Normal] :
    SubgroupsAbove N ≃o Subgroup (G ⧸ N) := by
  let π := canonicalProjection N
  have ker : π.ker = N := canonicalProjection_kernel N
  let sameDomain : SubgroupsAbove N ≃o SubgroupsAbove π.ker :=
    { toFun := fun A => ⟨A.val,show π.ker ≤ A.val from by rw [ker]; exact A.property⟩
      invFun := fun A => ⟨A.val,show N ≤ A.val from (le_of_eq ker.symm).trans A.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  exact sameDomain.trans (surjectionCorrespondenceByFormulas π (canonicalProjection_surjective N))

end Surjections

section

open Subgroup
open Arche.Lessons.Homomorphisms.KernelsAndProjections
open Arche.Lessons.Homomorphisms.FirstIsomorphism

section Third
variable {G : Type*} [Group G]

-- third-isomorphism.proof-induced-map
def inducedBetweenNestedQuotients (N M : Subgroup G) [N.Normal] [M.Normal] (h : N ≤ M) :
    G ⧸ N →* G ⧸ M :=
  universalInduced N (canonicalProjection M) (by rwa [canonicalProjection_kernel])

private theorem inducedBetweenNestedQuotients_surjective (N M : Subgroup G) [N.Normal] [M.Normal]
    (h : N ≤ M) :
    Function.Surjective (inducedBetweenNestedQuotients N M h) := by
  intro t
  obtain ⟨x,rfl⟩ := canonicalProjection_surjective M t
  exact ⟨canonicalProjection N x,rfl⟩

private theorem inducedBetweenNestedQuotients_kernel (N M : Subgroup G) [N.Normal] [M.Normal]
    (h : N ≤ M) :
    (inducedBetweenNestedQuotients N M h).ker = M.map (canonicalProjection N) := by
  unfold inducedBetweenNestedQuotients
  rw [universalInducedKernel,canonicalProjection_kernel]

theorem imageNormalByInducedKernel (N M : Subgroup G) [N.Normal] [M.Normal] (h : N ≤ M) :
    (M.map (canonicalProjection N)).Normal := by
  rw [← inducedBetweenNestedQuotients_kernel N M h]
  exact kernelNormalByConjugation (inducedBetweenNestedQuotients N M h)

noncomputable def thirdIsoByInducedMap (N M : Subgroup G) [N.Normal] [M.Normal] (h : N ≤ M) :
    let _ := imageNormalByInducedKernel N M h
    ((G ⧸ N) ⧸ M.map (canonicalProjection N)) ≃* G ⧸ M := by
  intro normalImage
  exact (QuotientGroup.quotientMulEquivOfEq (inducedBetweenNestedQuotients_kernel N M h).symm).trans
    (firstIsoOntoTarget (inducedBetweenNestedQuotients N M h)
      (inducedBetweenNestedQuotients_surjective N M h))

theorem thirdIsoByInducedMap_apply (N M : Subgroup G) [N.Normal] [M.Normal] (h : N ≤ M) (a : G) :
    let _ := imageNormalByInducedKernel N M h
    thirdIsoByInducedMap N M h ((a : G ⧸ N) : (G ⧸ N) ⧸ M.map (canonicalProjection N)) =
      (a : G ⧸ M) := by
  intro normalImage
  simp only [thirdIsoByInducedMap,MulEquiv.trans_apply,QuotientGroup.quotientMulEquivOfEq_mk]
  rfl

theorem thirdIsoIndexByInducedMap (N M : Subgroup G) [N.Normal] [M.Normal] (h : N ≤ M) :
    Cardinal.mk ((G ⧸ N) ⧸ M.map (canonicalProjection N)) = Cardinal.mk (G ⧸ M) := by
  let := imageNormalByInducedKernel N M h
  exact Cardinal.mk_congr (thirdIsoByInducedMap N M h).toEquiv

-- third-isomorphism.proof-compose-projections
theorem imageNormalBySurjection (N M : Subgroup G) [N.Normal] [M.Normal] :
    (M.map (canonicalProjection N)).Normal :=
  normalImageUnderSurjection (canonicalProjection N) M inferInstance (canonicalProjection_surjective N)

private local instance canonicalImageNormal (N M : Subgroup G) [N.Normal] [M.Normal] :
    (M.map (canonicalProjection N)).Normal := imageNormalBySurjection N M

private def successiveProjections (N M : Subgroup G) [N.Normal] [M.Normal] :
    let _ := imageNormalBySurjection N M
    G →* (G ⧸ N) ⧸ M.map (canonicalProjection N) := by
  intro normalImage
  exact (canonicalProjection (M.map (canonicalProjection N))).comp (canonicalProjection N)

private theorem successiveProjections_kernel (N M : Subgroup G) [N.Normal] [M.Normal] (h : N ≤ M) :
    (successiveProjections N M).ker = M := by
  let _ := imageNormalBySurjection N M
  ext x
  change canonicalProjection (M.map (canonicalProjection N)) (canonicalProjection N x) = 1 ↔ x ∈ M
  change canonicalProjection N x ∈ (canonicalProjection (M.map (canonicalProjection N))).ker ↔ x ∈ M
  rw [canonicalProjection_kernel]
  constructor
  · rintro ⟨m,hm,eq⟩
    change (m : G ⧸ N) = x at eq
    have d := QuotientGroup.eq.mp eq
    have same : x = m*(m⁻¹*x) := (mul_inv_cancel_left _ _).symm
    rw [same]
    exact M.mul_mem hm (h d)
  · intro hm
    exact ⟨x,hm,rfl⟩

noncomputable def thirdIsoByComposition (N M : Subgroup G) [N.Normal] [M.Normal] (h : N ≤ M) :
    let _ := imageNormalBySurjection N M
    G ⧸ M ≃* ((G ⧸ N) ⧸ M.map (canonicalProjection N)) := by
  intro normalImage
  exact (QuotientGroup.quotientMulEquivOfEq (successiveProjections_kernel N M h).symm).trans
    (firstIsoOntoTarget (successiveProjections N M)
      ((canonicalProjection_surjective _).comp (canonicalProjection_surjective N)))

theorem thirdIsoByComposition_apply (N M : Subgroup G) [N.Normal] [M.Normal] (h : N ≤ M) (a : G) :
    thirdIsoByComposition N M h (a : G ⧸ M) =
      ((a : G ⧸ N) : (G ⧸ N) ⧸ M.map (canonicalProjection N)) := by
  simp only [thirdIsoByComposition,MulEquiv.trans_apply,QuotientGroup.quotientMulEquivOfEq_mk]
  rfl

theorem twoThirdIsoProofsAreInverse (N M : Subgroup G) [N.Normal] [M.Normal] (h : N ≤ M) :
    (thirdIsoByInducedMap N M h).symm = thirdIsoByComposition N M h := by
  apply MulEquiv.ext
  intro x
  obtain ⟨a,rfl⟩ := canonicalProjection_surjective M x
  change (thirdIsoByInducedMap N M h).symm (a : G ⧸ M) = thirdIsoByComposition N M h (a : G ⧸ M)
  rw [thirdIsoByComposition_apply]
  apply (thirdIsoByInducedMap N M h).injective
  rw [MulEquiv.apply_symm_apply,thirdIsoByInducedMap_apply]

-- The relative form uses the nested normal pair inside L.
noncomputable def relativeThirdIso (N K L : Subgroup G) [N.Normal]
    (h : N ≤ K) (_ : K ≤ L) [hn : (K.subgroupOf L).Normal] :
    let _ := imageNormalByInducedKernel (N.subgroupOf L) (K.subgroupOf L) (subgroupOf_mono L h)
    ((L ⧸ N.subgroupOf L) ⧸ (K.subgroupOf L).map (canonicalProjection (N.subgroupOf L))) ≃*
      L ⧸ K.subgroupOf L :=
  thirdIsoByInducedMap (N.subgroupOf L) (K.subgroupOf L) (subgroupOf_mono L h)

end Third

end

section

section Relative
universe u v
variable {G : Type u} {Q : Type v} [Group G] [Group Q]

private abbrev imageWithinImage (f : G →* Q) (H K : Subgroup G) :=
  (H.map f).subgroupOf (K.map f)

private theorem imageOfRestrictedHom (f : G →* Q) (H K : Subgroup G) (inc : H ≤ K) :
    (H.subgroupOf K).map (f.subgroupMap K) = imageWithinImage f H K := by
  ext x
  constructor
  · rintro ⟨k,hk,rfl⟩
    exact ⟨k,hk,rfl⟩
  · rintro ⟨h,hh,eq⟩
    exact ⟨⟨h,inc hh⟩,hh,Subtype.ext eq⟩

private theorem relativeImageMembership (f : G →* Q) (H K : Subgroup G) (h : f.ker ≤ H)
    (k : K) :
    k ∈ H.subgroupOf K ↔ f.subgroupMap K k ∈ imageWithinImage f H K :=
  membershipRecoveredFromImage f H h k

-- correspondence-for-surjections.proof-image-preimage-formulas, matching cosets
noncomputable def correspondingRelativeCosets (f : G →* Q) (H K : Subgroup G) (h : f.ker ≤ H) :
    K ⧸ H.subgroupOf K ≃ (K.map f) ⧸ imageWithinImage f H K := by
  let g := f.subgroupMap K
  have E {a b : K} : (a : K ⧸ H.subgroupOf K) = b ↔
      (g a : (K.map f) ⧸ imageWithinImage f H K) = g b := by
    rw [QuotientGroup.eq,QuotientGroup.eq,← map_inv,← map_mul]
    exact relativeImageMembership f H K h _
  let F : K ⧸ H.subgroupOf K → (K.map f) ⧸ imageWithinImage f H K :=
    Quotient.lift (fun a => (g a : (K.map f) ⧸ imageWithinImage f H K))
      (fun _ _ h => E.mp (Quotient.sound h))
  exact Equiv.ofBijective F
    ⟨fun x y => Quotient.inductionOn₂ x y (fun _ _ h => E.mpr h),
      fun z => Quotient.inductionOn z fun x => by
        obtain ⟨a,rfl⟩ := f.subgroupMap_surjective K x
        exact ⟨a,rfl⟩⟩

theorem correspondingRelativeCosets_apply (f : G →* Q) (H K : Subgroup G) (h : f.ker ≤ H) (k : K) :
    correspondingRelativeCosets f H K h k =
      (f.subgroupMap K k : (K.map f) ⧸ imageWithinImage f H K) := rfl

theorem relativeIndexPreservedByCorrespondence (f : G →* Q) (H K : Subgroup G)
    (h : f.ker ≤ H) :
    H.relIndex K = (H.map f).relIndex (K.map f) :=
  Nat.card_congr (correspondingRelativeCosets f H K h)

theorem relativeCardinalIndexPreservedByCorrespondence (f : G →* Q) (H K : Subgroup G)
    (h : f.ker ≤ H) :
    Cardinal.lift.{v} (Cardinal.mk (K ⧸ H.subgroupOf K)) =
      Cardinal.lift.{u} (Cardinal.mk ((K.map f) ⧸ imageWithinImage f H K)) :=
  Cardinal.lift_mk_eq'.mpr ⟨correspondingRelativeCosets f H K h⟩

theorem relativeNormalityPreservedByCorrespondence (f : G →* Q) (H K : Subgroup G)
    (inc : H ≤ K) (h : f.ker ≤ H) : (H.subgroupOf K).Normal ↔ (imageWithinImage f H K).Normal := by
  let g := f.subgroupMap K
  constructor
  · intro hn
    rw [← imageOfRestrictedHom f H K inc]
    exact normalImageUnderSurjection g (H.subgroupOf K) hn (f.subgroupMap_surjective K)
  · intro hn
    have eq : subgroupPreimageByTest g (imageWithinImage f H K) = H.subgroupOf K :=
      Subgroup.ext (fun x => (relativeImageMembership f H K h x).symm)
    rw [← eq]
    exact preimageNormalByConjugation g (imageWithinImage f H K) hn

noncomputable def relativeQuotientByCorrespondence (f : G →* Q) (H K : Subgroup G)
    (inc : H ≤ K) (h : f.ker ≤ H) [normal : (H.subgroupOf K).Normal] :
    let _ := (relativeNormalityPreservedByCorrespondence f H K inc h).mp normal
    K ⧸ H.subgroupOf K ≃* (K.map f) ⧸ imageWithinImage f H K := by
  intro imageNormal
  let g := f.subgroupMap K
  let π := canonicalProjection (imageWithinImage f H K)
  let c := π.comp g
  have ker : c.ker = H.subgroupOf K := by
    ext x
    change g x ∈ π.ker ↔ x ∈ H.subgroupOf K
    rw [canonicalProjection_kernel]
    exact (relativeImageMembership f H K h x).symm
  exact (QuotientGroup.quotientMulEquivOfEq ker.symm).trans
    (firstIsoOntoTarget c ((canonicalProjection_surjective _).comp (f.subgroupMap_surjective K)))

theorem relativeQuotientByCorrespondence_apply (f : G →* Q) (H K : Subgroup G)
    (inc : H ≤ K) (h : f.ker ≤ H) [normal : (H.subgroupOf K).Normal] (k : K) :
    relativeQuotientByCorrespondence f H K inc h (k : K ⧸ H.subgroupOf K) =
      (f.subgroupMap K k : (K.map f) ⧸ imageWithinImage f H K) := by
  simp only [relativeQuotientByCorrespondence,MulEquiv.trans_apply,QuotientGroup.quotientMulEquivOfEq_mk]
  rfl

theorem orderOfImageIsRelativeIndex (f : G →* Q) (H : Subgroup G) :
    Nat.card (H.map f) = f.ker.relIndex H := by
  let g := f.subgroupMap H
  have ker : g.ker = f.ker.subgroupOf H := by
    ext x
    change g x = 1 ↔ f x ∈ (⊥ : Subgroup Q)
    constructor
    · intro e
      exact Subgroup.mem_bot.mpr (congrArg Subtype.val e)
    · intro e
      exact Subtype.ext (Subgroup.mem_bot.mp e)
  have size := Nat.card_congr (firstIsoOntoTarget g (f.subgroupMap_surjective H)).toEquiv
  change Nat.card (H ⧸ g.ker) = Nat.card (H.map f) at size
  rw [ker] at size
  exact size.symm

end Relative

end

section

section ExplicitCosets

variable {G : Type*} [Group G]

-- correspondence.proof-union-of-cosets
def unionOfCosets (N : Subgroup G) (S : Set (G ⧸ N)) : Set G :=
  ⋃ a : {x : G // (x : G ⧸ N) ∈ S}, (a : G) • (N : Set G)

theorem unionOfCosetsMembership (N : Subgroup G) (S : Set (G ⧸ N)) (x : G) :
    x ∈ unionOfCosets N S ↔ (x : G ⧸ N) ∈ S := by
  constructor
  · intro hx
    obtain ⟨a,ha⟩ := Set.mem_iUnion.mp hx
    have same : ((a : G) : G ⧸ N) = x :=
      QuotientGroup.eq.mpr ((mem_leftCoset_iff a.val).mp ha)
    exact same ▸ a.property
  · intro hx
    exact Set.mem_iUnion.mpr ⟨⟨x,hx⟩,⟨1,N.one_mem,mul_one _⟩⟩

def quotientSubgroupByCosets (N H : Subgroup G) [N.Normal] : Subgroup (G ⧸ N) where
  carrier := {t | ∃ h : H, canonicalProjection N (h : G) = t}
  one_mem' := ⟨1,map_one (canonicalProjection N)⟩
  mul_mem' := by
    rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
    exact ⟨a*b,map_mul (canonicalProjection N) (a : G) (b : G)⟩
  inv_mem' := by
    rintro _ ⟨a,rfl⟩
    exact ⟨a⁻¹,map_inv (canonicalProjection N) (a : G)⟩

theorem subgroupAboveIsUnionOfItsCosets (N H : Subgroup G) [N.Normal] (above : N ≤ H) :
    unionOfCosets N (quotientSubgroupByCosets N H) = H := by
  ext x
  rw [unionOfCosetsMembership]
  constructor
  · rintro ⟨a,e⟩
    have mem : (a : G)⁻¹*x ∈ N := QuotientGroup.eq.mp e
    have xx : x = (a : G)*((a : G)⁻¹*x) := (mul_inv_cancel_left _ _).symm
    rw [xx]
    exact H.mul_mem a.property (above mem)
  · intro hx
    exact ⟨⟨x,hx⟩,rfl⟩

private theorem cosetMembershipIff (N H : Subgroup G) [N.Normal] (above : N ≤ H) (x : G) :
    (x : G ⧸ N) ∈ quotientSubgroupByCosets N H ↔ x ∈ H := by
  change (x : G ⧸ N) ∈ (quotientSubgroupByCosets N H : Set (G ⧸ N)) ↔ x ∈ (H : Set G)
  rw [← unionOfCosetsMembership,subgroupAboveIsUnionOfItsCosets N H above]

def subgroupFromUnion (N : Subgroup G) [N.Normal] (S : Subgroup (G ⧸ N)) : Subgroup G where
  carrier := unionOfCosets N S
  one_mem' := (unionOfCosetsMembership N S 1).mpr S.one_mem
  mul_mem' {x y} hx hy := by
    apply (unionOfCosetsMembership N S (x*y)).mpr
    exact S.mul_mem ((unionOfCosetsMembership N S x).mp hx) ((unionOfCosetsMembership N S y).mp hy)
  inv_mem' {x} hx := by
    apply (unionOfCosetsMembership N S x⁻¹).mpr
    exact S.inv_mem ((unionOfCosetsMembership N S x).mp hx)

theorem subgroupFromUnionContainsKernel (N : Subgroup G) [N.Normal] (S : Subgroup (G ⧸ N)) :
    N ≤ subgroupFromUnion N S := by
  intro n hn
  apply (unionOfCosetsMembership N S n).mpr
  have eq : canonicalProjection N n = 1 := by
    change n ∈ (canonicalProjection N).ker
    rwa [canonicalProjection_kernel]
  change canonicalProjection N n ∈ S
  rw [eq]
  exact S.one_mem

theorem quotientOfSubgroupFromUnion (N : Subgroup G) [N.Normal] (S : Subgroup (G ⧸ N)) :
    quotientSubgroupByCosets N (subgroupFromUnion N S) = S := by
  ext q
  constructor
  · rintro ⟨a,rfl⟩
    exact (unionOfCosetsMembership N S a).mp a.property
  · intro h
    obtain ⟨a,rfl⟩ := canonicalProjection_surjective N q
    exact ⟨⟨a,(unionOfCosetsMembership N S a).mpr h⟩,rfl⟩

def quotientCorrespondenceByUnion (N : Subgroup G) [N.Normal] :
    SubgroupsAbove N ≃o Subgroup (G ⧸ N) where
  toFun H := quotientSubgroupByCosets N H.val
  invFun S := ⟨subgroupFromUnion N S,subgroupFromUnionContainsKernel N S⟩
  left_inv H := Subtype.ext (SetLike.coe_injective (subgroupAboveIsUnionOfItsCosets N H.val H.property))
  right_inv := quotientOfSubgroupFromUnion N
  map_rel_iff' {A B} := by
    change quotientSubgroupByCosets N A.val ≤ quotientSubgroupByCosets N B.val ↔ A.val ≤ B.val
    constructor
    · intro incl x hx
      exact (cosetMembershipIff N B.val B.property x).mp (incl ⟨⟨x,hx⟩,rfl⟩)
    · intro incl
      rintro _ ⟨a,rfl⟩
      exact ⟨⟨a,incl a.property⟩,rfl⟩

theorem quotientIntersectionByCosetMembership {I : Type*} (N : Subgroup G) [N.Normal]
    (H : I → SubgroupsAbove N) :
    quotientSubgroupByCosets N (⨅ i,(H i).val) =
      ⨅ i, quotientSubgroupByCosets N (H i).val := by
  ext q
  obtain ⟨x,rfl⟩ := canonicalProjection_surjective N q
  have above : N ≤ ⨅ i,(H i).val := le_iInf (fun i => (H i).property)
  change (x : G ⧸ N) ∈ quotientSubgroupByCosets N (⨅ i,(H i).val) ↔ _
  rw [cosetMembershipIff N _ above]
  simp only [Subgroup.mem_iInf]
  exact forall_congr' (fun i => (cosetMembershipIff N (H i).val (H i).property x).symm)

private def wordLetter {X : Set G} (l : X × Bool) : G :=
  if l.2 then (l.1 : G)⁻¹ else l.1

theorem imageOfClosureByEvaluatingWords {T : Type*} [Group T] (f : G →* T) (X : Set G) :
    (closure X).map f = closure (f '' X) := by
  apply le_antisymm
  · rintro y ⟨x,hx,rfl⟩
    change x ∈ (closure X : Set G) at hx
    rw [Arche.Lessons.Foundations.GeneratedSubgroup.closureIsWords] at hx
    obtain ⟨w,hw⟩ := hx
    change (w.map wordLetter).prod = x at hw
    subst x
    induction w with
    | nil => rw [List.map_nil,List.prod_nil,map_one]; exact (closure (f '' X)).one_mem
    | cons l w ih =>
      rw [List.map_cons,List.prod_cons,map_mul]
      apply (closure (f '' X)).mul_mem _ ih
      obtain ⟨a,b⟩ := l
      cases b
      · exact subset_closure ⟨a,a.property,rfl⟩
      · change f ((a : G)⁻¹) ∈ closure (f '' X)
        rw [map_inv]
        exact (closure (f '' X)).inv_mem (subset_closure ⟨a,a.property,rfl⟩)
  · rw [closure_le]
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨x,subset_closure hx,rfl⟩

theorem quotientJoinByWordEvaluation {I : Type*} (N : Subgroup G) [N.Normal]
    (H : I → SubgroupsAbove N) :
    quotientSubgroupByCosets N (closure (⋃ i, ((H i).val : Set G))) =
      closure (⋃ i, (quotientSubgroupByCosets N (H i).val : Set (G ⧸ N))) := by
  let f := canonicalProjection N
  have eq : f '' (⋃ i, ((H i).val : Set G)) =
      ⋃ i, (quotientSubgroupByCosets N (H i).val : Set (G ⧸ N)) := by
    ext x
    rw [imageUnionByElements,Set.mem_iUnion,Set.mem_iUnion]
    exact exists_congr (fun i =>
      ⟨fun ⟨y,hy,e⟩ => ⟨⟨y,hy⟩,e⟩,fun ⟨y,e⟩ => ⟨y,y.property,e⟩⟩)
  have mapAsCosets (A : Subgroup G) : quotientSubgroupByCosets N A = A.map f := by
    ext x
    exact ⟨fun ⟨a,e⟩ => ⟨a,a.property,e⟩, fun ⟨a,ha,e⟩ => ⟨⟨a,ha⟩,e⟩⟩
  rw [mapAsCosets,imageOfClosureByEvaluatingWords,eq]

-- correspondence-for-surjections.proof-transport-from-the-quotient
noncomputable def surjectionCorrespondenceByFirstIso {Q : Type*} [Group Q] (f : G →* Q)
    (surj : Function.Surjective f) : SubgroupsAbove f.ker ≃o Subgroup Q :=
  (quotientCorrespondenceByUnion f.ker).trans (firstIsoOntoTarget f surj).mapSubgroup

theorem surjectionCorrespondenceByFirstIso_agrees {Q : Type*} [Group Q] (f : G →* Q)
    (surj : Function.Surjective f) (A : SubgroupsAbove f.ker) :
    surjectionCorrespondenceByFirstIso f surj A = A.val.map f := by
  ext q
  constructor
  · rintro ⟨_,⟨a,rfl⟩,e⟩
    exact ⟨a,a.property,e⟩
  · rintro ⟨a,ha,rfl⟩
    exact ⟨(a : G ⧸ f.ker),⟨⟨a,ha⟩,rfl⟩,rfl⟩

end ExplicitCosets

end

section

section LatticeConsequences
variable {G Q I : Type*} [Group G] [Group Q]

private theorem imageOfRangeIsRangeOfComposite {α β ι : Type*}
    (f : α → β) (g : ι → α) : f '' Set.range g = Set.range (fun i => f (g i)) := by
  ext y
  exact ⟨fun ⟨_,⟨i,rfl⟩,eq⟩ => ⟨i,eq⟩,fun ⟨i,eq⟩ => ⟨g i,⟨i,rfl⟩,eq⟩⟩

theorem subgroupOrderIsoCarriesMeet (N : Subgroup G) (f : SubgroupsAbove N ≃o Subgroup Q)
    (F : I → SubgroupsAbove N) :
    f (intersectionAbove N F) = ⨅ i, f (F i) := by
  have h := (greatestLowerBoundAcrossOrderIso f (Set.range F) (intersectionAbove N F)).mp
    (intersectionAboveIsGreatestLowerBound N F)
  rw [imageOfRangeIsRangeOfComposite] at h
  exact IsGLB.unique h (isGLB_iInf (f := fun i => f (F i)))

theorem subgroupOrderIsoCarriesJoin [Nonempty I] (N : Subgroup G)
    (f : SubgroupsAbove N ≃o Subgroup Q) (F : I → SubgroupsAbove N) :
    f (generatedJoinAbove N F) = closure (⋃ i, (f (F i) : Set Q)) := by
  have h := (leastUpperBoundAcrossOrderIso f (Set.range F) (generatedJoinAbove N F)).mp
    (generatedJoinAboveIsLeastUpperBound N F)
  rw [imageOfRangeIsRangeOfComposite] at h
  rw [← Subgroup.iSup_eq_closure]
  exact IsLUB.unique h (isLUB_iSup (f := fun i => f (F i)))

theorem subgroupOrderIsoCarriesEndpoints (N : Subgroup G) (f : SubgroupsAbove N ≃o Subgroup Q) :
    f ⟨N, show N ≤ N from le_rfl⟩ = ⊥ ∧ f ⟨⊤, show N ≤ ⊤ from le_top⟩ = ⊤ := by
  have h₁ := (leastUpperBoundAcrossOrderIso f _ _).mp (emptyFamilyBoundsAbove N).1
  have h₂ := (greatestLowerBoundAcrossOrderIso f _ _).mp (emptyFamilyBoundsAbove N).2
  rw [Set.image_empty] at h₁ h₂
  exact ⟨IsLUB.unique h₁ isLUB_empty, IsGLB.unique h₂ isGLB_empty⟩

theorem subgroupOrderIsoPreservesProperSubgroups (N : Subgroup G) (f : SubgroupsAbove N ≃o Subgroup Q)
    (H K : SubgroupsAbove N) : H < K ↔ f H < f K := by
  rw [lt_iff_le_and_ne, lt_iff_le_and_ne]
  exact and_congr f.le_iff_le.symm (not_congr f.injective.eq_iff.symm)

end LatticeConsequences

end

section

section SurjectionTransport

variable {G Q : Type*} [Group G] [Group Q]

private theorem isoFromProjectionFactorization (f : G →* Q) (onto : Function.Surjective f) :
    (firstIsoOntoTarget f onto).toMonoidHom.comp (canonicalProjection f.ker) = f :=
  MonoidHom.ext (fun _ => rfl)

private theorem imageThroughFirstIso (f : G →* Q) (onto : Function.Surjective f) (H : Subgroup G) :
    (H.map (canonicalProjection f.ker)).map (firstIsoOntoTarget f onto).toMonoidHom = H.map f := by
  rw [Subgroup.map_map,isoFromProjectionFactorization f onto]

noncomputable def restrictionOfFirstIsoToSubgroupImage (f : G →* Q) (onto : Function.Surjective f)
    (K : Subgroup G) : K.map (canonicalProjection f.ker) ≃* K.map f :=
  ((firstIsoOntoTarget f onto).subgroupMap (K.map (canonicalProjection f.ker))).trans
    (MulEquiv.subgroupCongr (imageThroughFirstIso f onto K))

private theorem firstIsoRestrictedCarriesRelativeSubgroup (f : G →* Q) (onto : Function.Surjective f)
    (H K : Subgroup G) :
    (imageWithinImage (canonicalProjection f.ker) H K).map
      (restrictionOfFirstIsoToSubgroupImage f onto K).toMonoidHom = imageWithinImage f H K := by
  let e := restrictionOfFirstIsoToSubgroupImage f onto K
  have act (x : K.map (canonicalProjection f.ker)) :
      (e x : Q) = firstIsoOntoTarget f onto (x : G ⧸ f.ker) := rfl
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    change (e x : Q) ∈ H.map f
    rw [act]
    change (x : G ⧸ f.ker) ∈ H.map (canonicalProjection f.ker) at hx
    obtain ⟨a,ha,eq⟩ := hx
    exact ⟨a,ha,congrArg (firstIsoOntoTarget f onto) eq⟩
  · rintro ⟨a,ha,eq⟩
    refine ⟨e.symm y,?_ ,e.apply_symm_apply y⟩
    change (e.symm y : G ⧸ f.ker) ∈ H.map (canonicalProjection f.ker)
    refine ⟨a,ha,?_⟩
    apply (firstIsoOntoTarget f onto).injective
    rw [← act,e.apply_symm_apply]
    exact eq

theorem relativeIndexByTransportFromQuotient (f : G →* Q) (onto : Function.Surjective f)
    (H K : Subgroup G) (h : f.ker ≤ H) :
    H.relIndex K = (H.map f).relIndex (K.map f) := by
  let π := canonicalProjection f.ker
  have hk : π.ker ≤ H := by change (canonicalProjection f.ker).ker ≤ H; rwa [canonicalProjection_kernel]
  rw [relativeIndexPreservedByCorrespondence π H K hk]
  change (imageWithinImage π H K).index = (imageWithinImage f H K).index
  have eq := Arche.Lessons.Homomorphisms.Isomorphisms.transportIndex
    (restrictionOfFirstIsoToSubgroupImage f onto K) (imageWithinImage π H K)
  rw [firstIsoRestrictedCarriesRelativeSubgroup f onto H K] at eq
  exact eq.symm

theorem relativeNormalityByTransportFromQuotient (f : G →* Q) (onto : Function.Surjective f)
    (H K : Subgroup G) (inc : H ≤ K) (h : f.ker ≤ H) :
    (H.subgroupOf K).Normal ↔ (imageWithinImage f H K).Normal := by
  let π := canonicalProjection f.ker
  have hk : π.ker ≤ H := by change (canonicalProjection f.ker).ker ≤ H; rwa [canonicalProjection_kernel]
  refine (relativeNormalityPreservedByCorrespondence π H K inc hk).trans ?_
  have eq := Arche.Lessons.Homomorphisms.Isomorphisms.transportNormal
    (restrictionOfFirstIsoToSubgroupImage f onto K) (imageWithinImage π H K)
  rw [firstIsoRestrictedCarriesRelativeSubgroup f onto H K] at eq
  exact eq

private theorem mapNormalOfSurjection (f : G →* Q) (onto : Function.Surjective f)
    (M : Subgroup G) [M.Normal] : (M.map f).Normal :=
  normalImageUnderSurjection f M inferInstance onto

-- The composition proof still works with a general surjection in the first position.
noncomputable def quotientByImageOfNormal (f : G →* Q) (onto : Function.Surjective f)
    (M : Subgroup G) [M.Normal] (contains : f.ker ≤ M) :
    let _ := mapNormalOfSurjection f onto M
    G ⧸ M ≃* Q ⧸ M.map f := by
  intro imageNormal
  let π := canonicalProjection (M.map f)
  let c := π.comp f
  have cKer : c.ker = M := by
    ext x
    change f x ∈ π.ker ↔ x ∈ M
    rw [canonicalProjection_kernel]
    exact (membershipRecoveredFromImage f M contains x).symm
  exact (QuotientGroup.quotientMulEquivOfEq cKer.symm).trans
    (firstIsoOntoTarget c ((canonicalProjection_surjective _).comp onto))

end SurjectionTransport

end

section

-- correspondence.proof-union-of-cosets, part 5
theorem quotientRelativeNormalityByConjugation {G : Type*} [Group G]
    (N H K : Subgroup G) [N.Normal] (above : N ≤ H) :
    (H.subgroupOf K).Normal ↔ (imageWithinImage (QuotientGroup.mk' N) H K).Normal := by
  let q := QuotientGroup.mk' N
  let π := q.subgroupMap K
  have saturated (x : K) : x ∈ H.subgroupOf K ↔ π x ∈ imageWithinImage q H K :=
    relativeImageMembership q H K (by rwa [QuotientGroup.ker_mk']) x
  have conjugation (k h : K) : π (k*h*k⁻¹) = π k * π h * (π k)⁻¹ := by
    rw [map_mul,map_mul,map_inv]
  constructor
  · intro hn
    constructor
    intro y hy z
    obtain ⟨h,rfl⟩ := q.subgroupMap_surjective K y
    obtain ⟨k,rfl⟩ := q.subgroupMap_surjective K z
    rw [← conjugation]
    exact (saturated _).mp (hn.conj_mem h ((saturated h).mpr hy) k)
  · intro hn
    constructor
    intro h hh k
    apply (saturated _).mpr
    rw [conjugation]
    exact hn.conj_mem (π h) ((saturated h).mp hh) (π k)

end

section

open Subgroup

theorem finiteRelativeIndexIsRatio {G : Type*} [Group G] [Finite G] (H K : Subgroup G)
    (inc : H ≤ K) : H.relIndex K = Nat.card K / Nat.card H := by
  change (H.subgroupOf K).index = _
  rw [Subgroup.index_eq_card_div, Nat.card_congr (Subgroup.subgroupOfEquivOfLe inc).toEquiv]

theorem finiteQuotientIndexCancelsNormalBottom {G : Type*} [Group G] [Finite G]
    (N H K : Subgroup G) [N.Normal] (above : N ≤ H) (inc : H ≤ K) :
    H.relIndex K = (Nat.card K / Nat.card N) / (Nat.card H / Nat.card N) := by
  let q := QuotientGroup.mk' N
  have ker : q.ker = N := QuotientGroup.ker_mk' N
  have index := relativeIndexPreservedByCorrespondence q H K (show q.ker ≤ H from ker.symm ▸ above)
  have size (S : Subgroup G) (inS : N ≤ S) : Nat.card (S.map q) = Nat.card S / Nat.card N := by
    rw [orderOfImageIsRelativeIndex q S, ker, finiteRelativeIndexIsRatio N S inS]
  exact index.trans (by
    rw [finiteRelativeIndexIsRatio _ _ (Subgroup.map_mono inc), size K (above.trans inc), size H above])

end

section

section IntegerExamples

private def crReduction (n : ℕ) : ℤ →+ ZMod n := Int.castAddHom (ZMod n)
private abbrev crMultiples (n : ℕ) := AddSubgroup.zmultiples (n : ℤ)
private abbrev crIntegerQuotient (n : ℕ) := ℤ ⧸ crMultiples n

private theorem crReductionKernel (n : ℕ) : (crReduction n).ker = crMultiples n :=
  ZMod.ker_intCastAddHom n

private theorem crDivisibilityLattice (a b : ℕ) : crMultiples a ≤ crMultiples b ↔ b ∣ a := by
  rw [Int.zmultiples_le_zmultiples_iff, Int.natCast_dvd_natCast]

private def crGeneratedResidue (n d : ℕ) : AddSubgroup (ZMod n) :=
  AddSubgroup.zmultiples (d : ZMod n)

private theorem crGeneratedByResidue (n d : ℕ) :
    (crMultiples d).map (crReduction n) = crGeneratedResidue n d :=
  (AddMonoidHom.map_zmultiples (crReduction n) (d : ℤ)).trans (by
    change AddSubgroup.zmultiples (((d : ℤ) : ZMod n)) = AddSubgroup.zmultiples (d : ZMod n)
    rw [Int.cast_natCast])

private theorem crPreimageResidue {d n : ℕ} (dv : d ∣ n) :
    (crGeneratedResidue n d).comap (crReduction n) = crMultiples d := by
  rw [← crGeneratedByResidue, AddSubgroup.comap_map_eq_self]
  rw [crReductionKernel, crDivisibilityLattice]
  exact dv

private theorem crResidueSubgroupSize {d n : ℕ} (pos : 0 < n) (dv : d ∣ n) :
    Nat.card (crGeneratedResidue n d) = n/d := by
  change Nat.card (AddSubgroup.zmultiples (d : ZMod n)) = n/d
  rw [Nat.card_zmultiples, ZMod.addOrderOf_coe _ pos.ne', Nat.gcd_eq_right dv]

private theorem crResidueSubgroupIndex {d n : ℕ} (pos : 0 < n) (dv : d ∣ n) :
    (crGeneratedResidue n d).index = d := by
  let : NeZero n := ⟨pos.ne'⟩
  have dpos : 0 < d := Nat.pos_of_dvd_of_pos dv pos
  have size := (crGeneratedResidue n d).index_mul_card
  have divpos : 0 < n/d := Nat.div_pos (Nat.le_of_dvd pos dv) dpos
  rw [crResidueSubgroupSize pos dv, Nat.card_zmod] at size
  exact Nat.eq_of_mul_eq_mul_right divpos (size.trans (Nat.mul_div_cancel' dv).symm)

private theorem crClassifyIntegerSubgroup (H : AddSubgroup ℤ) :
    ∃! d : ℕ, H = crMultiples d := by
  obtain ⟨i, hi⟩ := AddSubgroup.exists_zmultiples_eq_of_zmultiples_eq_top (g := (1 : ℤ))
    Int.zmultiples_one H
  have iOne : i • (1 : ℤ) = i := by simp
  rw [iOne, ← Int.zmultiples_natAbs] at hi
  refine ⟨i.natAbs, hi.symm, ?_⟩
  intro d eq
  have same := eq.symm.trans hi.symm
  exact Nat.dvd_antisymm ((crDivisibilityLattice _ _).mp same.ge) ((crDivisibilityLattice _ _).mp same.le)

theorem correspondenceResiduesFromDivisors (n : ℕ) (pos : 0 < n) :
    (∀ L : AddSubgroup (ZMod n), ∃! d : ℕ, d ∣ n ∧ L = crGeneratedResidue n d) ∧
    (∀ d d' : ℕ, d ∣ n → d' ∣ n →
      (crGeneratedResidue n d ≤ crGeneratedResidue n d' ↔ d' ∣ d)) ∧
    (∀ d : ℕ, d ∣ n → Nat.card (crGeneratedResidue n d) = n/d ∧
      (crGeneratedResidue n d).index = d ∧ (crMultiples d).index = d) := by
  refine ⟨?_, ?_, ?_⟩
  · intro L
    obtain ⟨d, hg, _⟩ := crClassifyIntegerSubgroup (L.comap (crReduction n))
    have kernel : (crReduction n).ker ≤ L.comap (crReduction n) := by
      intro x hx
      change crReduction n x = 0 at hx
      change crReduction n x ∈ L
      rw [hx]
      exact L.zero_mem
    rw [crReductionKernel, hg, crDivisibilityLattice] at kernel
    have how : L = crGeneratedResidue n d := by
      have transfer := congrArg (AddSubgroup.map (crReduction n)) hg
      rw [AddSubgroup.map_comap_eq_self_of_surjective (ZMod.intCast_surjective (n := n)), crGeneratedByResidue] at transfer
      exact transfer
    refine ⟨d, ⟨kernel,how⟩, ?_⟩
    rintro e ⟨he, rel⟩
    have same := congrArg (AddSubgroup.comap (crReduction n)) (rel.symm.trans how)
    rw [crPreimageResidue he, crPreimageResidue kernel] at same
    exact Nat.dvd_antisymm ((crDivisibilityLattice _ _).mp same.ge) ((crDivisibilityLattice _ _).mp same.le)
  · intro d d' de de'
    constructor
    · intro h
      have pull := AddSubgroup.comap_mono (f := crReduction n) h
      rw [crPreimageResidue de, crPreimageResidue de', crDivisibilityLattice] at pull
      exact pull
    · intro h
      rw [← crGeneratedByResidue, ← crGeneratedByResidue]
      exact AddSubgroup.map_mono ((crDivisibilityLattice _ _).mpr h)
  · intro d div
    exact ⟨crResidueSubgroupSize pos div, crResidueSubgroupIndex pos div,
      (Int.index_zmultiples (d : ℤ)).trans (Int.natAbs_natCast d)⟩

theorem correspondenceIntegerOpeningSixDivisors :
    (∀ H : AddSubgroup ℤ, crMultiples 12 ≤ H ↔
      ∃ d ∈ ({1, 2, 3, 4, 6, 12} : Finset ℕ), H = crMultiples d) ∧
    (∀ L : AddSubgroup (ZMod 12), ∃ d ∈ ({1, 2, 3, 4, 6, 12} : Finset ℕ), L = crGeneratedResidue 12 d) := by
  have divisors : Nat.divisors 12 = {1, 2, 3, 4, 6, 12} := by decide
  constructor
  · intro H
    obtain ⟨d,h,_⟩ := crClassifyIntegerSubgroup H
    constructor
    · intro inc
      rw [h, crDivisibilityLattice] at inc
      exact ⟨d, by rw [← divisors, Nat.mem_divisors]; exact ⟨inc,by decide⟩, h⟩
    · rintro ⟨e,he,rfl⟩
      rw [← divisors, Nat.mem_divisors] at he
      exact (crDivisibilityLattice _ _).mpr he.1
  · intro L
    obtain ⟨d,⟨div,h⟩,_⟩ := (correspondenceResiduesFromDivisors 12 (by decide)).1 L
    exact ⟨d, by rw [← divisors, Nat.mem_divisors]; exact ⟨div,by decide⟩, h⟩

noncomputable def correspondenceIntegerDoubleQuotient (n m : ℕ) (dv : m ∣ n) :
    crIntegerQuotient n ⧸ (crMultiples m).map (QuotientAddGroup.mk' (crMultiples n)) ≃+ ZMod m :=
  (QuotientAddGroup.quotientQuotientEquivQuotient _ _ ((crDivisibilityLattice _ _).mpr dv)).trans
    (Int.quotientZMultiplesNatEquivZMod m)

theorem correspondenceIntegerDoubleQuotientFormula (n m : ℕ) (dv : m ∣ n) (a : ℤ) :
    correspondenceIntegerDoubleQuotient n m dv
      ((a : crIntegerQuotient n) : crIntegerQuotient n ⧸
        (crMultiples m).map (QuotientAddGroup.mk' (crMultiples n))) = (a : ZMod m) :=
  rfl

theorem correspondenceIntegerModTwelveFourSubgroup :
    (crGeneratedResidue 12 4 : Set (ZMod 12)) = {0, 4, 8} ∧
    Nat.card (crGeneratedResidue 12 4) = 3 ∧
    Nat.card (crIntegerQuotient 12 ⧸
      (crMultiples 4).map (QuotientAddGroup.mk' (crMultiples 12))) = 4 ∧
    addOrderOf (((1 : ℤ) : crIntegerQuotient 12) : crIntegerQuotient 12 ⧸
      (crMultiples 4).map (QuotientAddGroup.mk' (crMultiples 12))) = 4 := by
  let e := correspondenceIntegerDoubleQuotient 12 4 (by decide)
  refine ⟨?_, crResidueSubgroupSize (by decide : 0 < 12) (by decide : 4 ∣ 12),
    (Nat.card_congr e.toEquiv).trans (Nat.card_zmod 4), ?_⟩
  · ext x
    change x ∈ AddSubgroup.zmultiples (4 : ZMod 12) ↔ x ∈ ({0, 4, 8} : Set (ZMod 12))
    have powers : x ∈ AddSubgroup.zmultiples (4 : ZMod 12) ↔ ∃ k : ZMod 12, k * 4 = x := by
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨(i : ZMod 12), by change (i : ZMod 12)*4 = i • (4 : ZMod 12); rw [zsmul_eq_mul]⟩
      · rintro ⟨k, hk⟩
        obtain ⟨i, rfl⟩ := ZMod.intCast_surjective k
        exact ⟨i, by simpa only [zsmul_eq_mul] using hk⟩
    rw [powers]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    exact (by decide : ∀ x : ZMod 12, (∃ k : ZMod 12, k * 4 = x) ↔ x = 0 ∨ x = 4 ∨ x = 8) x
  · rw [← addOrderOf_injective e.toAddMonoidHom e.injective]
    exact ZMod.addOrderOf_one 4

end IntegerExamples
section SquareOpening

open Finset Subgroup
open scoped Pointwise

private def crFiniteSubgroup {G : Type*} [Group G] (S : Finset G)
    (one : (1 : G) ∈ S) (mul : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S)
    (inv : ∀ a ∈ S, a⁻¹ ∈ S) : Subgroup G where
  carrier := S
  one_mem' := one
  mul_mem' {a b} ha hb := mul a ha b hb
  inv_mem' {a} ha := inv a ha

private abbrev CRD4 := DihedralGroup 4
private abbrev CRC (n : ℕ) := Multiplicative (ZMod n)
private abbrev CRV4 := CRC 2 × CRC 2
private def crBit : CRC 2 := Multiplicative.ofAdd 1
private def crR : CRD4 := DihedralGroup.r 1
private def crS : CRD4 := DihedralGroup.sr 0
private def crHalfSet : Finset CRD4 := {1, crR^2}
private def crRotSet : Finset CRD4 := {1, crR, crR^2, crR^3}
private def crEvenRefSet : Finset CRD4 := {1, crR^2, crS, crR^2 * crS}
private def crOddRefSet : Finset CRD4 := {1, crR^2, crR*crS, crR^3 * crS}
private def crRho (k : Fin 4) : CRD4 := crR^k.val * crS
private def crTwoRefSet (k : Fin 4) : Finset CRD4 := {1, crRho k}
private def crHalf : Subgroup CRD4 := crFiniteSubgroup crHalfSet (by decide) (by decide) (by decide)
private def crRot : Subgroup CRD4 := crFiniteSubgroup crRotSet (by decide) (by decide) (by decide)
private def crEvenRef : Subgroup CRD4 := crFiniteSubgroup crEvenRefSet (by decide) (by decide) (by decide)
private def crOddRef : Subgroup CRD4 := crFiniteSubgroup crOddRefSet (by decide) (by decide) (by decide)
private def crTwoRef (k : Fin 4) : Subgroup CRD4 := crFiniteSubgroup (crTwoRefSet k)
  ((by decide : ∀ k : Fin 4, (1 : CRD4) ∈ crTwoRefSet k) k)
  ((by decide : ∀ k : Fin 4, ∀ a ∈ crTwoRefSet k, ∀ b ∈ crTwoRefSet k, a * b ∈ crTwoRefSet k) k)
  ((by decide : ∀ k : Fin 4, ∀ a ∈ crTwoRefSet k, a⁻¹ ∈ crTwoRefSet k) k)

private theorem crHalfCentral (g : CRD4) : crR^2 * g = g * crR^2 :=
  (by decide : ∀ g : CRD4, crR^2 * g = g * crR^2) g

private instance crHalfNormal : crHalf.Normal where
  conj_mem n hn g := by
    have choices : n = 1 ∨ n = crR^2 := (by decide : ∀ n : CRD4, n ∈ crHalfSet → n = 1 ∨ n = crR^2) n hn
    rcases choices with rfl | rfl
    · simpa only [mul_one, mul_inv_cancel] using crHalf.one_mem
    · rw [← crHalfCentral, mul_assoc, mul_inv_cancel, mul_one]
      exact (by decide : crR^2 ∈ crHalfSet)

private def crD4ClassValue : CRD4 → CRV4
  | .r i => (Multiplicative.ofAdd (i.val : ZMod 2), 1)
  | .sr i => (Multiplicative.ofAdd (i.val : ZMod 2), crBit)

private def crD4Class : CRD4 →* CRV4 where
  toFun := crD4ClassValue
  map_one' := by decide
  map_mul' := (by decide : ∀ x y, crD4ClassValue (x*y) = crD4ClassValue x * crD4ClassValue y)

private theorem crD4ClassKernel : crD4Class.ker = crHalf := by
  ext x
  exact (by decide : ∀ x : CRD4, crD4ClassValue x = 1 ↔ x ∈ crHalfSet) x

private theorem crD4ClassOnto : Function.Surjective crD4Class :=
  (by decide : ∀ y : CRV4, ∃ x : CRD4, crD4ClassValue x = y)

noncomputable def correspondenceD4OverHalfTurn : CRD4 ⧸ crHalf ≃* CRV4 :=
  (QuotientGroup.quotientMulEquivOfEq crD4ClassKernel.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective crD4Class crD4ClassOnto)

private theorem crD4OverHalfTurnFormula (x : CRD4) :
    correspondenceD4OverHalfTurn x = crD4Class x := by
  unfold correspondenceD4OverHalfTurn
  rw [MulEquiv.trans_apply, QuotientGroup.quotientMulEquivOfEq_mk]
  rfl

private def crD4Above : Finset (Finset CRD4) :=
  {crHalfSet, crRotSet, crEvenRefSet, crOddRefSet, univ}

private def crD4Below : Finset (Finset CRD4) :=
  insert {1} (univ.image crTwoRefSet)

private def crD4All : Finset (Finset CRD4) := crD4Above ∪ crD4Below

set_option maxHeartbeats 4000000 in
private theorem crD4CatalogFiltered :
    (univ : Finset (Finset CRD4)).filter (fun S =>
      1 ∈ S ∧ (∀ a ∈ S, ∀ b ∈ S, a*b ∈ S) ∧ (∀ a ∈ S, a⁻¹ ∈ S)) = crD4All := by decide

private noncomputable def crSubgroupCarrier {G : Type*} [Group G] [Fintype G] (H : Subgroup G) : Finset G := by
  classical
  exact univ.filter (fun x => x ∈ H)

private theorem crMemCarrier {G : Type*} [Group G] [Fintype G] (H : Subgroup G) (x : G) :
    x ∈ crSubgroupCarrier H ↔ x ∈ H := by
  classical
  simp [crSubgroupCarrier]

private theorem crAllD4Subgroups (H : Subgroup CRD4) : crSubgroupCarrier H ∈ crD4All := by
  classical
  rw [← crD4CatalogFiltered]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, crMemCarrier]
  exact ⟨H.one_mem, fun _ ha _ hb => H.mul_mem ha hb, fun _ ha => H.inv_mem ha⟩

set_option maxRecDepth 8192 in
theorem correspondenceD4TenCarriers :
    crD4All.card = 10 ∧ crD4Above.card = 5 ∧ crD4Below.card = 5 ∧
    (∀ H : Subgroup CRD4, crSubgroupCarrier H ∈ crD4All) ∧
    (∀ H : Subgroup CRD4, crHalf ≤ H ↔ crSubgroupCarrier H ∈ crD4Above) := by
  refine ⟨by decide, by decide, by decide, crAllD4Subgroups, ?_⟩
  intro H
  have above : ∀ S : Finset CRD4, S ∈ crD4All → (crHalfSet ⊆ S ↔ S ∈ crD4Above) := by decide
  have subset : crHalf ≤ H ↔ crHalfSet ⊆ crSubgroupCarrier H := by
    change (∀ x, x ∈ crHalfSet → x ∈ H) ↔ _
    change (∀ x, x ∈ crHalfSet → x ∈ H) ↔ (∀ x, x ∈ crHalfSet → x ∈ crSubgroupCarrier H)
    simp only [crMemCarrier]
  rw [subset]
  exact above _ (crAllD4Subgroups H)

private def crV4SmallA : CRV4 := (crBit, 1)
private def crV4SmallB : CRV4 := (1, crBit)
private def crV4SmallC : CRV4 := (crBit, crBit)
private def crV4All : Finset (Finset CRV4) :=
  {{1}, {1, crV4SmallA}, {1, crV4SmallB}, {1, crV4SmallC}, univ}

private theorem crV4CatalogFiltered :
    (univ : Finset (Finset CRV4)).filter (fun (S : Finset CRV4) =>
      1 ∈ S ∧ (S ×ˢ S).image (fun x => x.1*x.2) ⊆ S ∧ S.image Inv.inv ⊆ S) = crV4All := by decide

theorem correspondenceD4FiveImages :
    crV4All.card = 5 ∧
    (∀ H : Subgroup CRV4, crSubgroupCarrier H ∈ crV4All) ∧
    crHalfSet.image crD4ClassValue = {1} ∧
    crRotSet.image crD4ClassValue = {1, crV4SmallA} ∧
    crEvenRefSet.image crD4ClassValue = {1, crV4SmallB} ∧
    crOddRefSet.image crD4ClassValue = {1, crV4SmallC} ∧
    univ.image crD4ClassValue = univ := by
  refine ⟨by decide, ?_, by decide, by decide, by decide, by decide, by decide⟩
  intro H
  classical
  rw [← crV4CatalogFiltered]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨(crMemCarrier _ _).mpr H.one_mem, ?_, ?_⟩
  · intro x hx
    obtain ⟨⟨a,b⟩, hab, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
    exact (crMemCarrier _ _).mpr (H.mul_mem ((crMemCarrier _ _).mp ha) ((crMemCarrier _ _).mp hb))
  · intro x hx
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    exact (crMemCarrier _ _).mpr (H.inv_mem ((crMemCarrier _ _).mp ha))

theorem correspondenceD4OpeningCosets :
    crR • (crHalf : Set CRD4) = {crR, crR^3} ∧
    crS • (crHalf : Set CRD4) = {crS, crR^2*crS} ∧
    (crR*crS) • (crHalf : Set CRD4) = {crR*crS, crR^3*crS} ∧
    crR^2 ∈ crHalf ∧ crS^2 = 1 ∧ (crR*crS)^2 = 1 ∧
    Nat.card (CRD4 ⧸ crHalf) = 4 ∧
    (∀ x : CRD4 ⧸ crHalf, x^2 = 1) := by
  refine ⟨?_, ?_, ?_, (by decide : crR^2 ∈ crHalfSet), by decide, by decide,
    (Nat.card_congr correspondenceD4OverHalfTurn.toEquiv).trans (Nat.card_eq_fintype_card.trans (by decide)), ?_⟩
  · ext x
    rw [mem_leftCoset_iff]
    change crR⁻¹*x ∈ crHalfSet ↔ x ∈ ({crR, crR^3} : Set CRD4)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    exact (by decide : ∀ x : CRD4, crR⁻¹*x ∈ crHalfSet ↔ x = crR ∨ x = crR^3) x
  · ext x
    rw [mem_leftCoset_iff]
    change crS⁻¹*x ∈ crHalfSet ↔ x ∈ ({crS, crR^2*crS} : Set CRD4)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    exact (by decide : ∀ x : CRD4, crS⁻¹*x ∈ crHalfSet ↔ x = crS ∨ x = crR^2*crS) x
  · ext x
    rw [mem_leftCoset_iff]
    change (crR*crS)⁻¹*x ∈ crHalfSet ↔ x ∈ ({crR*crS, crR^3*crS} : Set CRD4)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    exact (by decide : ∀ x : CRD4, (crR*crS)⁻¹*x ∈ crHalfSet ↔ x = crR*crS ∨ x = crR^3*crS) x
  · intro x
    apply correspondenceD4OverHalfTurn.injective
    rw [map_pow, map_one]
    exact (by decide : ∀ y : CRV4, y^2 = 1) _

end SquareOpening
section PrimeOrderInduction

open Subgroup

theorem correspondenceAbelianConverseByPrimeQuotient
    (n : ℕ) {G : Type} [CommGroup G] [Finite G] (size : Nat.card G = n)
    (d : ℕ) (divides : d ∣ n) : ∃ K : Subgroup G, Nat.card K = d := by
  revert G
  induction n using Nat.strong_induction_on generalizing d with
  | ind n ih =>
    intro G _ _ size
    have positive : 0 < n := size ▸ Nat.card_pos
    by_cases small : d = 1
    · exact ⟨⊥, Subgroup.card_bot.trans small.symm⟩
    have dpos : 0 < d := Nat.pos_of_dvd_of_pos divides positive
    obtain ⟨p, hp, pd⟩ := Nat.exists_prime_and_dvd small
    let : Fact p.Prime := ⟨hp⟩
    have pn : p ∣ n := pd.trans divides
    obtain ⟨x, order⟩ := exists_prime_orderOf_dvd_card' p (size.symm ▸ pn)
    let P := Subgroup.zpowers x
    have cardP : Nat.card P = p := (Nat.card_zpowers x).trans order
    have groups : Nat.card (G ⧸ P) = n/p := by
      have := P.index_eq_card_div
      rw [Subgroup.index_eq_card, size, cardP] at this
      exact this
    have less : n/p < n := Nat.div_lt_self positive hp.one_lt
    have div : d/p ∣ n/p := (Nat.div_dvd_div_iff_right pd pn).mpr divides
    obtain ⟨Kbar, hk⟩ := ih (n/p) less (d/p) div groups
    let π : G →* G ⧸ P := QuotientGroup.mk' P
    let K := Kbar.comap π
    let restriction : K →* Kbar :=
      (π.comp K.subtype).codRestrict Kbar (fun y => y.property)
    have onto : Function.Surjective restriction := by
      intro y
      obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective P y.val
      refine ⟨⟨g, ?_⟩, Subtype.ext hg⟩
      change π g ∈ Kbar
      rw [hg]
      exact y.property
    have contains : P ≤ K := by
      intro x hx
      change π x ∈ Kbar
      rw [show π x = 1 from (QuotientGroup.eq_one_iff _).mpr hx]
      exact Kbar.one_mem
    have kernel : restriction.ker = P.subgroupOf K := by
      ext k
      change restriction k = 1 ↔ k.val ∈ P
      exact ⟨fun h => (QuotientGroup.eq_one_iff _).mp (congrArg (fun y : Kbar => y.val) h),
        fun h => Subtype.ext ((QuotientGroup.eq_one_iff _).mpr h)⟩
    have relation := card_ker_mul_card_of_surjective (f := restriction) onto
    rw [kernel, Nat.card_congr (Subgroup.subgroupOfEquivOfLe contains).toEquiv, cardP, hk] at relation
    exact ⟨K, relation.symm.trans (Nat.mul_div_cancel' pd)⟩

end PrimeOrderInduction
section SymmetricChain

open Finset Subgroup
open Arche.Lessons.Homomorphisms
open scoped Pointwise

private abbrev CRS4 := Equiv.Perm (Fin 4)
private abbrev CRS3 := Equiv.Perm (Fin 3)
private def crDA : CRS4 := Equiv.swap 0 1 * Equiv.swap 2 3
private def crDB : CRS4 := Equiv.swap 0 2 * Equiv.swap 1 3
private def crDC : CRS4 := Equiv.swap 0 3 * Equiv.swap 1 2
private def crKleinS4Set : Finset CRS4 := {1, crDA, crDB, crDC}
private def crS4Klein : Subgroup CRS4 :=
  crFiniteSubgroup crKleinS4Set (by decide) (by decide) (by decide)
private abbrev crS4Alt := alternatingGroup (Fin 4)

set_option maxHeartbeats 2000000 in
private theorem crS4KleinByCycleType (p : CRS4) :
    p ∈ crKleinS4Set ↔ p.cycleType = 0 ∨ p.cycleType = ({2,2} : Multiset ℕ) :=
  (by decide : ∀ p : CRS4, p ∈ crKleinS4Set ↔ p.cycleType = 0 ∨ p.cycleType = ({2,2} : Multiset ℕ)) p

private instance crS4KleinNormal : crS4Klein.Normal where
  conj_mem p hp g := by
    change p ∈ crKleinS4Set at hp
    change g*p*g⁻¹ ∈ crKleinS4Set
    rw [crS4KleinByCycleType, Equiv.Perm.cycleType_conj, ← crS4KleinByCycleType]
    exact hp

private theorem crKleinLeAlt : crS4Klein ≤ crS4Alt :=
  (by decide : ∀ x : CRS4, x ∈ crKleinS4Set → x.sign = 1)

private noncomputable def crS4KleinS3 : CRS4 ⧸ crS4Klein ≃* CRS3 :=
  SecondIsomorphism.secondIsoS4OverKleinIsS3

private noncomputable def crS4ToS3 : CRS4 →* CRS3 :=
  crS4KleinS3.toMonoidHom.comp (QuotientGroup.mk' crS4Klein)

private theorem crS4ToS3Kernel : crS4ToS3.ker = crS4Klein := by
  ext x
  change crS4KleinS3 (x : CRS4 ⧸ crS4Klein) = 1 ↔ x ∈ crS4Klein
  rw [← map_one crS4KleinS3, crS4KleinS3.injective.eq_iff, QuotientGroup.eq_one_iff]

private theorem crS4ToS3Onto : Function.Surjective crS4ToS3 :=
  crS4KleinS3.surjective.comp (QuotientGroup.mk'_surjective crS4Klein)

private def crS3RotSet : Finset CRS3 := univ.filter (fun x => x.sign = 1)

private theorem crS3NormalCatalog (H : Subgroup CRS3) (normal : H.Normal) :
    H = ⊥ ∨ H = alternatingGroup (Fin 3) ∨ H = ⊤ := by
  obtain ⟨S, _, carrier, criterion⟩ := Arche.Lessons.Cosets.NormalSubgroups.exercise01NormalSymmetricThree H
  let c : CRS3 := Equiv.swap 0 1 * Equiv.swap 1 2
  have chosen := criterion.mp normal
  change S ∈ ({{1}, {1, c, c⁻¹}, Finset.univ} : Finset (Finset CRS3)) at chosen
  simp only [Finset.mem_insert, Finset.mem_singleton] at chosen
  rcases chosen with rfl | rfl | rfl
  · left
    apply SetLike.coe_injective
    simpa using carrier
  · right; left
    apply SetLike.coe_injective
    rw [carrier]
    ext x
    change x ∈ ({1,c,c⁻¹} : Finset CRS3) ↔ x.sign = 1
    exact (by decide : ∀ x : CRS3, x ∈ ({1,c,c⁻¹} : Finset CRS3) ↔ x.sign = 1) x
  · right; right
    apply SetLike.coe_injective
    simpa using carrier

private theorem crS4AltMapsS3Alt :
    crS4Alt.map crS4ToS3 = alternatingGroup (Fin 3) := by
  let f := crS4ToS3.comp crS4Alt.subtype
  have kernel : f.ker = crS4Klein.subgroupOf crS4Alt := by
    ext x
    change (x : CRS4) ∈ crS4ToS3.ker ↔ (x : CRS4) ∈ crS4Klein
    rw [crS4ToS3Kernel]
  have range : f.range = crS4Alt.map crS4ToS3 := by
    ext x
    exact ⟨fun ⟨a, e⟩ => ⟨a.val, a.property, e⟩, fun ⟨a, h, e⟩ => ⟨⟨a,h⟩,e⟩⟩
  have sizes : Nat.card crS4Klein = 4 := (Nat.card_eq_finsetCard crKleinS4Set).trans (by decide)
  have sizeA : Nat.card crS4Alt = 12 := by rw [Nat.card_eq_fintype_card]; decide
  have e := card_ker_mul_card_range f
  rw [kernel, range, Nat.card_congr (Subgroup.subgroupOfEquivOfLe crKleinLeAlt).toEquiv, sizes, sizeA] at e
  have normal : (crS4Alt.map crS4ToS3).Normal := Subgroup.Normal.map inferInstance _ crS4ToS3Onto
  rcases crS3NormalCatalog (crS4Alt.map crS4ToS3) normal with b | eq | t
  · rw [b, Subgroup.card_bot] at e
    omega
  · exact eq
  · have size : Nat.card (⊤ : Subgroup CRS3) = 6 :=
      (Nat.card_congr Subgroup.topEquiv.toEquiv).trans (Nat.card_eq_fintype_card.trans (by decide))
    rw [t, size] at e
    omega

theorem correspondenceS4NormalChainByS3 (H : Subgroup CRS4) (h : crS4Klein ≤ H) :
    H.Normal ↔ H = crS4Klein ∨ H = crS4Alt ∨ H = ⊤ := by
  constructor
  · intro hn
    have norm := hn.map crS4ToS3 crS4ToS3Onto
    have recovers : (H.map crS4ToS3).comap crS4ToS3 = H :=
      Subgroup.comap_map_eq_self (by rw [crS4ToS3Kernel]; exact h)
    rcases crS3NormalCatalog (H.map crS4ToS3) norm with e | e | e
    · left
      rw [e] at recovers
      exact recovers.symm.trans crS4ToS3Kernel
    · right; left
      rw [e, ← crS4AltMapsS3Alt, Subgroup.comap_map_eq_self (by rw [crS4ToS3Kernel]; exact crKleinLeAlt)] at recovers
      exact recovers.symm
    · right; right
      rw [e, Subgroup.comap_top] at recovers
      exact recovers.symm
  · rintro (rfl | rfl | rfl) <;> infer_instance

private abbrev crS4AltImage := crS4Alt.map (QuotientGroup.mk' crS4Klein)
private instance crS4AltImageNormal : crS4AltImage.Normal :=
  Subgroup.Normal.map inferInstance _ (QuotientGroup.mk'_surjective _)

noncomputable def correspondenceS4ThirdChain :
    (CRS4 ⧸ crS4Klein) ⧸ crS4AltImage ≃* CRS4 ⧸ crS4Alt :=
  QuotientGroup.quotientQuotientEquivQuotient _ _ crKleinLeAlt

theorem correspondenceS4ChainOrders :
    Nat.card crS4Klein = 4 ∧ Nat.card crS4Alt = 12 ∧
    Nat.card (CRS4 ⧸ crS4Klein) = 6 ∧ Nat.card crS4AltImage = 3 ∧
    crS4Alt.index = 2 ∧ crS4AltImage.index = 2 := by
  have cardK : Nat.card crS4Klein = 4 := (Nat.card_eq_finsetCard crKleinS4Set).trans (by decide)
  have cardA : Nat.card crS4Alt = 12 := by rw [Nat.card_eq_fintype_card]; decide
  have six : Nat.card (CRS4 ⧸ crS4Klein) = 6 :=
    (Nat.card_congr crS4KleinS3.toEquiv).trans (Nat.card_eq_fintype_card.trans (by decide))
  have can : Nat.card CRS4 = 24 := Nat.card_eq_fintype_card.trans (by decide)
  have two : crS4Alt.index = 2 := by rw [Subgroup.index_eq_card_div, can, cardA]
  have induced : crS4AltImage.index = 2 := by
    rw [Subgroup.index_eq_card, Nat.card_congr correspondenceS4ThirdChain.toEquiv, ← Subgroup.index_eq_card, two]
  have image := crS4AltImage.card_mul_index
  rw [induced, six] at image
  exact ⟨cardK,cardA,six,by omega,two,induced⟩

end SymmetricChain
section AlternatingFourObstruction

open Finset Subgroup
open scoped Pointwise

private def crS4Cycle012 : CRS4 := Equiv.swap 0 1 * Equiv.swap 1 2
private def crS4Cycle013 : CRS4 := Equiv.swap 0 1 * Equiv.swap 1 3
private def crS4Cycle031 : CRS4 := Equiv.swap 0 3 * Equiv.swap 3 1
private def crS4Swap23 : CRS4 := Equiv.swap 2 3
private def crS4FixLastSet : Finset CRS4 := univ.filter (fun x => x 3 = 3)
private def crS4FixLast : Subgroup CRS4 :=
  crFiniteSubgroup crS4FixLastSet (by decide) (by decide) (by decide)
private def crS4CycleSet : Finset CRS4 := {1, crS4Cycle012, crS4Cycle012^2}
private def crS4CycleSubgroup : Subgroup CRS4 :=
  crFiniteSubgroup crS4CycleSet (by decide) (by decide) (by decide)

theorem correspondenceA4NamedConjugations :
    crS4Cycle012 * crDA * crS4Cycle012⁻¹ = crDC ∧
    crS4Cycle012 * crDC * crS4Cycle012⁻¹ = crDB ∧
    crS4Cycle012 * crDB * crS4Cycle012⁻¹ = crDA ∧
    crDA * crS4Cycle012 * crDA⁻¹ = crS4Cycle031 ∧
    crS4Cycle012 3 = 3 ∧ crS4Cycle031 2 = 2 ∧ crS4Cycle031 ∉ crS4CycleSet :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

private theorem crPrimeSubgroupElementsArePowers {H : Subgroup crS4Alt} {p : ℕ}
    (size : Nat.card H = p) (x : H) (order : orderOf x = p) :
    H = zpowers x.val := by
  have sameOrder : orderOf x.val = p :=
    (orderOf_injective H.subtype Subtype.val_injective x).trans order
  have le : zpowers x.val ≤ H := zpowers_le.mpr x.property
  have card : Nat.card (zpowers x.val) = p := (Nat.card_zpowers _).trans sameOrder
  exact (Subgroup.eq_of_le_of_card_ge le (size.le.trans card.ge)).symm

private theorem crA4Obstruction (p : ℕ) (hp : p.Prime)
    (test : ∀ x : CRS4, x.sign = 1 → x ≠ 1 → x^p = 1 →
      ∃ g : CRS4, g.sign = 1 ∧ ∀ k : Fin p, x^k.val ≠ g*x*g⁻¹)
    (H : Subgroup crS4Alt) (size : Nat.card H = p) : ¬ H.Normal := by
  intro hn
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, order⟩ := exists_prime_orderOf_dvd_card' p (by rw [size])
  have cyclic : H = zpowers x.val := crPrimeSubgroupElementsArePowers size x order
  have eqo : orderOf x.val.val = p :=
    (orderOf_injective crS4Alt.subtype Subtype.val_injective x.val).trans
      ((orderOf_injective H.subtype Subtype.val_injective x).trans order)
  have xne : x.val.val ≠ 1 := by
    intro eq
    rw [eq, orderOf_one] at eqo
    exact hp.ne_one eqo.symm
  have xp : x.val.val^p = 1 := by rw [← eqo, pow_orderOf_eq_one]
  obtain ⟨g, hg, excluded⟩ := test x.val.val x.val.property xne xp
  let gA : crS4Alt := ⟨g, hg⟩
  have coupled : gA*x.val*gA⁻¹ ∈ H := hn.conj_mem _ x.property gA
  have moved : gA*x.val*gA⁻¹ ∈ zpowers x.val :=
    (congrArg (fun K : Subgroup crS4Alt => gA*x.val*gA⁻¹ ∈ K) cyclic).mp coupled
  obtain ⟨k,hk⟩ := mem_zpowers_iff.mp moved
  have raw : x.val.val ^ k = g*x.val.val*g⁻¹ := congrArg (fun y : crS4Alt => y.val) hk
  rw [← zpow_mod_orderOf x.val.val, eqo] at raw
  let j : Fin p := ⟨(k % p).toNat, by
    have low : 0 ≤ k % (p : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hp.ne_zero)
    have high : k % (p : ℤ) < p := Int.emod_lt_of_pos _ (by exact_mod_cast hp.pos)
    omega⟩
  have jz : (j.val : ℤ) = k % p := Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hp.ne_zero))
  change x.val.val ^ (k % (p : ℤ)) = g*x.val.val*g⁻¹ at raw
  rw [← jz, zpow_natCast] at raw
  exact excluded j raw

theorem correspondenceA4NoNormalPrimeSubgroup (H : Subgroup crS4Alt) :
    (Nat.card H = 2 → ¬ H.Normal) ∧ (Nat.card H = 3 → ¬ H.Normal) := by
  exact ⟨crA4Obstruction 2 Nat.prime_two (by decide) H,
    crA4Obstruction 3 Nat.prime_three (by decide) H⟩

theorem correspondenceA4NoSubgroupOfOrderSix (H : Subgroup crS4Alt) : Nat.card H ≠ 6 :=
  Arche.Lessons.Cosets.Lagrange.a4HasNoSubgroupOfOrderSix H

theorem correspondenceS4RelativeNormalNotAbsolute :
    crS4CycleSubgroup ≤ crS4FixLast ∧ (crS4CycleSubgroup.subgroupOf crS4FixLast).index = 2 ∧
    (crS4CycleSubgroup.subgroupOf crS4FixLast).Normal ∧
    crS4Swap23 * crS4Cycle012 * crS4Swap23⁻¹ = crS4Cycle013 ∧
    crS4Cycle013 ∉ crS4CycleSubgroup ∧ ¬ crS4CycleSubgroup.Normal := by
  have le : crS4CycleSubgroup ≤ crS4FixLast :=
    (by decide : ∀ x : CRS4, x ∈ crS4CycleSet → x ∈ crS4FixLastSet)
  have sizeH : Nat.card crS4FixLast = 6 := (Nat.card_eq_finsetCard crS4FixLastSet).trans (by decide)
  have sizeK : Nat.card crS4CycleSubgroup = 3 := (Nat.card_eq_finsetCard crS4CycleSet).trans (by decide)
  have index : (crS4CycleSubgroup.subgroupOf crS4FixLast).index = 2 := by
    rw [Subgroup.index_eq_card_div, sizeH, Nat.card_congr (Subgroup.subgroupOfEquivOfLe le).toEquiv, sizeK]
  have conj : crS4Swap23 * crS4Cycle012 * crS4Swap23⁻¹ = crS4Cycle013 := by decide
  have out : crS4Cycle013 ∉ crS4CycleSubgroup := (by decide : crS4Cycle013 ∉ crS4CycleSet)
  refine ⟨le,index,Subgroup.normal_of_index_eq_two index,conj,out,?_⟩
  intro normal
  have wrong := normal.conj_mem _ (by change crS4Cycle012 ∈ crS4CycleSet; decide) crS4Swap23
  rw [conj] at wrong
  exact out wrong

end AlternatingFourObstruction
section DihedralCounterexamples

open Finset Subgroup
open scoped Pointwise

private def crD4Project : CRD4 →* CRD4 ⧸ crHalf := QuotientGroup.mk' crHalf

private theorem crD4EqualModelImages :
    (crTwoRef 0).map crD4Class = crEvenRef.map crD4Class ∧
    (crTwoRef 2).map crD4Class = crEvenRef.map crD4Class := by
  constructor
  · ext x
    change (∃ g ∈ crTwoRefSet 0, crD4ClassValue g = x) ↔ (∃ g ∈ crEvenRefSet, crD4ClassValue g = x)
    exact (by decide : ∀ x : CRV4, (∃ g ∈ crTwoRefSet 0, crD4ClassValue g = x) ↔
      (∃ g ∈ crEvenRefSet, crD4ClassValue g = x)) x
  · ext x
    change (∃ g ∈ crTwoRefSet 2, crD4ClassValue g = x) ↔ (∃ g ∈ crEvenRefSet, crD4ClassValue g = x)
    exact (by decide : ∀ x : CRV4, (∃ g ∈ crTwoRefSet 2, crD4ClassValue g = x) ↔
      (∃ g ∈ crEvenRefSet, crD4ClassValue g = x)) x

theorem correspondenceD4DifferentReflectionsSameImage :
    crTwoRef 0 ≠ crTwoRef 2 ∧ ¬ crHalf ≤ crTwoRef 0 ∧ ¬ crHalf ≤ crTwoRef 2 ∧
    (crTwoRef 0).map crD4Project = crEvenRef.map crD4Project ∧
    (crTwoRef 2).map crD4Project = crEvenRef.map crD4Project := by
  have rep (H : Subgroup CRD4) :
      (H.map crD4Project).map correspondenceD4OverHalfTurn.toMonoidHom = H.map crD4Class := by
    rw [Subgroup.map_map]
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro equality
    have incl : crS ∈ crTwoRef 0 := (by decide : crS ∈ crTwoRefSet 0)
    rw [equality] at incl
    exact (by decide : crS ∉ crTwoRefSet 2) incl
  · intro le
    exact (by decide : crR^2 ∉ crTwoRefSet 0) (le (by change crR^2 ∈ crHalfSet; decide))
  · intro le
    exact (by decide : crR^2 ∉ crTwoRefSet 2) (le (by change crR^2 ∈ crHalfSet; decide))
  · apply Subgroup.map_injective (f := correspondenceD4OverHalfTurn.toMonoidHom) correspondenceD4OverHalfTurn.injective
    rw [rep, rep]
    exact crD4EqualModelImages.1
  · apply Subgroup.map_injective (f := correspondenceD4OverHalfTurn.toMonoidHom) correspondenceD4OverHalfTurn.injective
    rw [rep, rep]
    exact crD4EqualModelImages.2

private theorem crRotContainsHalf : crHalf ≤ crRot :=
  (by decide : ∀ x : CRD4, x ∈ crHalfSet → x ∈ crRotSet)

private instance crRotNormal : crRot.Normal where
  conj_mem n hn g :=
    (by decide : ∀ n : CRD4, n ∈ crRotSet → ∀ g : CRD4, g*n*g⁻¹ ∈ crRotSet) n hn g

private instance crD4RotImageNormal : (crRot.map crD4Project).Normal :=
  Subgroup.Normal.map inferInstance _ (QuotientGroup.mk'_surjective _)

noncomputable def correspondenceD4RotationsDoubleQuotient :
    (CRD4 ⧸ crHalf) ⧸ crRot.map crD4Project ≃* CRD4 ⧸ crRot :=
  QuotientGroup.quotientQuotientEquivQuotient _ _ crRotContainsHalf

theorem correspondenceD4RotationsDoubleQuotientOrders :
    Nat.card (CRD4 ⧸ crRot) = 2 ∧
    Nat.card ((CRD4 ⧸ crHalf) ⧸ crRot.map crD4Project) = 2 := by
  have rot : Nat.card crRot = 4 := (Nat.card_eq_finsetCard crRotSet).trans (by decide)
  have size : Nat.card CRD4 = 8 := Nat.card_eq_fintype_card.trans (by decide)
  have ind : crRot.index = 2 := by rw [crRot.index_eq_card_div, size, rot]
  exact ⟨ind, (Nat.card_congr correspondenceD4RotationsDoubleQuotient.toEquiv).trans ind⟩

private theorem crD4EvenNormal : crEvenRef.Normal := by
  have card : Nat.card crEvenRef = 4 := (Nat.card_eq_finsetCard crEvenRefSet).trans (by decide)
  have size : Nat.card CRD4 = 8 := Nat.card_eq_fintype_card.trans (by decide)
  apply Subgroup.normal_of_index_eq_two
  rw [Subgroup.index_eq_card_div, size, card]

theorem correspondenceD4NonNormalBottom :
    crTwoRef 0 ≤ crEvenRef ∧ crEvenRef.Normal ∧
    ((crTwoRef 0).subgroupOf crEvenRef).Normal ∧ ¬ (crTwoRef 0).Normal ∧
    crR*crS*crR⁻¹ = crR^2*crS ∧
    (crR : CRD4 ⧸ crTwoRef 0) = (crR*crS : CRD4 ⧸ crTwoRef 0) ∧
    (crR*crR : CRD4 ⧸ crTwoRef 0) ≠ ((crR*crS)*crR : CRD4 ⧸ crTwoRef 0) := by
  have subset : crTwoRef 0 ≤ crEvenRef :=
    (by decide : ∀ x : CRD4, x ∈ crTwoRefSet 0 → x ∈ crEvenRefSet)
  have two : Nat.card (crTwoRef 0) = 2 := (Nat.card_eq_finsetCard (crTwoRefSet 0)).trans (by decide)
  have four : Nat.card crEvenRef = 4 := (Nat.card_eq_finsetCard crEvenRefSet).trans (by decide)
  have hn : ((crTwoRef 0).subgroupOf crEvenRef).Normal := by
    apply Subgroup.normal_of_index_eq_two
    rw [Subgroup.index_eq_card_div, four, Nat.card_congr (Subgroup.subgroupOfEquivOfLe subset).toEquiv, two]
  have conj : crR*crS*crR⁻¹ = crR^2*crS := by decide
  refine ⟨subset,crD4EvenNormal,hn,?_,conj,?_,?_⟩
  · intro normal
    have impossible := normal.conj_mem _ (by change crS ∈ crTwoRefSet 0; decide) crR
    rw [conj] at impossible
    exact (by decide : crR^2*crS ∉ crTwoRefSet 0) impossible
  · exact QuotientGroup.eq.mpr (by change crR⁻¹*(crR*crS) ∈ crTwoRefSet 0; decide)
  · intro equality
    exact (by decide : (crR*crR)⁻¹*((crR*crS)*crR) ∉ crTwoRefSet 0) (QuotientGroup.eq.mp equality)

theorem correspondenceD4InclusionSamePreimage :
    crRot ≠ ⊤ ∧ ¬ Function.Surjective crRot.subtype ∧
    crRot.comap crRot.subtype = (⊤ : Subgroup crRot).map (MonoidHom.id _) ∧
    crRot.comap crRot.subtype = (⊤ : Subgroup CRD4).comap crRot.subtype := by
  have proper : crRot ≠ ⊤ := by
    intro eq
    have mem : crS ∈ crRot := by rw [eq]; exact Subgroup.mem_top _
    exact (by decide : crS ∉ crRotSet) mem
  have pre : crRot.comap crRot.subtype = ⊤ := by
    exact top_unique (fun x _ => x.property)
  refine ⟨proper, ?_, ?_, pre.trans (Subgroup.comap_top _).symm⟩
  · intro onto
    obtain ⟨⟨a, ha⟩, e⟩ := onto crS
    change a = crS at e
    exact (by decide : crS ∉ crRotSet) (e ▸ ha)
  · rw [pre, Subgroup.map_id]

private abbrev CRD6 := DihedralGroup 6
private def crD6r : CRD6 := DihedralGroup.r 1
private def crD6s : CRD6 := DihedralGroup.sr 0
private def crD6BottomSet : Finset CRD6 := {1, crD6r^3}
private def crD6MiddleSet : Finset CRD6 := {1, crD6r^3, crD6s, crD6r^3*crD6s}
private def crD6Bottom : Subgroup CRD6 := crFiniteSubgroup crD6BottomSet (by decide) (by decide) (by decide)
private def crD6Middle : Subgroup CRD6 := crFiniteSubgroup crD6MiddleSet (by decide) (by decide) (by decide)
private instance crD6BottomNormal : crD6Bottom.Normal where
  conj_mem x hx g :=
    (by decide : ∀ x : CRD6, x ∈ crD6BottomSet → ∀ g : CRD6, g*x*g⁻¹ ∈ crD6BottomSet) x hx g

private def crD6π : CRD6 →* CRD6 ⧸ crD6Bottom := QuotientGroup.mk' crD6Bottom

theorem correspondenceD6NonnormalMiddle :
    crD6Bottom = center CRD6 ∧ crD6Bottom ≤ crD6Middle ∧
    crD6r*crD6s*crD6r⁻¹ = crD6r^2*crD6s ∧ crD6r^2*crD6s ∉ crD6Middle ∧
    ¬ (crD6Middle.map crD6π).Normal ∧
    crD6Middle.index = 3 ∧ (crD6Middle.map crD6π).index = 3 := by
  have center : crD6Bottom = center CRD6 := by
    ext x
    rw [Subgroup.mem_center_iff]
    change x ∈ crD6BottomSet ↔ ∀ y : CRD6, y*x = x*y
    exact (by decide : ∀ x : CRD6, x ∈ crD6BottomSet ↔ ∀ y : CRD6, y*x = x*y) x
  have le : crD6Bottom ≤ crD6Middle :=
    (by decide : ∀ x : CRD6, x ∈ crD6BottomSet → x ∈ crD6MiddleSet)
  have conj : crD6r*crD6s*crD6r⁻¹ = crD6r^2*crD6s := by decide
  have out : crD6r^2*crD6s ∉ crD6Middle := (by decide : crD6r^2*crD6s ∉ crD6MiddleSet)
  have card : Nat.card crD6Middle = 4 := (Nat.card_eq_finsetCard crD6MiddleSet).trans (by decide)
  have size : Nat.card CRD6 = 12 := Nat.card_eq_fintype_card.trans (by decide)
  have idx : crD6Middle.index = 3 := by rw [Subgroup.index_eq_card_div, size, card]
  have pull : (crD6Middle.map crD6π).comap crD6π = crD6Middle :=
    Subgroup.comap_map_eq_self (by change (QuotientGroup.mk' crD6Bottom).ker ≤ _; rwa [QuotientGroup.ker_mk'])
  refine ⟨center,le,conj,out,?_,idx,?_⟩
  · intro norm
    have upstairs := norm.comap crD6π
    rw [pull] at upstairs
    have impossible := upstairs.conj_mem _ (by change crD6s ∈ crD6MiddleSet; decide) crD6r
    rw [conj] at impossible
    exact out impossible
  · rw [← Subgroup.index_comap_of_surjective (f := crD6π) _ (QuotientGroup.mk'_surjective _), pull]
    exact idx

end DihedralCounterexamples
section SmallCyclicCounterexamples

open Finset Subgroup
open scoped Pointwise

private def crCGen (n : ℕ) : CRC n := Multiplicative.ofAdd 1
private def crC4EvenSet : Finset (CRC 4) := {1, (crCGen 4)^2}
private def crC4Even : Subgroup (CRC 4) := crFiniteSubgroup crC4EvenSet (by decide) (by decide) (by decide)
private def crV4LineSet : Finset CRV4 := {1, crV4SmallA}
private def crV4Line : Subgroup CRV4 := crFiniteSubgroup crV4LineSet (by decide) (by decide) (by decide)

theorem correspondenceFiniteCyclicIndexMismatch :
    (⊥ : Subgroup (CRC 4)).index = 4 ∧
    ((⊥ : Subgroup (CRC 4)).map (QuotientGroup.mk' crC4Even)).index = 2 ∧
    (⊥ : Subgroup (CRC 2)).index = 2 ∧
    ((⊥ : Subgroup (CRC 2)).map (QuotientGroup.mk' (⊤ : Subgroup (CRC 2)))).index = 1 := by
  have two : Nat.card crC4Even = 2 := (Nat.card_eq_finsetCard crC4EvenSet).trans (by decide)
  have size : Nat.card (CRC 4) = 4 := Nat.card_zmod 4
  have ind : crC4Even.index = 2 := by rw [crC4Even.index_eq_card_div, size, two]
  refine ⟨Subgroup.index_bot.trans size, ?_, Subgroup.index_bot.trans (Nat.card_zmod 2), ?_⟩
  · rw [Subgroup.map_bot, Subgroup.index_bot, ← Subgroup.index_eq_card, ind]
  · rw [Subgroup.map_bot, Subgroup.index_bot, ← Subgroup.index_eq_card, Subgroup.index_top]

theorem correspondenceTrivialQuotientSameAllSubgroupImages :
    (⊥ : Subgroup (CRC 2)) ≠ ⊤ ∧
    (⊥ : Subgroup (CRC 2)).map (QuotientGroup.mk' (⊤ : Subgroup (CRC 2))) =
      (⊤ : Subgroup (CRC 2)).map (QuotientGroup.mk' (⊤ : Subgroup (CRC 2))) := by
  constructor
  · intro equality
    have mem : (crCGen 2) ∈ (⊤ : Subgroup (CRC 2)) := Subgroup.mem_top _
    rw [← equality, Subgroup.mem_bot] at mem
    exact (by decide : crCGen 2 ≠ 1) mem
  · ext x
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective (⊤ : Subgroup (CRC 2)) x
    have one : (QuotientGroup.mk' (⊤ : Subgroup (CRC 2))) g = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_top _)
    rw [one]
    simp

private def crTrivialInC2 : PUnit →* CRC 2 := 1

theorem correspondenceTrivialInclusionSamePreimages :
    (⊥ : Subgroup (CRC 2)) ≠ ⊤ ∧
    (⊥ : Subgroup (CRC 2)).comap crTrivialInC2 = (⊤ : Subgroup (CRC 2)).comap crTrivialInC2 := by
  refine ⟨correspondenceTrivialQuotientSameAllSubgroupImages.1, ?_⟩
  ext x
  change (1 : CRC 2) ∈ (⊥ : Subgroup (CRC 2)) ↔ (1 : CRC 2) ∈ (⊤ : Subgroup (CRC 2))
  simp

private def crC6TwoSet : Finset (CRC 6) := {1, (crCGen 6)^3}
private def crC6ThreeSet : Finset (CRC 6) := {1, (crCGen 6)^2, (crCGen 6)^4}
private def crC6Two : Subgroup (CRC 6) := crFiniteSubgroup crC6TwoSet (by decide) (by decide) (by decide)
private def crC6Three : Subgroup (CRC 6) := crFiniteSubgroup crC6ThreeSet (by decide) (by decide) (by decide)

private theorem crC6TwoThreeJoin : crC6Three ⊔ crC6Two = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨a,ha,b,hb,rfl⟩ := (by decide : ∀ x : CRC 6, ∃ a ∈ crC6ThreeSet, ∃ b ∈ crC6TwoSet, a*b = x) x
  exact (crC6Three ⊔ crC6Two).mul_mem (Subgroup.mem_sup_left ha) (Subgroup.mem_sup_right hb)

private instance crC6ThreeJoinNormal :
    ((crC6Three ⊔ crC6Two : Subgroup (CRC 6)).map (QuotientGroup.mk' crC6Two)).Normal := by infer_instance

theorem correspondenceC6NonNestedCancellationFails :
    ¬ crC6Two ≤ crC6Three ∧ crC6Three ⊔ crC6Two = ⊤ ∧
    Nat.card ((CRC 6 ⧸ crC6Two) ⧸ (crC6Three ⊔ crC6Two : Subgroup (CRC 6)).map
      (QuotientGroup.mk' crC6Two)) = 1 ∧ Nat.card (CRC 6 ⧸ crC6Three) = 2 ∧
    ((crCGen 6)^3 : CRC 6 ⧸ crC6Two) = 1 ∧ ((crCGen 6)^3 : CRC 6 ⧸ crC6Three) ≠ 1 ∧
    ¬ ∃ f : CRC 6 ⧸ crC6Two → CRC 6 ⧸ crC6Three, ∀ x : CRC 6, f x = x := by
  have two : ((crCGen 6)^3 : CRC 6 ⧸ crC6Two) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (by change (crCGen 6)^3 ∈ crC6TwoSet; decide)
  have three : ((crCGen 6)^3 : CRC 6 ⧸ crC6Three) ≠ 1 := by
    intro h
    exact (by decide : (crCGen 6)^3 ∉ crC6ThreeSet) ((QuotientGroup.eq_one_iff _).mp h)
  refine ⟨fun le => (by decide : (crCGen 6)^3 ∉ crC6ThreeSet) (le (by change (crCGen 6)^3 ∈ crC6TwoSet; decide)),
    crC6TwoThreeJoin, ?_, ?_, two, three, ?_⟩
  · rw [← Subgroup.index_eq_card, crC6TwoThreeJoin, Subgroup.map_top_of_surjective _
      (QuotientGroup.mk'_surjective _), Subgroup.index_top]
  · have card : Nat.card crC6Three = 3 := (Nat.card_eq_finsetCard crC6ThreeSet).trans (by decide)
    rw [← Subgroup.index_eq_card, Subgroup.index_eq_card_div, show Nat.card (CRC 6) = 6 from Nat.card_zmod 6, card]
  · rintro ⟨f,h⟩
    have twice := congrArg f two
    change f ((crCGen 6)^3 : CRC 6) = f (↑(1 : CRC 6)) at twice
    rw [h,h,QuotientGroup.mk_one] at twice
    exact three twice

theorem correspondenceSameEndsDifferentMiddle :
    Nat.card crC4Even = 2 ∧ Nat.card crV4Line = 2 ∧
    Nat.card (CRC 4 ⧸ crC4Even) = 2 ∧ Nat.card (CRV4 ⧸ crV4Line) = 2 ∧
    ¬ Nonempty (CRC 4 ≃* CRV4) := by
  have c4 : Nat.card crC4Even = 2 := (Nat.card_eq_finsetCard crC4EvenSet).trans (by decide)
  have v4 : Nat.card crV4Line = 2 := (Nat.card_eq_finsetCard crV4LineSet).trans (by decide)
  have ct : Nat.card (CRC 4) = 4 := Nat.card_zmod 4
  have vt : Nat.card CRV4 = 4 := Nat.card_eq_fintype_card.trans (by decide)
  refine ⟨c4,v4,?_,?_,?_⟩
  · rw [← Subgroup.index_eq_card, Subgroup.index_eq_card_div, ct, c4]
  · rw [← Subgroup.index_eq_card, Subgroup.index_eq_card_div, vt, v4]
  · rintro ⟨e⟩
    have square : e (crCGen 4)^2 = 1 := (by decide : ∀ x : CRV4, x^2 = 1) _
    have impossible := e.injective (show e ((crCGen 4)^2) = e 1 by rw [map_pow, map_one, square])
    exact (by decide : (crCGen 4)^2 ≠ 1) impossible

end SmallCyclicCounterexamples
section GeneralNamedConsequences

open Subgroup
open Arche.Lessons.Homomorphisms
open Arche.Lessons.Homomorphisms.KernelsAndProjections
open scoped Pointwise

noncomputable def correspondenceCancelDifferentNormalBottoms {G : Type*} [Group G]
    (M N N' : Subgroup G) [M.Normal] [N.Normal] [N'.Normal] (h : N ≤ M) (h' : N' ≤ M) :
    letI : (M.map (canonicalProjection N)).Normal := imageNormalByInducedKernel N M h
    letI : (M.map (canonicalProjection N')).Normal := imageNormalByInducedKernel N' M h'
    ((G ⧸ N) ⧸ M.map (canonicalProjection N)) ≃* ((G ⧸ N') ⧸ M.map (canonicalProjection N')) := by
  letI : (M.map (canonicalProjection N)).Normal := imageNormalByInducedKernel N M h
  letI : (M.map (canonicalProjection N')).Normal := imageNormalByInducedKernel N' M h'
  exact (thirdIsoByInducedMap N M h).trans (thirdIsoByInducedMap N' M h').symm

theorem correspondenceIndexWithoutContainmentFactor {G : Type*} [Group G]
    (H N : Subgroup G) [N.Normal] :
    H.index = (H.map (canonicalProjection N)).index * (H ⊓ N : Subgroup G).relIndex N ∧
    ((H ⊓ N : Subgroup G).relIndex N = 1 ↔ N ≤ H) := by
  have product := (SecondIsomorphism.normalProductByProjectionIsJoin H N).trans
    (SecondIsomorphism.normalProductPermutesByProjection H N)
  have matched := SecondIsomorphism.diamondIndicesByMatchedCosets N H (H ⊔ N) product
  change H.relIndex N = H.relIndex (H ⊔ N) at matched
  have tower := Subgroup.relIndex_mul_index (show H ≤ H ⊔ N from le_sup_left)
  rw [← matched, ← Subgroup.inf_relIndex_right] at tower
  have image : (H.map (canonicalProjection N)).index = (H ⊔ N).index := by
    rw [Subgroup.index_map, canonicalProjection_kernel,
      MonoidHom.range_eq_top_of_surjective _ (canonicalProjection_surjective N), Subgroup.index_top, mul_one]
  rw [← image, mul_comm] at tower
  refine ⟨tower.symm, ?_⟩
  rw [Subgroup.relIndex_eq_one]
  exact ⟨fun h => h.trans inf_le_left, fun h => le_inf h le_rfl⟩

theorem correspondenceCyclicSameDenominatorDifferentQuotient :
    ∃ H K : Subgroup (CRC 4 × CRC 2), Nonempty (H ≃* K) ∧
      ¬ Nonempty (((CRC 4 × CRC 2) ⧸ H) ≃* ((CRC 4 × CRC 2) ⧸ K)) :=
  SecondIsomorphism.secondIsoEqualDenominatorsCanGiveUnequalQuotients

private def crS3SingleSwap : CRS3 := Equiv.swap 0 1
private def crS3Conjugator : CRS3 := Equiv.swap 0 2
private def crS3OtherSwap : CRS3 := Equiv.swap 1 2
private def crS3TwoSet : Finset CRS3 := {1, crS3SingleSwap}
private def crS3Two : Subgroup CRS3 := crFiniteSubgroup crS3TwoSet (by decide) (by decide) (by decide)

theorem correspondenceS3RelativeNormalNotAbsolute :
    (crS3Two.subgroupOf crS3Two).Normal ∧ ¬ crS3Two.Normal ∧
    crS3Conjugator*crS3SingleSwap*crS3Conjugator⁻¹ = crS3OtherSwap ∧
    crS3OtherSwap ∉ crS3Two ∧ ¬ (crS3Two.map (canonicalProjection (⊥ : Subgroup CRS3))).Normal := by
  have conj : crS3Conjugator*crS3SingleSwap*crS3Conjugator⁻¹ = crS3OtherSwap := by decide
  have outside : crS3OtherSwap ∉ crS3Two := (by decide : crS3OtherSwap ∉ crS3TwoSet)
  have no : ¬ crS3Two.Normal := by
    intro normal
    have h := normal.conj_mem _ (by change crS3SingleSwap ∈ crS3TwoSet; decide) crS3Conjugator
    rw [conj] at h
    exact outside h
  have top : crS3Two.subgroupOf crS3Two = ⊤ := by
    apply top_unique
    exact fun x _ => x.property
  refine ⟨?_,no,conj,outside,?_⟩
  · rw [top]
    infer_instance
  · intro norm
    have upstairs := norm.comap (canonicalProjection (⊥ : Subgroup CRS3))
    have backwards : (crS3Two.map (canonicalProjection (⊥ : Subgroup CRS3))).comap
        (canonicalProjection (⊥ : Subgroup CRS3)) = crS3Two :=
      Subgroup.comap_map_eq_self (by rw [canonicalProjection_kernel]; exact bot_le)
    rw [backwards] at upstairs
    exact no upstairs

private theorem crSmallGroupCommutes {G : Type*} [Group G] [Finite G]
    (bound : Nat.card G ≤ 5) (x y : G) : x*y = y*x := by
  have pos : 0 < Nat.card G := Nat.card_pos
  have cases : Nat.card G = 1 ∨ Nat.card G = 2 ∨ Nat.card G = 3 ∨ Nat.card G = 4 ∨ Nat.card G = 5 := by omega
  have primeCyclic (p : ℕ) (hp : p.Prime) (card : Nat.card G = p) : x * y = y * x := by
    let : Fact p.Prime := ⟨hp⟩
    let : IsCyclic G := isCyclic_of_prime_card card
    exact (IsCyclic.commGroup (α := G)).mul_comm x y
  rcases cases with one | two | three | four | five
  · exact (Nat.card_eq_one_iff_unique.mp one).1.allEq _ _
  · exact primeCyclic 2 Nat.prime_two two
  · exact primeCyclic 3 Nat.prime_three three
  · by_cases orderFour : ∃ a : G, orderOf a = 4
    · obtain ⟨a, ha⟩ := orderFour
      let : IsCyclic G := isCyclic_of_orderOf_eq_card a (ha.trans four.symm)
      exact (IsCyclic.commGroup (α := G)).mul_comm x y
    · have squares (a : G) : a^2 = 1 := by
        have d : orderOf a ∣ 4 := four ▸ orderOf_dvd_natCard a
        have k_le := Nat.le_of_dvd (by decide : 0 < 4) d
        have table : ∀ i : Fin 5, i.val ∣ 4 → i.val ≠ 4 → i.val ∣ 2 := by decide
        exact orderOf_dvd_iff_pow_eq_one.mp
          (table ⟨orderOf a, Nat.lt_succ_of_le k_le⟩ d (fun h => orderFour ⟨a,h⟩))
      have selfInverse (a : G) : a⁻¹ = a :=
        mul_eq_one_iff_inv_eq.mp (by simpa only [pow_two] using squares a)
      calc
        x*y = (x*y)⁻¹ := (selfInverse _).symm
        _ = y⁻¹*x⁻¹ := mul_inv_rev _ _
        _ = y*x := by rw [selfInverse, selfInverse]
  · exact primeCyclic 5 Nat.prime_five five

theorem correspondenceNonnormalMiddleMinimum {G : Type*} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] (nontrivial : N ≠ ⊥) (M : Subgroup (G ⧸ N))
    (notNormal : ¬ M.Normal) : 12 ≤ Nat.card G := by
  have large : 6 ≤ Nat.card (G ⧸ N) := by
    by_contra falseBound
    have bound : Nat.card (G ⧸ N) ≤ 5 := by omega
    apply notNormal
    constructor
    intro m hm g
    rw [crSmallGroupCommutes bound g m, mul_assoc, mul_inv_cancel, mul_one]
    exact hm
  have two : 2 ≤ Nat.card N := by
    have pos : 0 < Nat.card N := Nat.card_pos
    have ne : Nat.card N ≠ 1 := fun h => nontrivial (Subgroup.eq_bot_of_card_eq _ h)
    omega
  have tower := N.card_mul_index
  rw [Subgroup.index_eq_card] at tower
  exact (Nat.mul_le_mul two large).trans (Nat.le_of_eq tower)

theorem correspondenceNonNormalBottomMinimum {G : Type*} [Group G] [Finite G]
    (N M : Subgroup G) (inc : N ≤ M) (middle : M.Normal)
    (_relative : (N.subgroupOf M).Normal) (notNormal : ¬ N.Normal) : 8 ≤ Nat.card G := by
  have nbot : N ≠ ⊥ := fun h => notNormal (h.symm ▸ (inferInstance : (⊥ : Subgroup G).Normal))
  have top : M ≠ ⊤ := by
    intro h
    have transfer := _relative
    subst M
    have : N.Normal := by
      constructor
      intro n hn g
      exact transfer.conj_mem ⟨n, Subgroup.mem_top n⟩ hn ⟨g, Subgroup.mem_top g⟩
    exact notNormal this
  have ne : ¬ M ≤ N := fun h => notNormal ((le_antisymm inc h).symm ▸ middle)
  have grow : 2 ≤ N.relIndex M := by
    apply Nat.succ_le_of_lt
    apply Subgroup.one_lt_index_of_ne_top
    intro h
    exact ne (Subgroup.subgroupOf_eq_top.mp h)
  have two : 2 ≤ Nat.card N := by
    have pos : 0 < Nat.card N := Nat.card_pos
    have none : Nat.card N ≠ 1 := fun h => nbot (Subgroup.eq_bot_of_card_eq _ h)
    omega
  have big : 2 ≤ M.index := Subgroup.one_lt_index_of_ne_top top
  have first := Subgroup.relIndex_mul_index inc
  have next := N.card_mul_index
  calc
    8 = 2 * (2*2) := rfl
    _ ≤ Nat.card N * (N.relIndex M * M.index) := Nat.mul_le_mul two (Nat.mul_le_mul grow big)
    _ = Nat.card G := by rw [first,next]

end GeneralNamedConsequences

end

section

section CorrespondenceExercises01And02

open AddSubgroup

private abbrev correspondenceExResidueSubgroup (n d : ℕ) :=
  zmultiples (d : ZMod n)

private theorem correspondenceExResidueMemberIffDvd (n d : ℕ) (hd : d ∣ n) (x : ℤ) :
    (x : ZMod n) ∈ correspondenceExResidueSubgroup n d ↔ (d : ℤ) ∣ x := by
  constructor
  · intro hx
    obtain ⟨k, hk⟩ := mem_zmultiples_iff.mp hx
    have same : (((d : ℤ) * k : ℤ) : ZMod n) = (x : ZMod n) := by
      simpa only [Int.cast_mul, Int.cast_natCast, zsmul_eq_mul, mul_comm] using hk
    have dd : (d : ℤ) ∣ (n : ℤ) := by exact_mod_cast hd
    have diff := dvd_trans dd ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ n).mp same)
    have multiple := dvd_mul_right (d : ℤ) k
    convert dvd_add diff multiple using 1
    ring
  · rintro ⟨k, rfl⟩
    exact mem_zmultiples_iff.mpr ⟨k, by rw [Int.cast_mul, Int.cast_natCast, zsmul_eq_mul, mul_comm]⟩

private theorem correspondenceExResidueSubgroupCard {n d : ℕ} (hn : n ≠ 0) (hd : d ∣ n) :
    Nat.card (correspondenceExResidueSubgroup n d) = n / d := by
  rw [Nat.card_zmultiples, ZMod.addOrderOf_coe d hn, Nat.gcd_eq_right hd]

private theorem correspondenceExResidueSubgroupByDivisor {n : ℕ} [NeZero n] (H : AddSubgroup (ZMod n)) :
    ∃! d : ℕ, d ∣ n ∧ H = correspondenceExResidueSubgroup n d := by
  have hdvd := AddSubgroup.card_addSubgroup_dvd_card H
  rw [Nat.card_zmod] at hdvd
  let d := n / Nat.card H
  have mul : d * Nat.card H = n := Nat.div_mul_cancel hdvd
  have dDvd : d ∣ n := ⟨Nat.card H, mul.symm⟩
  have dPos : 0 < d := Nat.pos_of_dvd_of_pos dDvd (Nat.pos_of_ne_zero (NeZero.ne n))
  have size : Nat.card H = n / d := calc
    Nat.card H = Nat.card H * d / d := (Nat.mul_div_cancel _ dPos).symm
    _ = n / d := congrArg (· / d) ((mul_comm _ _).trans mul)
  refine ⟨d, ⟨dDvd, IsAddCyclic.addSubgroup_eq_iff_card_eq.mpr
    (size.trans (correspondenceExResidueSubgroupCard (NeZero.ne n) dDvd).symm)⟩, ?_⟩
  rintro e ⟨he, eq⟩
  have eMul : (n / e) * e = n := Nat.div_mul_cancel he
  have eCard := (correspondenceExResidueSubgroupCard (NeZero.ne n) he).symm.trans
    ((congrArg (fun K : AddSubgroup (ZMod n) => Nat.card K) eq).symm)
  rw [eCard, mul_comm] at eMul
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos (eMul.trans mul.symm)

private theorem correspondenceExIndexCardAdd {G : Type*} [AddGroup G] [Finite G]
    (N : AddSubgroup G) : N.index = Nat.card G / Nat.card N :=
  N.toSubgroup.index_eq_card_div

private theorem correspondenceExImageCardAdd {G : Type*} [AddGroup G] [Finite G]
    (H N : AddSubgroup G) [N.Normal] (included : N ≤ H) :
    Nat.card (H.map (QuotientAddGroup.mk' N)) = Nat.card H / Nat.card N := by
  let f := (QuotientAddGroup.mk' N).comp H.subtype
  have ker : f.ker = N.addSubgroupOf H := by
    ext x
    change ((x.val : G) : G ⧸ N) = 0 ↔ x.val ∈ N
    exact QuotientAddGroup.eq_zero_iff _
  have range : f.range = H.map (QuotientAddGroup.mk' N) := by
    ext q
    exact ⟨fun ⟨x, e⟩ => ⟨x, x.property, e⟩, fun ⟨x, hx, e⟩ => ⟨⟨x, hx⟩, e⟩⟩
  have eq := Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).symm.toEquiv
  rw [range, ← AddSubgroup.index_eq_card, correspondenceExIndexCardAdd, ker,
    Nat.card_congr (AddSubgroup.addSubgroupOfEquivOfLe included).toEquiv] at eq
  exact eq

private abbrev correspondenceEx01N := correspondenceExResidueSubgroup 36 12
private def correspondenceEx01Table : Finset ℕ := {1, 2, 3, 4, 6, 12}

theorem correspondenceEx01ContainingIffDividesTwelve (d : ℕ) (hd : d ∣ 36) :
    correspondenceEx01N ≤ correspondenceExResidueSubgroup 36 d ↔ d ∣ 12 := by
  rw [zmultiples_le]
  exact ((correspondenceExResidueMemberIffDvd 36 d hd 12).trans (by exact_mod_cast Iff.rfl))

theorem correspondenceEx01AllSixUpstairs (H : AddSubgroup (ZMod 36)) :
    correspondenceEx01N ≤ H ↔ ∃! d : ℕ, d ∈ correspondenceEx01Table ∧
      H = correspondenceExResidueSubgroup 36 d := by
  have table : ∀ d : Fin 13, d.val ∣ 12 ↔ d.val ∈ correspondenceEx01Table := by decide
  have tableDvd (d : ℕ) : d ∣ 12 ↔ d ∈ correspondenceEx01Table := by
    constructor
    · intro hd
      exact (table ⟨d, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩).mp hd
    · intro hd
      have b : ∀ k ∈ correspondenceEx01Table, k < 13 := by decide
      exact (table ⟨d, b d hd⟩).mpr hd
  constructor
  · intro hn
    obtain ⟨d, ⟨dvd, eq⟩, unique⟩ := correspondenceExResidueSubgroupByDivisor H
    have divides := (correspondenceEx01ContainingIffDividesTwelve d dvd).mp (eq ▸ hn)
    refine ⟨d, ⟨(tableDvd d).mp divides, eq⟩, ?_⟩
    rintro e ⟨listed, eEq⟩
    exact unique e ⟨dvd_trans ((tableDvd e).mpr listed) (by decide : 12 ∣ 36), eEq⟩
  · rintro ⟨d, ⟨listed, rfl⟩, _⟩
    have dvd12 := (tableDvd d).mpr listed
    exact (correspondenceEx01ContainingIffDividesTwelve d (dvd_trans dvd12 (by decide))).mpr dvd12

theorem correspondenceEx01NCarrier :
    (correspondenceEx01N : Set (ZMod 36)) = (({0, 12, 24} : Finset (ZMod 36)) : Set (ZMod 36)) := by
  have ord : addOrderOf ((12 : ℕ) : ZMod 36) = 3 := ZMod.addOrderOf_coe 12 (by decide)
  ext x
  change x ∈ correspondenceEx01N ↔ _
  rw [mem_zmultiples_iff_mem_range_addOrderOf, ord]
  exact (by decide : ∀ x : ZMod 36, x ∈ (Finset.range 3).image (· • ((12 : ℕ) : ZMod 36)) ↔
    x ∈ ({0, 12, 24} : Finset (ZMod 36))) x

theorem correspondenceEx01OrderTable (i : Fin 6) :
    let d := (![1, 2, 3, 4, 6, 12] : Fin 6 → ℕ) i
    let H := correspondenceExResidueSubgroup 36 d
    Nat.card H = (![36, 18, 12, 9, 6, 3] : Fin 6 → ℕ) i ∧
      Nat.card (H.map (QuotientAddGroup.mk' correspondenceEx01N)) =
        (![12, 6, 4, 3, 2, 1] : Fin 6 → ℕ) i := by
  dsimp only
  let d := (![1, 2, 3, 4, 6, 12] : Fin 6 → ℕ) i
  have d12 : d ∣ 12 := (by decide : ∀ i : Fin 6, (![1, 2, 3, 4, 6, 12] : Fin 6 → ℕ) i ∣ 12) i
  have d36 : d ∣ 36 := dvd_trans d12 (by decide : 12 ∣ 36)
  have size := correspondenceExResidueSubgroupCard (by decide : (36 : ℕ) ≠ 0) d36
  have nSize : Nat.card correspondenceEx01N = 3 := correspondenceExResidueSubgroupCard
    (by decide : (36 : ℕ) ≠ 0) (by decide : (12 : ℕ) ∣ 36)
  have included := (correspondenceEx01ContainingIffDividesTwelve d d36).mpr d12
  change Nat.card (correspondenceExResidueSubgroup 36 d) = _ ∧
    Nat.card ((correspondenceExResidueSubgroup 36 d).map (QuotientAddGroup.mk' correspondenceEx01N)) = _
  rw [correspondenceExImageCardAdd _ _ included, size, nSize]
  exact (by decide : ∀ i : Fin 6, 36 / (![1, 2, 3, 4, 6, 12] : Fin 6 → ℕ) i =
    (![36, 18, 12, 9, 6, 3] : Fin 6 → ℕ) i ∧
    36 / (![1, 2, 3, 4, 6, 12] : Fin 6 → ℕ) i / 3 = (![12, 6, 4, 3, 2, 1] : Fin 6 → ℕ) i) i

private theorem correspondenceExResidueQuotientGenerator {n d : ℕ} [NeZero n] (hd : d ∣ n) :
    let Q := ZMod n ⧸ correspondenceExResidueSubgroup n d
    let a : Q := ((1 : ZMod n) : Q)
    (∀ k : ℤ, k • a = 0 ↔ (d : ℤ) ∣ k) ∧ zmultiples a = ⊤ := by
  dsimp only
  have rep (k : ℤ) : k • (((1 : ZMod n) : ZMod n ⧸ correspondenceExResidueSubgroup n d)) =
      (((k : ZMod n) : ZMod n ⧸ correspondenceExResidueSubgroup n d)) := by
    change k • (QuotientAddGroup.mk' _ 1) = QuotientAddGroup.mk' _ (k : ZMod n)
    rw [← map_zsmul, zsmul_eq_mul, mul_one]
  constructor
  · intro k
    rw [rep, QuotientAddGroup.eq_zero_iff]
    exact correspondenceExResidueMemberIffDvd n d hd k
  · apply top_unique
    intro q _
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective (correspondenceExResidueSubgroup n d) q
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective a
    exact mem_zmultiples_iff.mpr ⟨k, rep k⟩

theorem correspondenceEx01AllSixDownstairs (Q : AddSubgroup (ZMod 36 ⧸ correspondenceEx01N)) :
    ∃ d ∈ correspondenceEx01Table, Q = (correspondenceExResidueSubgroup 36 d).map
      (QuotientAddGroup.mk' correspondenceEx01N) := by
  let π := QuotientAddGroup.mk' correspondenceEx01N
  let H := Q.comap π
  have incl : correspondenceEx01N ≤ H := by
    intro x hx
    change π x ∈ Q
    rw [show π x = 0 from (QuotientAddGroup.eq_zero_iff _).mpr hx]
    exact Q.zero_mem
  obtain ⟨d, ⟨listed, eq⟩, _⟩ := (correspondenceEx01AllSixUpstairs H).mp incl
  refine ⟨d, listed, ?_⟩
  rw [← eq, AddSubgroup.map_comap_eq_self]
  exact (AddMonoidHom.range_eq_top.mpr (QuotientAddGroup.mk'_surjective correspondenceEx01N)).symm ▸ le_top

theorem correspondenceEx01QuotientOrderAndGenerator :
    Nat.card (ZMod 36 ⧸ correspondenceEx01N) = 12 ∧
    AddSubgroup.zmultiples (((1 : ZMod 36) : ZMod 36 ⧸ correspondenceEx01N)) = ⊤ := by
  refine ⟨?_, (correspondenceExResidueQuotientGenerator (by decide : 12 ∣ 36)).2⟩
  have h : Nat.card correspondenceEx01N = 3 := correspondenceExResidueSubgroupCard
    (by decide : (36 : ℕ) ≠ 0) (by decide : 12 ∣ 36)
  rw [← AddSubgroup.index_eq_card, correspondenceExIndexCardAdd, Nat.card_zmod, h]

private abbrev correspondenceEx02H := correspondenceExResidueSubgroup 48 16
private abbrev correspondenceEx02K := correspondenceExResidueSubgroup 48 4
private theorem correspondenceEx02Included : correspondenceEx02H ≤ correspondenceEx02K := by
  rw [zmultiples_le]
  exact (correspondenceExResidueMemberIffDvd 48 4 (by decide) 16).mpr (by decide)

private abbrev correspondenceEx02Image :=
  correspondenceEx02K.map (QuotientAddGroup.mk' correspondenceEx02H)

private abbrev CorrespondenceEx02Double := (ZMod 48 ⧸ correspondenceEx02H) ⧸ correspondenceEx02Image

theorem correspondenceEx02Orders :
    Nat.card (ZMod 48 ⧸ correspondenceEx02H) = 16 ∧ Nat.card correspondenceEx02Image = 4 ∧
      Nat.card CorrespondenceEx02Double = 4 := by
  have hSize : Nat.card correspondenceEx02H = 3 := correspondenceExResidueSubgroupCard
    (by decide : (48 : ℕ) ≠ 0) (by decide : (16 : ℕ) ∣ 48)
  have kSize : Nat.card correspondenceEx02K = 12 := correspondenceExResidueSubgroupCard
    (by decide : (48 : ℕ) ≠ 0) (by decide : (4 : ℕ) ∣ 48)
  have first : Nat.card (ZMod 48 ⧸ correspondenceEx02H) = 16 := by
    rw [← AddSubgroup.index_eq_card, correspondenceExIndexCardAdd, Nat.card_zmod, hSize]
  have middle : Nat.card correspondenceEx02Image = 4 := by
    rw [correspondenceExImageCardAdd _ _ correspondenceEx02Included, kSize, hSize]
  refine ⟨first, middle, ?_⟩
  rw [Nat.card_congr (QuotientAddGroup.quotientQuotientEquivQuotient _ _ correspondenceEx02Included).toEquiv,
    ← AddSubgroup.index_eq_card, correspondenceExIndexCardAdd, Nat.card_zmod, kSize]

theorem correspondenceEx02DoubleGenerator :
    let a : CorrespondenceEx02Double := ((((1 : ZMod 48) : ZMod 48 ⧸ correspondenceEx02H)) : CorrespondenceEx02Double)
    (∀ k : ℤ, k • a = 0 ↔ (4 : ℤ) ∣ k) ∧ zmultiples a = ⊤ := by
  dsimp only
  let e := QuotientAddGroup.quotientQuotientEquivQuotient _ _ correspondenceEx02Included
  let a : CorrespondenceEx02Double := ((((1 : ZMod 48) : ZMod 48 ⧸ correspondenceEx02H)) : CorrespondenceEx02Double)
  have im : e a = (((1 : ZMod 48) : ZMod 48 ⧸ correspondenceEx02K)) := rfl
  have ⟨period, gen⟩ := correspondenceExResidueQuotientGenerator (by decide : 4 ∣ 48)
  change (∀ k : ℤ, k • a = 0 ↔ (4 : ℤ) ∣ k) ∧ zmultiples a = ⊤
  constructor
  · intro k
    rw [← e.injective.eq_iff, map_zsmul, map_zero, im]
    exact period k
  · apply top_unique
    intro x _
    have mem : e x ∈ zmultiples (e a) := by rw [im, gen]; exact mem_top _
    obtain ⟨k, hk⟩ := mem_zmultiples_iff.mp mem
    exact mem_zmultiples_iff.mpr ⟨k, e.injective ((map_zsmul e _ _).trans hk)⟩

end CorrespondenceExercises01And02
section CorrespondenceExercises03And04And06And07

open Subgroup
open scoped Pointwise

private theorem correspondenceExFinsetCard {G : Type*} [Group G] (H : Subgroup G)
    (S : Finset G) (carrier : (H : Set G) = S) : Nat.card H = S.card := by
  change Nat.card (↑(H : Set G)) = _
  rw [carrier]
  exact Nat.card_eq_finsetCard S

private def correspondenceExFinsetSubgroup {G : Type*} [Group G] (S : Finset G)
    (one : 1 ∈ S) (div : ∀ a ∈ S, ∀ b ∈ S, a / b ∈ S) : Subgroup G :=
  Subgroup.ofDiv S ⟨1, one⟩ (fun a ha b hb => by
    change a * b⁻¹ ∈ S
    simpa only [div_eq_mul_inv] using div a ha b hb)

private theorem correspondenceExZpowersCarrier {G : Type*} [Group G] [Finite G] [DecidableEq G]
    (a : G) {n : ℕ} (size : orderOf a = n) :
    (zpowers a : Set G) = (Finset.range n).image (a ^ ·) := by
  ext x
  change x ∈ zpowers a ↔ x ∈ (Finset.range n).image (a ^ ·)
  rw [mem_zpowers_iff_mem_range_orderOf, size]

variable {G : Type*} [Group G]

/-- Exercise 3 identifies an element of the larger image from the coset containing it. -/
theorem correspondenceEx03ProperByCoset (H K N : Subgroup G) [N.Normal]
    (hN : N ≤ H) (proper : H < K) :
    ∃ x ∈ K, x ∉ H ∧ QuotientGroup.mk' N x ∈ K.map (QuotientGroup.mk' N) ∧
      QuotientGroup.mk' N x ∉ H.map (QuotientGroup.mk' N) := by
  have notLe : ¬ K ≤ H := not_le_of_gt proper
  obtain ⟨x, hx, notH⟩ := Set.not_subset.mp notLe
  refine ⟨x, hx, notH, ⟨x, hx, rfl⟩, ?_⟩
  rintro ⟨h, hh, eq⟩
  have sameCoset : h • (N : Set G) = x • (N : Set G) :=
    (leftCoset_eq_iff N).mpr (QuotientGroup.eq.mp eq)
  have xOwn : x ∈ x • (N : Set G) := ⟨1, N.one_mem, mul_one _⟩
  have inCoset : x ∈ h • (N : Set G) := sameCoset.symm ▸ xOwn
  obtain ⟨n, hn, rfl⟩ := inCoset
  exact notH (H.mul_mem hh (hN hn))

theorem correspondenceEx03ImageStrict (H K N : Subgroup G) [N.Normal]
    (hN : N ≤ H) (proper : H < K) : H.map (QuotientGroup.mk' N) < K.map (QuotientGroup.mk' N) := by
  apply lt_of_le_of_ne (Subgroup.map_mono proper.le)
  intro eq
  obtain ⟨x, _, _, member, absent⟩ := correspondenceEx03ProperByCoset H K N hN proper
  exact absent (eq.symm ▸ member)

private abbrev CorrespondenceExD4 := DihedralGroup 4
private def correspondenceExD4r : CorrespondenceExD4 := DihedralGroup.r 1
private def correspondenceExD4s : CorrespondenceExD4 := DihedralGroup.sr 0
private abbrev correspondenceExD4Z := center CorrespondenceExD4
private abbrev correspondenceExD4H := zpowers correspondenceExD4s
private def correspondenceExD4ZSet : Finset CorrespondenceExD4 := {1, correspondenceExD4r ^ 2}
private def correspondenceExD4HSet : Finset CorrespondenceExD4 := {1, correspondenceExD4s}
private def correspondenceExD4KSet : Finset CorrespondenceExD4 :=
  {1, correspondenceExD4r ^ 2, correspondenceExD4s, correspondenceExD4r ^ 2 * correspondenceExD4s}
private def correspondenceExD4K : Subgroup CorrespondenceExD4 :=
  correspondenceExFinsetSubgroup correspondenceExD4KSet (by decide)
    (by decide : ∀ a ∈ correspondenceExD4KSet, ∀ b ∈ correspondenceExD4KSet, a / b ∈ correspondenceExD4KSet)

private theorem correspondenceExD4CentreCarrier :
    (correspondenceExD4Z : Set CorrespondenceExD4) = correspondenceExD4ZSet := by
  exact Set.ext fun x => mem_center_iff.trans
    ((by decide : ∀ x : CorrespondenceExD4, (∀ y : CorrespondenceExD4, y * x = x * y) ↔
      x ∈ correspondenceExD4ZSet) x)

private theorem correspondenceExD4HCarrier :
    (correspondenceExD4H : Set CorrespondenceExD4) = correspondenceExD4HSet :=
  (correspondenceExZpowersCarrier _ (DihedralGroup.orderOf_sr 0)).trans
    (congrArg (fun S : Finset CorrespondenceExD4 => (S : Set CorrespondenceExD4)) (by decide))

theorem correspondenceEx03D4Collapse :
    correspondenceExD4H < correspondenceExD4K ∧ ¬ correspondenceExD4Z ≤ correspondenceExD4H ∧
    (correspondenceExD4H : Set CorrespondenceExD4) * ↑correspondenceExD4Z = ↑correspondenceExD4K ∧
    (correspondenceExD4K : Set CorrespondenceExD4) * ↑correspondenceExD4Z = ↑correspondenceExD4K ∧
    ((correspondenceExD4H.map (QuotientGroup.mk' correspondenceExD4Z)) :
        Set (CorrespondenceExD4 ⧸ correspondenceExD4Z)) =
      {1, (correspondenceExD4s : CorrespondenceExD4 ⧸ correspondenceExD4Z)} ∧
    correspondenceExD4H.map (QuotientGroup.mk' correspondenceExD4Z) =
      correspondenceExD4K.map (QuotientGroup.mk' correspondenceExD4Z) ∧
    ((correspondenceExD4r ^ 2 : CorrespondenceExD4) : CorrespondenceExD4 ⧸ correspondenceExD4Z) = 1 := by
  have nZ : correspondenceExD4r ^ 2 ∈ correspondenceExD4Z := by
    change correspondenceExD4r ^ 2 ∈ (correspondenceExD4Z : Set CorrespondenceExD4)
    rw [correspondenceExD4CentreCarrier]
    decide
  have nNotH : correspondenceExD4r ^ 2 ∉ correspondenceExD4H := by
    change correspondenceExD4r ^ 2 ∉ (correspondenceExD4H : Set CorrespondenceExD4)
    rw [correspondenceExD4HCarrier]
    decide
  have nK : correspondenceExD4r ^ 2 ∈ correspondenceExD4K :=
    (by decide : correspondenceExD4r ^ 2 ∈ correspondenceExD4KSet)
  have hK : correspondenceExD4H ≤ correspondenceExD4K := by
    intro x hx
    change x ∈ (correspondenceExD4H : Set CorrespondenceExD4) at hx
    rw [correspondenceExD4HCarrier] at hx
    exact (by decide : correspondenceExD4HSet ⊆ correspondenceExD4KSet) hx
  have hProd : (correspondenceExD4H : Set CorrespondenceExD4) * ↑correspondenceExD4Z =
      ↑correspondenceExD4K := by
    rw [correspondenceExD4HCarrier, correspondenceExD4CentreCarrier, ← Finset.coe_mul]
    exact congrArg (fun S : Finset CorrespondenceExD4 => (S : Set CorrespondenceExD4))
      (by decide : correspondenceExD4HSet * correspondenceExD4ZSet = correspondenceExD4KSet)
  have kProd : (correspondenceExD4K : Set CorrespondenceExD4) * ↑correspondenceExD4Z =
      ↑correspondenceExD4K := by
    rw [correspondenceExD4CentreCarrier]
    change (↑correspondenceExD4KSet : Set CorrespondenceExD4) * ↑correspondenceExD4ZSet = ↑correspondenceExD4KSet
    rw [← Finset.coe_mul]
    exact congrArg (fun S : Finset CorrespondenceExD4 => (S : Set CorrespondenceExD4))
      (by decide : correspondenceExD4KSet * correspondenceExD4ZSet = correspondenceExD4KSet)
  refine ⟨lt_of_le_of_ne hK (fun e => nNotH (e.symm ▸ nK)), fun h => nNotH (h nZ),
    hProd, kProd, ?_, ?_, (QuotientGroup.eq_one_iff _).mpr nZ⟩
  · rw [Subgroup.coe_map, correspondenceExD4HCarrier]
    simp [correspondenceExD4HSet]
  · apply le_antisymm (Subgroup.map_mono hK)
    rintro q ⟨x, hx, rfl⟩
    change x ∈ (correspondenceExD4K : Set CorrespondenceExD4) at hx
    rw [← hProd] at hx
    obtain ⟨h, hh, n, hn, rfl⟩ := hx
    refine ⟨h, hh, ?_⟩
    rw [map_mul, show QuotientGroup.mk' correspondenceExD4Z n = 1 from (QuotientGroup.eq_one_iff _).mpr hn,
      mul_one]

theorem correspondenceEx03SmallerC2Collapse :
    let G := Multiplicative (ZMod 2)
    let N := (⊤ : Subgroup G)
    (⊥ : Subgroup G) < ⊤ ∧ (⊥ : Subgroup G).map (QuotientGroup.mk' N) =
      (⊤ : Subgroup G).map (QuotientGroup.mk' N) := by
  dsimp only
  constructor
  · exact bot_lt_top
  · apply le_antisymm (Subgroup.map_mono bot_le)
    rintro _ ⟨x, _, rfl⟩
    exact ⟨1, Subgroup.one_mem _, by
      rw [map_one]; exact ((QuotientGroup.eq_one_iff x).mpr (Subgroup.mem_top x)).symm⟩

theorem correspondenceEx04ImageOrderDivides (N H : Subgroup G) [N.Normal] [Finite G] :
    Nat.card (H.map (QuotientGroup.mk' N)) ∣ Nat.card (G ⧸ N) :=
  (H.map (QuotientGroup.mk' N)).card_subgroup_dvd_card

theorem correspondenceEx04LiftNormal (N H : Subgroup G) [N.Normal] (included : N ≤ H)
    (h : (H.map (QuotientGroup.mk' N)).Normal) : H.Normal := by
  have lift := h.comap (QuotientGroup.mk' N)
  rwa [Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_eq_left.mpr included] at lift

private abbrev CorrespondenceExV4 := Multiplicative (ZMod 2 × ZMod 2)
private def correspondenceExV4a : CorrespondenceExV4 := Multiplicative.ofAdd (1, 0)
private abbrev correspondenceExV4N := zpowers correspondenceExV4a

theorem correspondenceEx04CyclicQuotientOfV4 :
    Nat.card (CorrespondenceExV4 ⧸ correspondenceExV4N) = 2 ∧
    IsCyclic (CorrespondenceExV4 ⧸ correspondenceExV4N) ∧ ¬ IsCyclic CorrespondenceExV4 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have whole : Nat.card CorrespondenceExV4 = 4 := by
    change Nat.card (ZMod 2 × ZMod 2) = 4
    rw [Nat.card_prod, Nat.card_zmod]
  have size : Nat.card correspondenceExV4N = 2 :=
    (Nat.card_zpowers _).trans (orderOf_eq_prime (by decide) (by decide))
  have quotient : Nat.card (CorrespondenceExV4 ⧸ correspondenceExV4N) = 2 := by
    rw [← Subgroup.index_eq_card, Subgroup.index_eq_card_div, whole, size]
  refine ⟨quotient, isCyclic_of_prime_card quotient, ?_⟩
  intro hc
  obtain ⟨x, four⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp hc
  have two : x ^ 2 = 1 := by
    change (2 : ℕ) • x.toAdd = (0 : ZMod 2 × ZMod 2)
    apply Prod.ext
    · change (2 : ℕ) • x.toAdd.1 = (0 : ZMod 2)
      rw [nsmul_eq_mul, ZMod.natCast_self 2, zero_mul]
    · change (2 : ℕ) • x.toAdd.2 = (0 : ZMod 2)
      rw [nsmul_eq_mul, ZMod.natCast_self 2, zero_mul]
  have div2 := orderOf_dvd_of_pow_eq_one two
  rw [four, whole] at div2
  exact (by decide : ¬ (4 : ℕ) ∣ 2) div2

private abbrev CorrespondenceExS3 := Equiv.Perm (Fin 3)
private abbrev correspondenceExS3A3 := alternatingGroup (Fin 3)
private def correspondenceExS3t12 : CorrespondenceExS3 := Equiv.swap 0 1
private def correspondenceExS3t13 : CorrespondenceExS3 := Equiv.swap 0 2
private def correspondenceExS3cycle : CorrespondenceExS3 := Equiv.swap 0 1 * Equiv.swap 1 2

theorem correspondenceEx04S3AbelianByAbelianWitness :
    Nat.card correspondenceExS3A3 = 3 ∧ IsCyclic correspondenceExS3A3 ∧
    Nat.card (CorrespondenceExS3 ⧸ correspondenceExS3A3) = 2 ∧
    IsCyclic (CorrespondenceExS3 ⧸ correspondenceExS3A3) ∧
    correspondenceExS3t12 * correspondenceExS3t13 = correspondenceExS3cycle⁻¹ ∧
    correspondenceExS3t13 * correspondenceExS3t12 = correspondenceExS3cycle ∧
    ¬ IsMulCommutative CorrespondenceExS3 := by
  have three : Nat.card correspondenceExS3A3 = 3 := by rw [Nat.card_eq_fintype_card]; decide
  have six : Nat.card CorrespondenceExS3 = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; decide
  have qCard : Nat.card (CorrespondenceExS3 ⧸ correspondenceExS3A3) = 2 := by
    rw [← Subgroup.index_eq_card, Subgroup.index_eq_card_div, six, three]
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨three, isCyclic_of_prime_card three, qCard, isCyclic_of_prime_card qCard, by decide, by decide, ?_⟩
  intro hc
  exact (by decide : correspondenceExS3t12 * correspondenceExS3t13 ≠
    correspondenceExS3t13 * correspondenceExS3t12) (hc.is_comm.comm _ _)

private def correspondenceExCosetUnion (N : Subgroup G) [N.Normal] (S : Set (G ⧸ N)) : Set G :=
  {x | ∃ a : G, (a : G ⧸ N) ∈ S ∧ x ∈ a • (N : Set G)}

theorem correspondenceEx06UniqueCoset (N : Subgroup G) [N.Normal] (x : G) :
    x ∈ x • (N : Set G) ∧ ∀ a : G, x ∈ a • (N : Set G) → (a : G ⧸ N) = x := by
  refine ⟨⟨1, N.one_mem, mul_one _⟩, fun a mem => ?_⟩
  exact QuotientGroup.eq.mpr ((mem_leftCoset_iff a).mp mem)

theorem correspondenceEx06UnionMembership (N : Subgroup G) [N.Normal] (S : Set (G ⧸ N))
    (x : G) : x ∈ correspondenceExCosetUnion N S ↔ (x : G ⧸ N) ∈ S := by
  have B := correspondenceEx06UniqueCoset N x
  exact ⟨fun ⟨a, aS, coset⟩ => B.2 a coset ▸ aS, fun hx => ⟨x, hx, B.1⟩⟩

/-- Exercise 6 establishes the criterion for the union, then uses the one-step subgroup test. -/
def correspondenceEx06ByOneStep (N : Subgroup G) [N.Normal] (S : Subgroup (G ⧸ N)) :
    {K : Subgroup G // (K : Set G) = correspondenceExCosetUnion N S ∧
      N ≤ K ∧ K.map (QuotientGroup.mk' N) = S} := by
  let U := correspondenceExCosetUnion N S
  have A (x : G) : x ∈ U ↔ (x : G ⧸ N) ∈ S := correspondenceEx06UnionMembership N S x
  have C : (N : Set G) ⊆ U := by
    intro h hh
    apply (A h).mpr
    rw [(QuotientGroup.eq_one_iff h).mpr hh]
    exact S.one_mem
  have D (x y : G) : x ∈ U → y ∈ U → x * y⁻¹ ∈ U := by
    intro hx hy
    apply (A _).mpr
    change (QuotientGroup.mk' N) (x * y⁻¹) ∈ S
    rw [map_mul, map_inv]
    exact S.mul_mem ((A x).mp hx) (S.inv_mem ((A y).mp hy))
  let K := Subgroup.ofDiv U ⟨1, C N.one_mem⟩ (fun x hx y hy => D x y hx hy)
  refine ⟨K, ⟨rfl, C, ?_⟩⟩
  ext q
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (A x).mp hx
  · intro hq
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N q
    exact ⟨x, (A x).mpr hq, rfl⟩

theorem correspondenceEx06NonidentityCosetOmitsIdentity (N : Subgroup G) {a : G} (out : a ∉ N) :
    (1 : G) ∉ a • (N : Set G) := by
  intro h
  have hin := (mem_leftCoset_iff a).mp h
  rw [mul_one] at hin
  exact out (by simpa only [inv_inv] using N.inv_mem hin)

/-- Exercise 7 supplies the missing product step using the representatives. -/
theorem correspondenceEx07MissingProduct (N : Subgroup G) [N.Normal] (S : Subgroup (G ⧸ N))
    {x y : G} (hx : x ∈ correspondenceExCosetUnion N S) (hy : y ∈ correspondenceExCosetUnion N S) :
    x * y ∈ correspondenceExCosetUnion N S := by
  apply (correspondenceEx06UnionMembership N S _).mpr
  change QuotientGroup.mk' N (x * y) ∈ S
  rw [map_mul]
  exact S.mul_mem ((correspondenceEx06UnionMembership N S x).mp hx)
    ((correspondenceEx06UnionMembership N S y).mp hy)

def correspondenceEx07BySeparateProductAndInverse (N : Subgroup G) [N.Normal] (S : Subgroup (G ⧸ N)) :
    Subgroup G where
  carrier := correspondenceExCosetUnion N S
  one_mem' := (correspondenceEx06UnionMembership N S 1).mpr S.one_mem
  mul_mem' := correspondenceEx07MissingProduct N S
  inv_mem' {x} hx := by
    apply (correspondenceEx06UnionMembership N S _).mpr
    change QuotientGroup.mk' N x⁻¹ ∈ S
    rw [map_inv]
    exact S.inv_mem ((correspondenceEx06UnionMembership N S x).mp hx)

theorem correspondenceEx06And07UnionWitness :
    let U : Set ℤ := {x | (x : ZMod 4) = 0 ∨ (x : ZMod 4) = 1}
    (AddSubgroup.zmultiples (4 : ℤ) : Set ℤ) ⊆ U ∧ (1 : ℤ) ∈ U ∧ (1 + 1 : ℤ) ∉ U := by
  dsimp only
  refine ⟨?_, Or.inr rfl, ?_⟩
  · rintro x ⟨k, rfl⟩
    left
    change (((k • (4 : ℤ)) : ℤ) : ZMod 4) = 0
    rw [Int.zsmul_eq_mul, Int.cast_mul, (ZMod.intCast_zmod_eq_zero_iff_dvd 4 4).mpr dvd_rfl,
      mul_zero]
  · change ¬ ((2 : ZMod 4) = 0 ∨ (2 : ZMod 4) = 1)
    decide

end CorrespondenceExercises03And04And06And07
section CorrespondenceExercise05

open Subgroup
open scoped Pointwise

private abbrev CorrespondenceExS4 := Equiv.Perm (Fin 4)
private def correspondenceExS4VSet : Finset CorrespondenceExS4 :=
  {1, Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.swap 0 2 * Equiv.swap 1 3, Equiv.swap 0 3 * Equiv.swap 1 2}

private def correspondenceExS4V : Subgroup CorrespondenceExS4 :=
  correspondenceExFinsetSubgroup correspondenceExS4VSet (by decide)
    (by decide : ∀ a ∈ correspondenceExS4VSet, ∀ b ∈ correspondenceExS4VSet, a / b ∈ correspondenceExS4VSet)

private instance : correspondenceExS4V.Normal :=
  ⟨(by decide : ∀ a ∈ correspondenceExS4VSet, ∀ b : CorrespondenceExS4, b * a * b⁻¹ ∈ correspondenceExS4VSet)⟩

private abbrev CorrespondenceExS4Q := CorrespondenceExS4 ⧸ correspondenceExS4V
private abbrev correspondenceExS4π := QuotientGroup.mk' correspondenceExS4V

private theorem correspondenceExS4Card : Nat.card CorrespondenceExS4 = 24 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; decide

private theorem correspondenceExS3Card : Nat.card CorrespondenceExS3 = 6 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; decide

theorem correspondenceEx05QuotientOrder : Nat.card CorrespondenceExS4Q = 6 := by
  have vSize : Nat.card correspondenceExS4V = 4 :=
    (correspondenceExFinsetCard _ correspondenceExS4VSet rfl).trans (by decide)
  rw [← Subgroup.index_eq_card, Subgroup.index_eq_card_div, correspondenceExS4Card, vSize]

private def correspondenceExS4Cycle : CorrespondenceExS4 := Equiv.swap 0 1 * Equiv.swap 1 2
private def correspondenceExS4t12 : CorrespondenceExS4 := Equiv.swap 0 1
private def correspondenceExS4t13 : CorrespondenceExS4 := Equiv.swap 0 2
private def correspondenceExS4t14 : CorrespondenceExS4 := Equiv.swap 0 3

theorem correspondenceEx05QuotientNotAbelianByCosets :
    correspondenceExS4t12 * correspondenceExS4t13 = correspondenceExS4Cycle⁻¹ ∧
    correspondenceExS4t13 * correspondenceExS4t12 = correspondenceExS4Cycle ∧
    correspondenceExS4π correspondenceExS4t12 * correspondenceExS4π correspondenceExS4t13 ≠
      correspondenceExS4π correspondenceExS4t13 * correspondenceExS4π correspondenceExS4t12 := by
  have forward : correspondenceExS4t12 * correspondenceExS4t13 = correspondenceExS4Cycle⁻¹ := by decide
  have backward : correspondenceExS4t13 * correspondenceExS4t12 = correspondenceExS4Cycle := by decide
  refine ⟨forward, backward, ?_⟩
  intro eq
  rw [← map_mul, ← map_mul, forward, backward] at eq
  have prod : correspondenceExS4Cycle⁻¹⁻¹ * correspondenceExS4Cycle =
      correspondenceExS4Cycle⁻¹ := by decide
  have m : correspondenceExS4Cycle⁻¹⁻¹ * correspondenceExS4Cycle ∈ correspondenceExS4V :=
    QuotientGroup.eq.mp eq
  rw [prod] at m
  exact (by decide : correspondenceExS4Cycle⁻¹ ∉ correspondenceExS4VSet) m

private def correspondenceExExtendS3 (p : CorrespondenceExS3) : CorrespondenceExS4 :=
  (finSumFinEquiv : Fin 3 ⊕ Fin 1 ≃ Fin 4).permCongr (Equiv.sumCongr p (Equiv.refl _))

private def correspondenceExExtendS3Hom : CorrespondenceExS3 →* CorrespondenceExS4 where
  toFun := correspondenceExExtendS3
  map_one' := by decide
  map_mul' x y :=
    (by decide : ∀ x y, correspondenceExExtendS3 (x*y) = correspondenceExExtendS3 x * correspondenceExExtendS3 y) x y

private theorem correspondenceEx05FixIntersection (x : CorrespondenceExS4)
    (hx : x 3 = 3) (mem : x ∈ correspondenceExS4V) : x = 1 :=
  (by decide : ∀ g : CorrespondenceExS4, g 3 = 3 → g ∈ correspondenceExS4VSet → g = 1) x hx mem

private noncomputable def correspondenceEx05S3IsQuotient :
    CorrespondenceExS3 ≃* CorrespondenceExS4Q := by
  let f := correspondenceExS4π.comp correspondenceExExtendS3Hom
  have fix : ∀ x : CorrespondenceExS3, correspondenceExExtendS3 x 3 = 3 := by decide
  have injExt : ∀ x y : CorrespondenceExS3, correspondenceExExtendS3 x = correspondenceExExtendS3 y → x = y := by decide
  have inj : Function.Injective f := by
    intro x y he
    have mem : (correspondenceExExtendS3 x)⁻¹ * correspondenceExExtendS3 y ∈ correspondenceExS4V :=
      QuotientGroup.eq.mp he
    have fixes : ((correspondenceExExtendS3 x)⁻¹ * correspondenceExExtendS3 y) 3 = 3 := by
      change (correspondenceExExtendS3 x).symm (correspondenceExExtendS3 y 3) = 3
      rw [fix y]
      exact (correspondenceExExtendS3 x).symm_apply_eq.mpr (fix x).symm
    exact injExt x y (inv_mul_eq_one.mp (correspondenceEx05FixIntersection _ fixes mem))
  let _ := Fintype.ofFinite CorrespondenceExS4Q
  have equal : Fintype.card CorrespondenceExS3 = Fintype.card CorrespondenceExS4Q := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, correspondenceExS3Card,
      correspondenceEx05QuotientOrder]
  exact MulEquiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj, equal⟩)

private def correspondenceEx05S3Table (i : Fin 6) : Finset CorrespondenceExS3 :=
  ![{1}, {1, Equiv.swap 0 1}, {1, Equiv.swap 0 2}, {1, Equiv.swap 1 2},
    {1, correspondenceExS3cycle, correspondenceExS3cycle⁻¹}, Finset.univ] i

private def correspondenceEx05S3Group (i : Fin 6) : Subgroup CorrespondenceExS3 :=
  correspondenceExFinsetSubgroup (correspondenceEx05S3Table i)
    ((by decide : ∀ i, 1 ∈ correspondenceEx05S3Table i) i)
    ((by decide : ∀ i, ∀ a ∈ correspondenceEx05S3Table i, ∀ b ∈ correspondenceEx05S3Table i,
      a / b ∈ correspondenceEx05S3Table i) i)

set_option maxHeartbeats 900000 in
set_option maxRecDepth 4096 in
private theorem correspondenceEx05ListS3 (H : Subgroup CorrespondenceExS3) :
    ∃! i : Fin 6, H = correspondenceEx05S3Group i := by
  have tab : ∀ S ∈ (Finset.univ : Finset CorrespondenceExS3).powerset,
      1 ∈ S → (∀ a ∈ S, ∀ b ∈ S, a / b ∈ S) → ∃ i : Fin 6, S = correspondenceEx05S3Table i := by
    decide
  classical
  let S := (H : Set CorrespondenceExS3).toFinset
  obtain ⟨i, eq⟩ := tab S (Finset.mem_powerset.mpr (Finset.subset_univ _))
    (Set.mem_toFinset.mpr H.one_mem)
    (fun a ha b hb => Set.mem_toFinset.mpr (H.div_mem (Set.mem_toFinset.mp ha) (Set.mem_toFinset.mp hb)))
  have carrier : (H : Set CorrespondenceExS3) = (S : Set CorrespondenceExS3) := (Set.coe_toFinset _).symm
  have same : H = correspondenceEx05S3Group i :=
    SetLike.coe_injective (carrier.trans (congrArg (fun S : Finset CorrespondenceExS3 => (S : Set CorrespondenceExS3)) eq))
  refine ⟨i, same, fun j hj => ?_⟩
  have different : ∀ i j : Fin 6, correspondenceEx05S3Table i = correspondenceEx05S3Table j → i = j := by decide
  apply different
  exact Finset.coe_injective (congrArg (fun K : Subgroup CorrespondenceExS3 => (K : Set CorrespondenceExS3))
    (hj.symm.trans same))

private theorem correspondenceEx05S3NormalRows (i : Fin 6) :
    (correspondenceEx05S3Group i).Normal ↔ i = 0 ∨ i = 4 ∨ i = 5 := by
  have tab : ∀ i : Fin 6, (∀ a ∈ correspondenceEx05S3Table i, ∀ b : CorrespondenceExS3,
      b * a * b⁻¹ ∈ correspondenceEx05S3Table i) ↔ i = 0 ∨ i = 4 ∨ i = 5 := by decide
  exact ⟨fun h => (tab i).mp h.conj_mem, fun h => ⟨(tab i).mpr h⟩⟩

private noncomputable def correspondenceEx05Downstairs (i : Fin 6) : Subgroup CorrespondenceExS4Q :=
  (correspondenceEx05S3Group i).map correspondenceEx05S3IsQuotient.toMonoidHom

private noncomputable def correspondenceEx05Upstairs (i : Fin 6) : Subgroup CorrespondenceExS4 :=
  (correspondenceEx05Downstairs i).comap correspondenceExS4π

private def correspondenceEx05LiftTable (i : Fin 6) : Finset CorrespondenceExS4 :=
  ![correspondenceExS4VSet,
    correspondenceExS4VSet ∪ correspondenceExS4VSet.image (correspondenceExS4t12 * ·),
    correspondenceExS4VSet ∪ correspondenceExS4VSet.image (correspondenceExS4t13 * ·),
    correspondenceExS4VSet ∪ correspondenceExS4VSet.image (correspondenceExS4t14 * ·),
    Finset.univ.filter (fun x => Equiv.Perm.sign x = 1), Finset.univ] i

theorem correspondenceEx05LiftCarriers (i : Fin 6) :
    (correspondenceEx05Upstairs i : Set CorrespondenceExS4) = correspondenceEx05LiftTable i := by
  have table : ∀ i : Fin 6, ∀ x : CorrespondenceExS4,
      (∃ p ∈ correspondenceEx05S3Table i, (correspondenceExExtendS3 p)⁻¹ * x ∈ correspondenceExS4VSet) ↔
      x ∈ correspondenceEx05LiftTable i := by decide
  ext x
  change (∃ p ∈ correspondenceEx05S3Table i,
    correspondenceExS4π (correspondenceExExtendS3 p) = correspondenceExS4π x) ↔ x ∈ correspondenceEx05LiftTable i
  simp_rw [show ∀ a b : CorrespondenceExS4, correspondenceExS4π a = correspondenceExS4π b ↔
    a⁻¹ * b ∈ correspondenceExS4VSet from fun _ _ => QuotientGroup.eq]
  exact table i x

theorem correspondenceEx05ExactlyTheSixLifts (H : Subgroup CorrespondenceExS4) :
    correspondenceExS4V ≤ H ↔ ∃! i : Fin 6, H = correspondenceEx05Upstairs i := by
  let e := correspondenceEx05S3IsQuotient
  let b := QuotientGroup.comapMk'OrderIso correspondenceExS4V
  constructor
  · intro hn
    let H' := e.mapSubgroup.symm (b.symm ⟨H, hn⟩)
    obtain ⟨i, he, unique⟩ := correspondenceEx05ListS3 H'
    have h' : (b.symm ⟨H, hn⟩) = correspondenceEx05Downstairs i :=
      (e.mapSubgroup.apply_symm_apply _).symm.trans (congrArg e.mapSubgroup he)
    have h : H = correspondenceEx05Upstairs i := by
      have := congrArg (fun A : Subgroup CorrespondenceExS4Q => (b A).val) h'
      rw [OrderIso.apply_symm_apply] at this
      exact this
    refine ⟨i, h, fun j hj => ?_⟩
    apply unique
    change e.mapSubgroup.symm (b.symm ⟨H, hn⟩) = _
    have hh : (⟨H, hn⟩ : Set.Ici correspondenceExS4V) = b (correspondenceEx05Downstairs j) := Subtype.ext hj
    rw [hh, OrderIso.symm_apply_apply]
    exact e.mapSubgroup.symm_apply_apply (correspondenceEx05S3Group j)
  · rintro ⟨i, rfl, _⟩
    exact (b (correspondenceEx05Downstairs i)).property

theorem correspondenceEx05IndicesAndNormality (i : Fin 6) :
    (correspondenceEx05Upstairs i).index = (![6, 3, 3, 3, 2, 1] : Fin 6 → ℕ) i ∧
    ((correspondenceEx05Upstairs i).Normal ↔ i = 0 ∨ i = 4 ∨ i = 5) := by
  have index : (correspondenceEx05Upstairs i).index = (![6, 3, 3, 3, 2, 1] : Fin 6 → ℕ) i := by
    calc
      (correspondenceEx05Upstairs i).index = (correspondenceEx05Downstairs i).index :=
        Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective correspondenceExS4V)
      _ = (correspondenceEx05S3Group i).index :=
        Subgroup.index_map_equiv _ correspondenceEx05S3IsQuotient
      _ = _ := by
        rw [Subgroup.index_eq_card_div, correspondenceExS3Card,
          correspondenceExFinsetCard _ (correspondenceEx05S3Table i) rfl]
        exact (by decide : ∀ i : Fin 6, 6 / (correspondenceEx05S3Table i).card =
          (![6, 3, 3, 3, 2, 1] : Fin 6 → ℕ) i) i
  have f := QuotientGroup.mk'_surjective correspondenceExS4V
  have onto := correspondenceEx05S3IsQuotient.surjective
  refine ⟨index, ?_⟩
  constructor
  · intro normal
    have down := normal.map correspondenceExS4π f
    have eq : (correspondenceEx05Upstairs i).map correspondenceExS4π = correspondenceEx05Downstairs i :=
      Subgroup.map_comap_eq_self ((MonoidHom.range_eq_top.mpr f).symm ▸ le_top)
    rw [eq] at down
    have smallest := down.comap correspondenceEx05S3IsQuotient.toMonoidHom
    rw [correspondenceEx05Downstairs, Subgroup.comap_map_eq,
      (MonoidHom.ker_eq_bot_iff _).mpr correspondenceEx05S3IsQuotient.injective, sup_bot_eq] at smallest
    exact (correspondenceEx05S3NormalRows i).mp smallest
  · intro normal
    have lifted := (correspondenceEx05S3NormalRows i).mpr normal
    exact (lifted.map correspondenceEx05S3IsQuotient.toMonoidHom onto).comap _

theorem correspondenceEx05NamedOrderEightCarrier :
    (correspondenceEx05Upstairs 1 : Set CorrespondenceExS4) =
      (({1, Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.swap 0 2 * Equiv.swap 1 3,
        Equiv.swap 0 3 * Equiv.swap 1 2, Equiv.swap 0 1, Equiv.swap 2 3,
        Equiv.swap 0 2 * Equiv.swap 2 1 * Equiv.swap 1 3,
        Equiv.swap 0 3 * Equiv.swap 3 1 * Equiv.swap 1 2} : Finset CorrespondenceExS4) :
          Set CorrespondenceExS4) := by
  exact (correspondenceEx05LiftCarriers 1).trans
    (congrArg (fun S : Finset CorrespondenceExS4 => (S : Set CorrespondenceExS4)) (by decide))

end CorrespondenceExercise05
section CorrespondenceExercise08

open Subgroup
open scoped Pointwise

variable {G : Type*} [Group G]

/-- Exercise 8 compares the representative equality on the two quotients. -/
theorem correspondenceEx08WellDefinedIffIncluded (N M : Subgroup G) [N.Normal] [M.Normal] :
    (∃ f : G ⧸ N → G ⧸ M, ∀ a : G, f (a : G ⧸ N) = (a : G ⧸ M)) ↔ N ≤ M := by
  constructor
  · rintro ⟨f, onReps⟩ x hx
    have same : ((1 : G) : G ⧸ N) = (x : G ⧸ N) := QuotientGroup.eq.mpr (by simpa using hx)
    have values := congrArg f same
    rw [onReps, onReps] at values
    simpa using (QuotientGroup.eq.mp values : (1 : G)⁻¹ * x ∈ M)
  · intro inc
    let f : G ⧸ N → G ⧸ M := Quotient.lift (fun a : G => (a : G ⧸ M)) (fun a b eq =>
      QuotientGroup.eq.mpr (inc (QuotientGroup.eq.mp (Quotient.sound eq))))
    exact ⟨f, fun _ => rfl⟩

noncomputable def correspondenceEx08CorrectedThird (N M : Subgroup G) [N.Normal] [M.Normal] :
    (G ⧸ N) ⧸ (M ⊔ N : Subgroup G).map (QuotientGroup.mk' N) ≃* G ⧸ (M ⊔ N : Subgroup G) :=
  QuotientGroup.quotientQuotientEquivQuotient _ _ le_sup_right

theorem correspondenceEx08CorrectedThird_apply (N M : Subgroup G) [N.Normal] [M.Normal] (a : G) :
    correspondenceEx08CorrectedThird N M ((a : G ⧸ N) :
      (G ⧸ N) ⧸ (M ⊔ N : Subgroup G).map (QuotientGroup.mk' N)) = (a : G ⧸ (M ⊔ N : Subgroup G)) :=
  rfl

private abbrev CorrespondenceExC6 := Multiplicative (ZMod 6)
private def correspondenceEx08a : CorrespondenceExC6 := Multiplicative.ofAdd 1
private abbrev correspondenceEx08M := zpowers (correspondenceEx08a ^ 2)
private abbrev correspondenceEx08N := zpowers (correspondenceEx08a ^ 3)

theorem correspondenceEx08C6Counterexample :
    let M := correspondenceEx08M
    let N := correspondenceEx08N
    ((1 : CorrespondenceExC6) : CorrespondenceExC6 ⧸ N) = (correspondenceEx08a ^ 3 : CorrespondenceExC6) ∧
    ((1 : CorrespondenceExC6) : CorrespondenceExC6 ⧸ M) ≠ (correspondenceEx08a ^ 3 : CorrespondenceExC6) ∧
    M ⊔ N = ⊤ ∧
    Nat.card ((CorrespondenceExC6 ⧸ N) ⧸ (M ⊔ N : Subgroup CorrespondenceExC6).map (QuotientGroup.mk' N)) = 1 ∧
    Nat.card (CorrespondenceExC6 ⧸ M) = 2 := by
  dsimp only
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have mOrd : orderOf (correspondenceEx08a ^ 2) = 3 := orderOf_eq_prime (by decide) (by decide)
  have notM : correspondenceEx08a ^ 3 ∉ correspondenceEx08M := by
    rw [mem_zpowers_iff_mem_range_orderOf, mOrd]
    decide
  have both : correspondenceEx08M ⊔ correspondenceEx08N = ⊤ := by
    have h₂ : correspondenceEx08a ^ 2 ∈ correspondenceEx08M ⊔ correspondenceEx08N := Subgroup.mem_sup_left (mem_zpowers _)
    have h₃ : correspondenceEx08a ^ 3 ∈ correspondenceEx08M ⊔ correspondenceEx08N := Subgroup.mem_sup_right (mem_zpowers _)
    have a : correspondenceEx08a ∈ correspondenceEx08M ⊔ correspondenceEx08N := by
      convert (correspondenceEx08M ⊔ correspondenceEx08N).div_mem h₃ h₂ using 1
      decide
    have gen : zpowers correspondenceEx08a = ⊤ := by
      apply top_unique
      intro x _
      exact (by decide : ∀ x : CorrespondenceExC6, ∃ k : Fin 6, correspondenceEx08a ^ k.val = x) x
        |>.elim (fun k hk => mem_zpowers_iff.mpr ⟨k.val, (zpow_natCast _ _).trans hk⟩)
    apply top_unique
    rw [← gen]
    exact zpowers_le_of_mem a
  refine ⟨?_, ?_, both, ?_, ?_⟩
  · rw [QuotientGroup.eq]
    simpa only [inv_one, one_mul] using mem_zpowers (correspondenceEx08a ^ 3)
  · intro eq
    exact notM (by simpa only [inv_one, one_mul] using (QuotientGroup.eq.mp eq :
      (1 : CorrespondenceExC6)⁻¹ * correspondenceEx08a ^ 3 ∈ correspondenceEx08M))
  · rw [Nat.card_congr (correspondenceEx08CorrectedThird _ _).toEquiv]
    rw [← Subgroup.index_eq_card, both, Subgroup.index_top]
  · have total : Nat.card CorrespondenceExC6 = 6 := Nat.card_zmod 6
    rw [← Subgroup.index_eq_card, Subgroup.index_eq_card_div, total, Nat.card_zpowers, mOrd]

end CorrespondenceExercise08
section CorrespondenceExercise09

open Subgroup

private theorem correspondenceEx09SubgroupSizes {Q : Type*} [Group Q]
    (four : Nat.card Q = 4) (H : Subgroup Q) :
    Nat.card H = 1 ∨ Nat.card H = 2 ∨ Nat.card H = 4 := by
  have dvd := H.card_subgroup_dvd_card
  rw [four] at dvd
  exact (by decide : ∀ i : Fin 5, i.val ∣ 4 → i.val = 1 ∨ i.val = 2 ∨ i.val = 4)
    ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) dvd)⟩ dvd

private theorem correspondenceEx09CyclicCount {Q : Type*} [Group Q] [Finite Q] [IsCyclic Q]
    (four : Nat.card Q = 4) : Nat.card (Subgroup Q) = 3 := by
  obtain ⟨a, aOrd⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Q)
  rw [four] at aOrd
  have two : orderOf (a ^ 2) = 2 := by
    have := orderOf_pow_orderOf_div (x := a) (n := 2) (by omega) (by rw [aOrd]; decide)
    simpa only [aOrd] using this
  let T : Fin 3 → Subgroup Q := ![⊥, zpowers (a ^ 2), ⊤]
  have C (i : Fin 3) : Nat.card (T i) = (![1, 2, 4] : Fin 3 → ℕ) i := by
    fin_cases i
    · exact Subgroup.card_bot
    · exact (Nat.card_zpowers _).trans two
    · exact Subgroup.card_top.trans four
  have inj : Function.Injective T := by
    intro i j eq
    have same := congrArg (fun H : Subgroup Q => Nat.card H) eq
    rw [C, C] at same
    exact (by decide : ∀ i j : Fin 3, (![1, 2, 4] : Fin 3 → ℕ) i =
      (![1, 2, 4] : Fin 3 → ℕ) j → i = j) i j same
  have onto : Function.Surjective T := by
    intro H
    rcases correspondenceEx09SubgroupSizes four H with one | two | all
    · exact ⟨0, IsCyclic.subgroup_eq_iff_card_eq.mpr ((C 0).trans one.symm)⟩
    · exact ⟨1, IsCyclic.subgroup_eq_iff_card_eq.mpr ((C 1).trans two.symm)⟩
    · exact ⟨2, IsCyclic.subgroup_eq_iff_card_eq.mpr ((C 2).trans all.symm)⟩
  exact (Nat.card_congr (Equiv.ofBijective T ⟨inj, onto⟩).symm).trans (Nat.card_fin 3)

private theorem correspondenceEx09OrderTwoCarrier {Q : Type*} [Group Q] [Finite Q] {a : Q}
    (ord : orderOf a = 2) :
    (zpowers a : Set Q) = {1, a} := by
  classical
  ext x
  change x ∈ zpowers a ↔ x = 1 ∨ x = a
  rw [mem_zpowers_iff_mem_range_orderOf, ord]
  constructor
  · intro h
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp h
    have hlt : k < 2 := Finset.mem_range.mp hk
    have kEq : k = 0 ∨ k = 1 := by omega
    rcases kEq with rfl | rfl <;> simp
  · rintro (rfl | rfl)
    · exact Finset.mem_image.mpr ⟨0, by decide, by simp⟩
    · exact Finset.mem_image.mpr ⟨1, by decide, by simp⟩

private theorem correspondenceEx09FiveFromInvolutions {Q : Type*} [Group Q] [Finite Q]
    (four : Nat.card Q = 4) (ord : ∀ x : Q, x ≠ 1 → orderOf x = 2) :
    Nat.card (Subgroup Q) = 5 := by
  classical
  let P := {x : Q // x ≠ 1}
  let T : Unit ⊕ (P ⊕ Unit) → Subgroup Q
    | .inl _ => ⊥
    | .inr (.inl x) => zpowers x.val
    | .inr (.inr _) => ⊤
  have middle (x : P) : Nat.card (zpowers x.val) = 2 := (Nat.card_zpowers _).trans (ord _ x.property)
  have byCard (i : Unit ⊕ (P ⊕ Unit)) :
      Nat.card (T i) = match i with | .inl _ => 1 | .inr (.inl _) => 2 | .inr (.inr _) => 4 := by
    rcases i with _ | x
    · exact Subgroup.card_bot
    · rcases x with x | _
      · exact middle x
      · exact Subgroup.card_top.trans four
  have inj : Function.Injective T := by
    intro i j eq
    have card := congrArg (fun H : Subgroup Q => Nat.card H) eq
    rw [byCard, byCard] at card
    rcases i with i | i <;> rcases j with j | j
    · congr
    · rcases j with _ | _
      · exact False.elim ((by decide : (1 : ℕ) ≠ 2) card)
      · exact False.elim ((by decide : (1 : ℕ) ≠ 4) card)
    · rcases i with _ | _
      · exact False.elim ((by decide : (2 : ℕ) ≠ 1) card)
      · exact False.elim ((by decide : (4 : ℕ) ≠ 1) card)
    · rcases i with i | i <;> rcases j with j | j
      · change zpowers i.val = zpowers j.val at eq
        have member : i.val ∈ zpowers j.val := eq ▸ mem_zpowers i.val
        change i.val ∈ (zpowers j.val : Set Q) at member
        rw [correspondenceEx09OrderTwoCarrier (ord _ j.property)] at member
        have pair : i.val = 1 ∨ i.val = j.val := member
        rcases pair with impossible | same
        · exact False.elim (i.property impossible)
        · exact congrArg (fun x : P => Sum.inr (Sum.inl x)) (Subtype.ext same)
      · exact False.elim ((by decide : (2 : ℕ) ≠ 4) card)
      · exact False.elim ((by decide : (4 : ℕ) ≠ 2) card)
      · congr
  have onto : Function.Surjective T := by
    intro H
    rcases correspondenceEx09SubgroupSizes four H with one | two | all
    · exact ⟨Sum.inl (), ((Subgroup.eq_bot_iff_card _).mpr one).symm⟩
    · have nontrivial : Nontrivial H := Finite.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨x, nx⟩ := exists_ne (1 : H)
      have nv : x.val ≠ 1 := fun e => nx (Subtype.ext e)
      refine ⟨Sum.inr (Sum.inl ⟨x.val, nv⟩), Subgroup.eq_of_le_of_card_ge (zpowers_le_of_mem x.property) ?_⟩
      change Nat.card H ≤ Nat.card (zpowers x.val)
      rw [two, Nat.card_zpowers, ord _ nv]
    · exact ⟨Sum.inr (Sum.inr ()), ((Subgroup.card_eq_iff_eq_top _).mp (all.trans four.symm)).symm⟩
  have one : Nat.card {x : Q // x = 1} = 1 := by
    have : Nonempty {x : Q // x = 1} := ⟨⟨1, rfl⟩⟩
    have : Subsingleton {x : Q // x = 1} :=
      ⟨fun x y => Subtype.ext (x.property.trans y.property.symm)⟩
    exact Nat.card_unique
  have split := Nat.card_congr (Equiv.sumCompl (fun x : Q => x = 1))
  rw [Nat.card_sum, one, four] at split
  have three : Nat.card P = 3 := by change 1 + Nat.card P = 4 at split; omega
  rw [Nat.card_congr (Equiv.ofBijective T ⟨inj, onto⟩).symm, Nat.card_sum, Nat.card_sum,
    three, Nat.card_unique (α := Unit)]

private theorem correspondenceEx09FourOrInvolutions {Q : Type*} [Group Q] [Finite Q]
    (four : Nat.card Q = 4) (none : ¬ ∃ x : Q, orderOf x = 4) (x : Q) (hx : x ≠ 1) :
    orderOf x = 2 := by
  have dvd := _root_.orderOf_dvd_natCard x
  rw [four] at dvd
  have opts : ∀ i : Fin 5, i.val ∣ 4 → i.val = 1 ∨ i.val = 2 ∨ i.val = 4 := by decide
  rcases opts ⟨orderOf x, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) dvd)⟩ dvd with h | h | h
  · exact False.elim (hx (orderOf_eq_one_iff.mp h))
  · exact h
  · exact False.elim (none ⟨x, h⟩)

theorem correspondenceEx09OnlyThreeOrFive (G : Type*) [Group G] (N : Subgroup G) [N.Normal]
    (index : N.index = 4) :
    Nat.card {H : Subgroup G // N ≤ H} = 3 ∨ Nat.card {H : Subgroup G // N ≤ H} = 5 := by
  have four : Nat.card (G ⧸ N) = 4 := index
  have : Finite (G ⧸ N) := Nat.finite_of_card_ne_zero (by rw [four]; decide)
  have count : Nat.card {H : Subgroup G // N ≤ H} = Nat.card (Subgroup (G ⧸ N)) :=
    Nat.card_congr (QuotientGroup.comapMk'OrderIso N).symm.toEquiv
  rw [count]
  by_cases cyc : ∃ x : G ⧸ N, orderOf x = 4
  · obtain ⟨x, hx⟩ := cyc
    have : IsCyclic (G ⧸ N) := isCyclic_of_orderOf_eq_card x (hx.trans four.symm)
    exact Or.inl (correspondenceEx09CyclicCount four)
  · exact Or.inr (correspondenceEx09FiveFromInvolutions four (correspondenceEx09FourOrInvolutions four cyc))

theorem correspondenceEx09ActualD4Example :
    correspondenceExD4Z.index = 4 ∧
      Nat.card {H : Subgroup CorrespondenceExD4 // correspondenceExD4Z ≤ H} = 5 := by
  have half : Nat.card correspondenceExD4Z = 2 :=
    (correspondenceExFinsetCard _ _ correspondenceExD4CentreCarrier).trans (by decide)
  have four : Nat.card (CorrespondenceExD4 ⧸ correspondenceExD4Z) = 4 := by
    rw [← Subgroup.index_eq_card, Subgroup.index_eq_card_div, DihedralGroup.nat_card, half]
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨four, (Nat.card_congr (QuotientGroup.comapMk'OrderIso correspondenceExD4Z).symm.toEquiv).trans
    (correspondenceEx09FiveFromInvolutions four ?_)⟩
  intro q hq
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective correspondenceExD4Z q
  apply orderOf_eq_prime _ hq
  rw [← map_pow]
  apply (QuotientGroup.eq_one_iff _).mpr
  change x ^ 2 ∈ (correspondenceExD4Z : Set CorrespondenceExD4)
  rw [correspondenceExD4CentreCarrier]
  exact (by decide : ∀ x : CorrespondenceExD4, x ^ 2 ∈ correspondenceExD4ZSet) x

private theorem correspondenceEx09IntDvd (a b : ℤ) :
    b ∈ AddSubgroup.zmultiples a ↔ a ∣ b := by
  rw [AddSubgroup.mem_zmultiples_iff, dvd_def]
  exact ⟨fun ⟨k, h⟩ => ⟨k, h.symm.trans (Int.mul_comm _ _)⟩,
    fun ⟨k, h⟩ => ⟨k, (Int.mul_comm _ _).trans h.symm⟩⟩

private def correspondenceEx09ZTable (i : Fin 3) : AddSubgroup ℤ :=
  AddSubgroup.zmultiples ((![1, 2, 4] : Fin 3 → ℕ) i : ℤ)

private abbrev correspondenceEx09FourZ := AddSubgroup.zmultiples (4 : ℤ)

theorem correspondenceEx09ZList (H : AddSubgroup ℤ) :
    correspondenceEx09FourZ ≤ H ↔ ∃! i : Fin 3, H = correspondenceEx09ZTable i := by
  have num (i : Fin 3) : (correspondenceEx09ZTable i).index = (![1, 2, 4] : Fin 3 → ℕ) i := by
    rw [correspondenceEx09ZTable, Int.index_zmultiples, Int.natAbs_natCast]
  constructor
  · intro inc
    obtain ⟨d, eq⟩ := H.isAddCyclic_iff_exists_zmultiples_eq.mp inferInstance
    have div : d ∣ 4 := (correspondenceEx09IntDvd d 4).mp
      (eq.symm ▸ inc (AddSubgroup.mem_zmultiples _))
    let k := d.natAbs
    have kd : k ∣ 4 := Int.natAbs_dvd_natAbs.mpr div
    have b : k < 5 := Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) kd)
    obtain ⟨i, hi⟩ := (by decide : ∀ k : Fin 5, k.val ∣ 4 →
      ∃ i : Fin 3, (![1, 2, 4] : Fin 3 → ℕ) i = k.val) ⟨k, b⟩ kd
    have hEq : H = correspondenceEx09ZTable i := by
      rw [← eq, correspondenceEx09ZTable, hi, Int.zmultiples_natAbs]
    refine ⟨i, hEq, fun j hj => ?_⟩
    have same := congrArg AddSubgroup.index (hj.symm.trans hEq)
    rw [num, num] at same
    exact (by decide : ∀ i j : Fin 3, (![1, 2, 4] : Fin 3 → ℕ) i =
      (![1, 2, 4] : Fin 3 → ℕ) j → i = j) j i same
  · rintro ⟨i, rfl, _⟩
    apply AddSubgroup.zmultiples_le.mpr
    apply (correspondenceEx09IntDvd _ _).mpr
    have tab : ∀ i : Fin 3, ((![1, 2, 4] : Fin 3 → ℕ) i : ℤ) ∣ (4 : ℤ) := by decide
    exact tab i

theorem correspondenceEx09ActualIntegerExample :
    correspondenceEx09FourZ.index = 4 ∧
      Nat.card {H : AddSubgroup ℤ // correspondenceEx09FourZ ≤ H} = 3 := by
  have four := Int.index_zmultiples (4 : ℤ)
  let f : Fin 3 → {H : AddSubgroup ℤ // correspondenceEx09FourZ ≤ H} := fun i =>
    ⟨correspondenceEx09ZTable i, AddSubgroup.zmultiples_le.mpr
      ((correspondenceEx09IntDvd _ _).mpr
        ((by decide : ∀ i : Fin 3, ((![1, 2, 4] : Fin 3 → ℕ) i : ℤ) ∣ (4 : ℤ)) i))⟩
  have inj : Function.Injective f := by
    intro i j eq
    have c := congrArg (fun h => h.val) eq
    obtain ⟨k, hk, unique⟩ := (correspondenceEx09ZList (f i).val).mp (f i).property
    exact (unique i rfl).trans (unique j c).symm
  have onto : Function.Surjective f := by
    intro H
    obtain ⟨i, hi, _⟩ := (correspondenceEx09ZList H.val).mp H.property
    exact ⟨i, Subtype.ext hi.symm⟩
  exact ⟨four, (Nat.card_congr (Equiv.ofBijective f ⟨inj, onto⟩).symm).trans (Nat.card_fin 3)⟩

end CorrespondenceExercise09
section CorrespondenceEarlySupplement

open Subgroup

theorem correspondenceEx01ExactlySixUpstairs :
    Nat.card {H : AddSubgroup (ZMod 36) // correspondenceEx01N ≤ H} = 6 := by
  let d : Fin 6 → ℕ := ![1, 2, 3, 4, 6, 12]
  have dvd (i : Fin 6) : d i ∣ 12 :=
    (by decide : ∀ i : Fin 6, (![1, 2, 3, 4, 6, 12] : Fin 6 → ℕ) i ∣ 12) i
  have listed (i : Fin 6) : d i ∈ correspondenceEx01Table :=
    (by decide : ∀ i : Fin 6, (![1, 2, 3, 4, 6, 12] : Fin 6 → ℕ) i ∈ correspondenceEx01Table) i
  let f : Fin 6 → {H : AddSubgroup (ZMod 36) // correspondenceEx01N ≤ H} := fun i =>
    ⟨correspondenceExResidueSubgroup 36 (d i),
      (correspondenceEx01ContainingIffDividesTwelve _ (dvd_trans (dvd i) (by decide))).mpr (dvd i)⟩
  have inj : Function.Injective f := by
    intro i j eq
    obtain ⟨k, _, unique⟩ := (correspondenceEx01AllSixUpstairs _).mp (f i).property
    have ids := (unique (d i) ⟨listed i, rfl⟩).trans
      (unique (d j) ⟨listed j, congrArg Subtype.val eq⟩).symm
    exact (by decide : ∀ i j : Fin 6, (![1, 2, 3, 4, 6, 12] : Fin 6 → ℕ) i =
      (![1, 2, 3, 4, 6, 12] : Fin 6 → ℕ) j → i = j) i j ids
  have onto : Function.Surjective f := by
    intro H
    obtain ⟨k, ⟨listedK, eq⟩, _⟩ := (correspondenceEx01AllSixUpstairs _).mp H.property
    have index : ∀ k ∈ correspondenceEx01Table, ∃ i : Fin 6, d i = k := by decide
    obtain ⟨i, hi⟩ := index k listedK
    refine ⟨i, Subtype.ext ?_⟩
    change correspondenceExResidueSubgroup 36 (d i) = H.val
    rw [hi, eq]
  exact (Nat.card_congr (Equiv.ofBijective f ⟨inj, onto⟩).symm).trans (Nat.card_fin 6)

theorem correspondenceEx02NamedCarrier :
    (correspondenceEx02H : Set (ZMod 48)) = (({0, 16, 32} : Finset (ZMod 48)) : Set (ZMod 48)) := by
  have ord : addOrderOf ((16 : ℕ) : ZMod 48) = 3 := ZMod.addOrderOf_coe 16 (by decide)
  ext x
  change x ∈ correspondenceEx02H ↔ _
  rw [mem_zmultiples_iff_mem_range_addOrderOf, ord]
  exact (by decide : ∀ x : ZMod 48, x ∈ (Finset.range 3).image (· • ((16 : ℕ) : ZMod 48)) ↔
    x ∈ ({0, 16, 32} : Finset (ZMod 48))) x

theorem correspondenceEx05NamedVAltAndWhole :
    correspondenceEx05Upstairs 0 = correspondenceExS4V ∧
    correspondenceEx05Upstairs 4 = alternatingGroup (Fin 4) ∧ correspondenceEx05Upstairs 5 = ⊤ := by
  refine ⟨SetLike.coe_injective (correspondenceEx05LiftCarriers 0), ?_, ?_⟩
  · apply SetLike.coe_injective
    rw [correspondenceEx05LiftCarriers 4]
    ext x
    change x ∈ Finset.univ.filter (fun x : CorrespondenceExS4 => Equiv.Perm.sign x = 1) ↔
      x ∈ alternatingGroup (Fin 4)
    simp [Equiv.Perm.mem_alternatingGroup]
  · apply SetLike.coe_injective
    rw [correspondenceEx05LiftCarriers 5, Subgroup.coe_top]
    exact Finset.coe_univ

theorem correspondenceEx06And07ActualCosetUnion :
    {x : ℤ | (x : ZMod 4) = 0 ∨ (x : ZMod 4) = 1} =
      (AddSubgroup.zmultiples (4 : ℤ) : Set ℤ) ∪
        {x : ℤ | ∃ k : ℤ, x = 1 + 4 * k} := by
  ext x
  change ((x : ZMod 4) = 0 ∨ (x : ZMod 4) = 1) ↔
    x ∈ AddSubgroup.zmultiples (4 : ℤ) ∨ ∃ k : ℤ, x = 1 + 4 * k
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, correspondenceEx09IntDvd]
  apply or_congr Iff.rfl
  change (x : ZMod 4) = ((1 : ℤ) : ZMod 4) ↔ _
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
  constructor
  · rintro ⟨k, hk⟩
    change 1 - x = (4 : ℤ) * k at hk
    exact ⟨-k, by omega⟩
  · rintro ⟨k, hk⟩
    exact ⟨-k, by change 1 - x = (4 : ℤ) * (-k); omega⟩

theorem correspondenceEx09AlternativeExamples :
    Nat.card {H : Subgroup (Multiplicative (ZMod 4)) // ⊥ ≤ H} = 3 ∧
    Nat.card {H : Subgroup CorrespondenceExV4 // ⊥ ≤ H} = 5 := by
  have bottomEquiv (G : Type) [Group G] : {H : Subgroup G // ⊥ ≤ H} ≃ Subgroup G :=
    { toFun := Subtype.val, invFun := fun H => ⟨H, bot_le⟩, left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  rw [Nat.card_congr (bottomEquiv (Multiplicative (ZMod 4))),
    Nat.card_congr (bottomEquiv CorrespondenceExV4)]
  have whole : Nat.card CorrespondenceExV4 = 4 := by
    change Nat.card (ZMod 2 × ZMod 2) = 4
    rw [Nat.card_prod, Nat.card_zmod]
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨correspondenceEx09CyclicCount (Nat.card_zmod 4), correspondenceEx09FiveFromInvolutions whole ?_⟩
  intro x hx
  apply orderOf_eq_prime _ hx
  change (2 : ℕ) • x.toAdd = (0 : ZMod 2 × ZMod 2)
  apply Prod.ext
  · change (2 : ℕ) • x.toAdd.1 = (0 : ZMod 2)
    rw [nsmul_eq_mul, ZMod.natCast_self 2, zero_mul]
  · change (2 : ℕ) • x.toAdd.2 = (0 : ZMod 2)
    rw [nsmul_eq_mul, ZMod.natCast_self 2, zero_mul]

end CorrespondenceEarlySupplement

end

section

open Subgroup

theorem correspondenceExercise10NormalizerImage {G : Type*} [Group G]
    (N H : Subgroup G) [N.Normal] (above : N ≤ H) :
    normalizer (H.map (QuotientGroup.mk' N)) = (normalizer H).map (QuotientGroup.mk' N) := by
  let q := QuotientGroup.mk' N
  have saturated : (H.map q).comap q = H := by apply comap_map_eq_self; rwa [QuotientGroup.ker_mk']
  have move (g : G) : (H.map (MulAut.conj g).toMonoidHom).map q =
      (H.map q).map (MulAut.conj (q g)).toMonoidHom := by
    have comp : q.comp (MulAut.conj g).toMonoidHom = (MulAut.conj (q g)).toMonoidHom.comp q := by
      ext x
      change q (g*x*g⁻¹) = q g*q x*(q g)⁻¹
      rw [map_mul,map_mul,map_inv]
    rw [Subgroup.map_map,Subgroup.map_map,comp]
  ext u
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective N u
  change q g ∈ normalizer (H.map q) ↔ q g ∈ (normalizer H).map q
  have satNorm : ((normalizer H).map q).comap q = normalizer H := by
    apply comap_map_eq_self
    rw [QuotientGroup.ker_mk']
    exact above.trans le_normalizer
  have satConj : ((H.map (MulAut.conj g).toMonoidHom).map q).comap q =
      H.map (MulAut.conj g).toMonoidHom := by
    apply comap_map_eq_self
    rw [QuotientGroup.ker_mk']
    intro x hx
    let y := (MulAut.conj g).symm x
    have yN : y ∈ N := by
      change g⁻¹*x*g ∈ N
      simpa only [inv_inv] using (inferInstance : N.Normal).conj_mem x hx g⁻¹
    exact ⟨y,above yN,(MulAut.conj g).apply_symm_apply x⟩
  have right : q g ∈ (normalizer H).map q ↔ g ∈ normalizer H := by
    change g ∈ ((normalizer H).map q).comap q ↔ _
    rw [satNorm]
  rw [right,mem_normalizer_iff_map_conj_eq,mem_normalizer_iff_map_conj_eq]
  change (H.map q).map (MulAut.conj (q g)).toMonoidHom = H.map q ↔ H.map (MulAut.conj g).toMonoidHom = H
  rw [← move g]
  constructor
  · intro eq
    exact satConj.symm.trans ((congrArg (comap q) eq).trans saturated)
  · intro eq
    rw [eq]

theorem correspondenceExercise10CentralizerImageInclusion {G : Type*} [Group G]
    (N : Subgroup G) [N.Normal] (x : G) :
    (centralizer ({x} : Set G)).map (QuotientGroup.mk' N) ≤
      centralizer ({QuotientGroup.mk' N x} : Set (G ⧸ N)) := by
  rintro _ ⟨a,ha,rfl⟩
  exact mem_centralizer_singleton_iff.mpr ((mem_centralizer_singleton_iff.mp ha).map (QuotientGroup.mk' N))

theorem correspondenceExercise10CentreImageInclusion {G : Type*} [Group G]
    (N : Subgroup G) [N.Normal] :
    (center G).map (QuotientGroup.mk' N) ≤ center (G ⧸ N) := by
  rintro _ ⟨a,ha,rfl⟩
  apply mem_center_iff.mpr
  intro u
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective N u
  simpa only [map_mul] using congrArg (QuotientGroup.mk' N) (mem_center_iff.mp ha x)

private abbrev Corr10S3 := Equiv.Perm (Fin 3)
private abbrev corr10A3 := alternatingGroup (Fin 3)
private abbrev corr10rho : Corr10S3 := Equiv.swap 0 1 * Equiv.swap 1 2

theorem correspondenceExercise10S3CentreAndCentralizerCounterexamples :
    (center Corr10S3).map (QuotientGroup.mk' corr10A3) < center (Corr10S3 ⧸ corr10A3) ∧
    centralizer ({corr10rho} : Set Corr10S3) = corr10A3 ∧
    (centralizer ({corr10rho} : Set Corr10S3)).map (QuotientGroup.mk' corr10A3) = ⊥ ∧
    centralizer ({QuotientGroup.mk' corr10A3 corr10rho} : Set (Corr10S3 ⧸ corr10A3)) = ⊤ ∧
    Nat.card (Corr10S3 ⧸ corr10A3) = 2 := by
  have data := Arche.Lessons.Cosets.CentreAndCentralisers.centreAndCentralisersS3QuotientCentreStrict
  have cEq : centralizer ({corr10rho} : Set Corr10S3) = corr10A3 := by
    ext x
    rw [mem_centralizer_singleton_iff]
    exact (by decide : ∀ x : Corr10S3, x*corr10rho=corr10rho*x ↔ x.sign=1) x
  have zero : QuotientGroup.mk' corr10A3 corr10rho = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (by decide : corr10rho.sign=1)
  let q := QuotientGroup.mk' corr10A3
  have cImg : corr10A3.map q = ⊥ := by
    ext x
    rw [mem_bot]
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact (QuotientGroup.eq_one_iff y).mpr hy
    · rintro rfl
      exact ⟨1,corr10A3.one_mem,map_one _⟩
  refine ⟨data.2.2.2,cEq,(congrArg (map q) cEq).trans cImg,?_,data.1⟩
  rw [zero]
  ext x
  simp [mem_centralizer_singleton_iff]

theorem correspondenceExercise10S3TranspositionInvertsCycle :
    ∀ x : Corr10S3, x.sign = -1 → x*corr10rho*x⁻¹ = corr10rho⁻¹ := by decide

private abbrev Corr10D4 := DihedralGroup 4
private abbrev corr10r : Corr10D4 := DihedralGroup.r 1

theorem correspondenceExercise10D4RotationCounterexample :
    Nat.card ((centralizer ({corr10r} : Set Corr10D4)).map (QuotientGroup.mk' (center Corr10D4))) = 2 ∧
    centralizer ({QuotientGroup.mk' (center Corr10D4) corr10r} : Set (Corr10D4 ⧸ center Corr10D4)) = ⊤ ∧
    Nat.card (Corr10D4 ⧸ center Corr10D4) = 4 := by
  let N := center Corr10D4
  let H := centralizer ({corr10r} : Set Corr10D4)
  let q := QuotientGroup.mk' N
  have data := Arche.Lessons.Cosets.CentreAndCentralisers.centreAndCentralisersD4QuotientCentreStrict
  have Zset : (N : Set Corr10D4) = ↑({1,corr10r^2} : Finset Corr10D4) := by
    ext x
    change x ∈ center Corr10D4 ↔ x ∈ ({1,corr10r^2} : Finset Corr10D4)
    rw [mem_center_iff]
    exact (by decide : ∀ x : Corr10D4, (∀ y : Corr10D4, y*x=x*y) ↔ x ∈ ({1,corr10r^2} : Finset Corr10D4)) x
  let rset : Finset Corr10D4 := {1,corr10r,corr10r^2,corr10r^3}
  have Hset : (H : Set Corr10D4) = rset := by
    ext x
    change x ∈ centralizer ({corr10r} : Set Corr10D4) ↔ x ∈ rset
    rw [mem_centralizer_singleton_iff]
    exact (by decide : ∀ x : Corr10D4, x*corr10r=corr10r*x ↔ x ∈ rset) x
  have nh : N ≤ H := by
    intro x h
    exact mem_centralizer_singleton_iff.mpr (mem_center_iff.mp h corr10r).symm
  have ncard : Nat.card N = 2 := (congrArg Set.ncard Zset).trans ((Set.ncard_coe_finset _).trans (by decide))
  have hcard : Nat.card H = 4 := (congrArg Set.ncard Hset).trans ((Set.ncard_coe_finset _).trans (by decide))
  let p := q.comp H.subtype
  have ker : p.ker = N.subgroupOf H := by
    ext x
    change x.val ∈ q.ker ↔ x.val ∈ N
    rw [QuotientGroup.ker_mk']
  have image : p.range = H.map q := by
    ext x
    exact ⟨fun ⟨y,hy⟩ => ⟨y.val,y.property,hy⟩,fun ⟨y,hy,e⟩ => ⟨⟨y,hy⟩,e⟩⟩
  have e : (N.subgroupOf H) ≃* N := Subgroup.subgroupOfEquivOfLe nh
  have pcard : Nat.card p.ker = 2 := by rw [ker,Nat.card_congr e.toEquiv,ncard]
  have count : Nat.card p.range = 2 := by
    have relation := p.ker.index_mul_card
    rw [Subgroup.index_ker,pcard] at relation
    exact Nat.eq_of_mul_eq_mul_right (by decide) (relation.trans hcard)
  refine ⟨image ▸ count,?_,data.1⟩
  apply eq_top_iff.mpr
  intro y _
  exact mem_centralizer_singleton_iff.mpr (by
    have hc : q corr10r ∈ center (Corr10D4 ⧸ N) := data.2.1.symm ▸ mem_top _
    exact mem_center_iff.mp hc y)

end

section

open Subgroup
open scoped Pointwise

private theorem corrCyclicIndexExists {A : Type*} [Group A] [IsCyclic A]
    {d : ℕ} (dv : d ∣ Nat.card A) : ∃ H : Subgroup A, H.index = d := by
  obtain ⟨g,hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (show IsCyclic A from inferInstance)
  refine ⟨zpowers (g ^ (d : ℤ)),?_⟩
  rw [Subgroup.index_zpowers_zpow hg, orderOf_eq_card_of_zpowers_eq_top hg,
    Int.gcd_natCast_natCast,Nat.gcd_eq_left dv]

theorem correspondenceExercise12ContainingKernelNormal {G : Type*} [Group G]
    (N H : Subgroup G) [N.Normal] [cyc : IsCyclic (G ⧸ N)] (contains : N ≤ H) : H.Normal := by
  let : CommGroup (G ⧸ N) := cyc.commGroup
  apply Arche.Lessons.Homomorphisms.KernelsAndProjections.containingKernelOfMapToAbelianNormal (QuotientGroup.mk' N)
  rwa [QuotientGroup.ker_mk']

theorem correspondenceExercise12UniqueAboveOfIndex {G : Type*} [Group G]
    (N : Subgroup G) [N.Normal] [IsCyclic (G ⧸ N)] [Finite (G ⧸ N)]
    (d : ℕ) (dv : d ∣ Nat.card (G ⧸ N)) :
    ∃! H : Subgroup G, N ≤ H ∧ H.index = d := by
  let e := QuotientGroup.comapMk'OrderIso N
  obtain ⟨A,hA⟩ := corrCyclicIndexExists dv
  have aboveIndex (B : Subgroup (G ⧸ N)) : (e B).val.index = B.index :=
    B.index_comap_of_surjective (QuotientGroup.mk'_surjective N)
  refine ⟨(e A).val,⟨(e A).property,(aboveIndex A).trans hA⟩,?_⟩
  intro H h
  let B := e.symm ⟨H,h.1⟩
  have eB : e B = ⟨H,h.1⟩ := e.apply_symm_apply _
  have Bidx : B.index=d := (aboveIndex B).symm.trans ((congrArg (fun C : Set.Ici N => C.val.index) eB).trans h.2)
  have eq : B=A := IsCyclic.subgroup_eq_iff_index_eq.mpr (Bidx.trans hA.symm)
  exact congrArg Subtype.val (eB.symm.trans (congrArg e eq))

theorem correspondenceExercise12RelativeOrderOfIndex {G : Type*} [Group G]
    (N H : Subgroup G) [N.Normal] [Finite (G ⧸ N)] (h : N ≤ H) :
    Nat.card (H.map (QuotientGroup.mk' N)) = Nat.card (G ⧸ N) / H.index := by
  let q := QuotientGroup.mk' N
  let A := H.map q
  have back : A.comap q = H := by
    change (H.map q).comap q=H
    apply comap_map_eq_self
    rwa [QuotientGroup.ker_mk']
  have idx : H.index = A.index := by
    rw [← back,A.index_comap_of_surjective (QuotientGroup.mk'_surjective N)]
  have product := A.index_mul_card
  rw [← product,idx]
  exact (Nat.mul_div_cancel_left _ A.index_pos).symm

theorem correspondenceExercise14SimpleQuotientDichotomy {G : Type*} [Group G]
    (N M : Subgroup G) [N.Normal] (normal : M.Normal)
    (simple : ∀ L : Subgroup (G ⧸ N), L.Normal → L=⊥ ∨ L=⊤) :
    M ≤ N ∨ (M : Set G)*(N : Set G) = Set.univ := by
  let q := QuotientGroup.mk' N
  let L := M.map q
  have normalL : L.Normal :=
    Arche.Lessons.Homomorphisms.KernelsAndProjections.normalImageUnderSurjection q M normal
      (QuotientGroup.mk'_surjective N)
  have pull : L.comap q = M ⊔ N := by
    change (M.map q).comap q = M ⊔ N
    rw [Subgroup.comap_map_eq,QuotientGroup.ker_mk']
  rcases simple L normalL with h | h
  · left
    rw [h] at pull
    change q.ker = M ⊔ N at pull
    rw [QuotientGroup.ker_mk'] at pull
    exact le_sup_left.trans pull.ge
  · right
    rw [h,Subgroup.comap_top] at pull
    ext x
    exact ⟨fun _ => Set.mem_univ _,fun _ =>
      Subgroup.mem_sup_of_normal_right.mp (show x ∈ M ⊔ N from pull ▸ Subgroup.mem_top x)⟩

theorem correspondenceExercise18FiniteIndexQuotientNotIsomorphic {G : Type*} [Group G]
    (N M : Subgroup G) [N.Normal] [M.Normal] [N.FiniteIndex] (proper : N < M) :
    ¬ Nonempty ((G ⧸ N) ≃* (G ⧸ M)) := by
  rintro ⟨e⟩
  have tower := relIndex_mul_index proper.le
  have eq : N.index = M.index := Nat.card_congr e.toEquiv
  have npos : 0 < N.index := N.index_pos
  have relNe : N.relIndex M ≠ 1 := fun h => proper.not_ge (relIndex_eq_one.mp h)
  have hk : 1 < N.relIndex M := by
    have nonzero : N.relIndex M ≠ 0 := by
      intro h
      rw [h,zero_mul] at tower
      exact npos.ne' tower.symm
    omega
  have mpos : 0 < M.index := eq ▸ npos
  have lt := Nat.mul_lt_mul_of_pos_right hk mpos
  rw [one_mul,tower,eq] at lt
  exact (Nat.lt_irrefl _) lt

abbrev Correspondence18Sequences := ℕ →₀ ℤ

noncomputable def correspondence18Tail : Correspondence18Sequences →+ Correspondence18Sequences :=
  Finsupp.comapDomain.addMonoidHom Nat.succ_injective

theorem correspondenceExercise18ShiftSurjective : Function.Surjective correspondence18Tail :=
  fun x => ⟨Finsupp.embDomain ⟨Nat.succ,Nat.succ_injective⟩ x,
    Finsupp.comapDomain_embDomain ⟨Nat.succ,Nat.succ_injective⟩ x⟩

def correspondence18FirstTerm : AddSubgroup Correspondence18Sequences where
  carrier := {x | ∀ n : ℕ, x n.succ = 0}
  zero_mem' := fun _ => rfl
  add_mem' {x y} hx hy n := by change x n.succ + y n.succ = 0; rw [hx n,hy n,add_zero]
  neg_mem' {x} hx n := by change -x n.succ = 0; rw [hx n,neg_zero]

theorem correspondenceExercise18ShiftKernel : correspondence18Tail.ker = correspondence18FirstTerm := by
  ext x
  change correspondence18Tail x=0 ↔ ∀ n : ℕ, x n.succ = 0
  exact ⟨fun h n => congrArg (fun y : Correspondence18Sequences => y n) h,fun h => Finsupp.ext h⟩

theorem correspondenceExercise18FirstTermNontrivial : (⊥ : AddSubgroup Correspondence18Sequences) < correspondence18FirstTerm := by
  refine lt_of_le_of_ne bot_le ?_
  intro h
  have mem : (Finsupp.single 0 (1 : ℤ) : Correspondence18Sequences) ∈ correspondence18FirstTerm :=
    fun n => Finsupp.single_eq_of_ne (Nat.succ_ne_zero n)
  rw [← h,AddSubgroup.mem_bot] at mem
  have e := congrArg (fun x : Correspondence18Sequences => x 0) mem
  simp at e

noncomputable def correspondenceExercise18InfiniteCounterexample :
    (Correspondence18Sequences ⧸ (⊥ : AddSubgroup Correspondence18Sequences)) ≃+
      (Correspondence18Sequences ⧸ correspondence18FirstTerm) :=
  QuotientAddGroup.quotientBot.trans ((QuotientAddGroup.quotientAddEquivOfEq correspondenceExercise18ShiftKernel.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective correspondence18Tail correspondenceExercise18ShiftSurjective)).symm

end

section

open Subgroup
open scoped Pointwise

private noncomputable def corrSubgroupsOfCyclicIndex {G : Type*} [Group G] [Finite G] [IsCyclic G] :
    Subgroup G ≃ (Nat.card G).divisors := by
  let f (A : Subgroup G) : (Nat.card G).divisors :=
    ⟨A.index,Nat.mem_divisors.mpr ⟨A.index_dvd_card,Nat.card_pos.ne'⟩⟩
  apply Equiv.ofBijective f
  constructor
  · intro A B he
    exact IsCyclic.subgroup_eq_iff_index_eq.mpr (congrArg Subtype.val he)
  · intro d
    obtain ⟨A,hA⟩ := corrCyclicIndexExists (Nat.mem_divisors.mp d.property).1
    exact ⟨A,Subtype.ext hA⟩

private theorem corrCyclicSubgroupCount {G : Type*} [Group G] [Finite G] [IsCyclic G] :
    Nat.card (Subgroup G) = (Nat.card G).divisors.card :=
  (Nat.card_congr corrSubgroupsOfCyclicIndex).trans (Nat.card_eq_finsetCard _)

private def corr13BelowEquiv {G : Type*} [Group G] (N : Subgroup G) :
    Subgroup N ≃ {H : Subgroup G // H ≤ N} where
  toFun H := ⟨H.map N.subtype,(H.map_le_range _).trans_eq N.range_subtype⟩
  invFun H := H.val.comap N.subtype
  left_inv H := comap_map_eq_self_of_injective N.subtype_injective H
  right_inv H := Subtype.ext (by
    change (H.val.comap N.subtype).map N.subtype = H.val
    rw [map_comap_eq,N.range_subtype,inf_eq_right.mpr H.property])

theorem correspondenceExercise13PartitionedSubgroupCounts {G : Type*} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] :
    Nat.card (Subgroup G) = Nat.card (Subgroup N) + Nat.card (Subgroup (G ⧸ N)) - 1 +
      Nat.card {H : Subgroup G // ¬ H ≤ N ∧ ¬ N ≤ H} := by
  classical
  let : Fintype G := Fintype.ofFinite G
  let : Finite (Subgroup G) := Finite.of_injective _ (SetLike.coe_injective : Function.Injective (fun H : Subgroup G => (H : Set G)))
  let : Fintype (Subgroup G) := Fintype.ofFinite _
  let a := (Finset.univ : Finset (Subgroup G)).filter (· ≤ N)
  let b := (Finset.univ : Finset (Subgroup G)).filter (N ≤ ·)
  let c := (Finset.univ : Finset (Subgroup G)).filter (fun X => ¬ X ≤ N ∧ ¬ N ≤ X)
  have both : a ∩ b = {N} := by
    ext x
    simp [a,b,le_antisymm_iff]
  have complement : c = Finset.univ.filter (fun x => ¬ x ∈ a ∪ b) := by
    ext x
    simp [a,b,c,not_or]
  have univ := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Subgroup G))) (· ∈ a ∪ b)
  rw [← complement,Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.card_univ, ← Nat.card_eq_fintype_card] at univ
  have join := Finset.card_union_add_card_inter a b
  rw [both,Finset.card_singleton] at join
  have ac : Nat.card (Subgroup N) = a.card :=
    (Nat.card_congr (corr13BelowEquiv N)).trans (Nat.subtype_card a (fun x => by simp [a]))
  have bc : Nat.card (Subgroup (G ⧸ N)) = b.card :=
    (Nat.card_congr (QuotientGroup.comapMk'OrderIso N).toEquiv).trans (Nat.subtype_card b (fun x => by simp [b]))
  have cc : Nat.card {H : Subgroup G // ¬ H ≤ N ∧ ¬ N ≤ H} = c.card :=
    Nat.subtype_card c (fun x => by simp [c])
  rw [ac,bc,cc]
  omega

theorem correspondenceExercise13BoundAndEquality {G : Type*} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] :
    Nat.card (Subgroup N) + Nat.card (Subgroup (G ⧸ N)) - 1 ≤ Nat.card (Subgroup G) ∧
    (Nat.card (Subgroup G) = Nat.card (Subgroup N) + Nat.card (Subgroup (G ⧸ N)) - 1 ↔
      ∀ H : Subgroup G, H ≤ N ∨ N ≤ H) := by
  classical
  let R := {H : Subgroup G // ¬ H ≤ N ∧ ¬ N ≤ H}
  have eq := correspondenceExercise13PartitionedSubgroupCounts N
  constructor
  · omega
  · constructor
    · intro equal H
      by_contra! h
      let : Nonempty R := ⟨⟨H,h⟩⟩
      have positive : 0 < Nat.card R := Nat.card_pos
      change 0 < Nat.card {H : Subgroup G // ¬ H ≤ N ∧ ¬ N ≤ H} at positive
      omega
    · intro full
      have e : IsEmpty R := ⟨fun h => (full h.val).elim h.property.1 h.property.2⟩
      have zero : Nat.card R = 0 := Nat.card_eq_zero.mpr (Or.inl e)
      exact eq.trans (by rw [show Nat.card {H : Subgroup G // ¬ H ≤ N ∧ ¬ N ≤ H} = 0 from zero,add_zero])

private def corrCarriers (G : Type*) [Group G] [Fintype G] [DecidableEq G] : Finset (Finset G) :=
  Finset.univ.powerset.filter fun S => 1 ∈ S ∧ S*S ⊆ S ∧ S⁻¹ ⊆ S

private theorem corrCarriersTest {G : Type*} [Group G] [Fintype G] [DecidableEq G] (S : Finset G) :
    S ∈ corrCarriers G ↔ 1 ∈ S ∧ S*S ⊆ S ∧ S⁻¹ ⊆ S := by simp [corrCarriers]

private noncomputable def corrCarriersEquiv (G : Type*) [Group G] [Fintype G] [DecidableEq G] :
    Subgroup G ≃ corrCarriers G := by
  classical
  let f (H : Subgroup G) : corrCarriers G := by
    let S := (Set.toFinite (H : Set G)).toFinset
    have rep : (H : Set G) = S := by simp [S]
    refine ⟨S, (corrCarriersTest S).mpr ⟨?_, ?_, ?_⟩⟩
    · exact Finset.mem_coe.mp (rep ▸ H.one_mem)
    · intro a ha
      rw [← Finset.mem_coe, Finset.coe_mul, ← rep] at ha
      obtain ⟨x,hx,y,hy,rfl⟩ := Set.mem_mul.mp ha
      exact Finset.mem_coe.mp (rep ▸ H.mul_mem hx hy)
    · intro a ha
      rw [← Finset.mem_coe, Finset.coe_inv, ← rep] at ha
      exact Finset.mem_coe.mp (rep ▸ (inv_inv a ▸ H.inv_mem ha))
  apply Equiv.ofBijective f
  constructor
  · intro H K eq
    have vals := congrArg Subtype.val eq
    apply Subgroup.ext
    intro x
    have ha : (x ∈ H) ↔ x ∈ (f H).val := by simp [f]
    have hb : (x ∈ K) ↔ x ∈ (f K).val := by simp [f]
    exact ha.trans (vals ▸ hb.symm)
  · rintro ⟨S,hs⟩
    obtain ⟨unit,mul,inv⟩ := (corrCarriersTest S).mp hs
    let H : Subgroup G :=
      { carrier := S
        one_mem' := unit
        mul_mem' := fun hx hy => mul (Finset.mul_mem_mul hx hy)
        inv_mem' := fun hx => inv (Finset.mem_inv.mpr ⟨_, hx, rfl⟩) }
    refine ⟨H, Subtype.ext (Finset.ext fun x => ?_)⟩
    change x ∈ (Set.toFinite (H : Set G)).toFinset ↔ x ∈ S
    exact (Set.toFinite (H : Set G)).mem_toFinset

private abbrev CorrC (n : ℕ) := Multiplicative (ZMod n)
private abbrev CorrV := CorrC 2 × CorrC 2
private abbrev CorrC4C2 := CorrC 4 × CorrC 2

private theorem corrZModCyclic (n : ℕ) : IsCyclic (CorrC n) :=
  isCyclic_iff_exists_zpowers_eq_top.mpr ⟨Multiplicative.ofAdd 1,eq_top_iff.mpr (fun x _ => by
    obtain ⟨k,hk⟩ := ZMod.intCast_surjective x.toAdd
    apply mem_zpowers_iff.mpr
    refine ⟨k,Multiplicative.toAdd.injective ?_⟩
    change k • (1 : ZMod n)=x.toAdd
    rwa [zsmul_one])⟩

private noncomputable def corrQuotientOfSecond {G H : Type*} [Group G] [Group H] :
    (G × H) ⧸ ((MonoidHom.fst G H).ker) ≃* G :=
  QuotientGroup.quotientKerEquivOfSurjective (MonoidHom.fst G H) Prod.fst_surjective

private abbrev corr11N := (MonoidHom.fst (CorrC 4) (CorrC 2)).ker
private abbrev corr13N := (MonoidHom.fst (CorrC 2) (CorrC 2)).ker
private abbrev corr11a : CorrC4C2 := (Multiplicative.ofAdd 1,1)
private abbrev corr11b : CorrC4C2 := (1,Multiplicative.ofAdd 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
theorem correspondenceExercise11ThreeOrderFourNamedCarriers :
    (corrCarriers CorrC4C2).filter (fun S => S.card=4) =
      {{1,corr11a,corr11a^2,corr11a^3}, {1,corr11a*corr11b,(corr11a*corr11b)^2,(corr11a*corr11b)^3},
        {1,corr11a^2,corr11b,corr11a^2*corr11b}} := by decide

private theorem corr11OrderFourCount :
    Nat.card {H : Subgroup CorrC4C2 // Nat.card H=4} = 3 := by
  let e := corrCarriersEquiv CorrC4C2
  have identifies (H : Subgroup CorrC4C2) : Nat.card H=4 ↔ (e H).val.card=4 := by
    have rep : (H : Set CorrC4C2) = (e H).val := by
      change (H : Set CorrC4C2) = ↑((Set.toFinite (H : Set CorrC4C2)).toFinset)
      exact (Set.toFinite (H : Set CorrC4C2)).coe_toFinset.symm
    rw [show Nat.card H = (e H).val.card from (congrArg Set.ncard rep).trans (Set.ncard_coe_finset _)]
  let equiv : {H : Subgroup CorrC4C2 // Nat.card H=4} ≃ {S : corrCarriers CorrC4C2 // S.val.card=4} :=
    e.subtypeEquiv identifies
  rw [Nat.card_congr equiv]
  have filters : Nat.card {S : corrCarriers CorrC4C2 // S.val.card=4} =
    ((corrCarriers CorrC4C2).filter fun S => S.card=4).card := by
    exact (Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (p := fun S : Finset CorrC4C2 => S ∈ corrCarriers CorrC4C2)
      (q := fun S => S.card=4))).trans (Nat.subtype_card _ (fun S => by simp [and_comm]))
  rw [filters,correspondenceExercise11ThreeOrderFourNamedCarriers]
  decide

theorem correspondenceExercise11OrderFourCounterexample :
    Nat.card corr11N = 2 ∧
    (∃! A : Subgroup (CorrC4C2 ⧸ corr11N), Nat.card A=2) ∧
    Nat.card {H : Subgroup CorrC4C2 // Nat.card H=4} = 3 := by
  let e : (CorrC4C2 ⧸ corr11N) ≃* CorrC 4 := corrQuotientOfSecond
  let : IsCyclic (CorrC4C2 ⧸ corr11N) := e.isCyclic.mpr (corrZModCyclic 4)
  have ncard : Nat.card corr11N = 2 := by
    change Nat.card {x : CorrC4C2 // x.1=1} = 2
    exact (Nat.subtype_card ({1,corr11b} : Finset CorrC4C2) (by decide)).trans (by decide)
  have card : Nat.card (CorrC4C2 ⧸ corr11N) = 4 := (Nat.card_congr e.toEquiv).trans (Nat.card_zmod 4)
  obtain ⟨A,hA⟩ := corrCyclicIndexExists (show 2 ∣ Nat.card (CorrC4C2 ⧸ corr11N) by rw [card]; decide)
  have ac := A.index_mul_card
  rw [hA,card] at ac
  exact ⟨ncard,⟨A,by omega,fun B hb => IsCyclic.subgroup_eq_iff_card_eq.mpr (by omega)⟩,corr11OrderFourCount⟩

private theorem corrVFourCounts : (corrCarriers CorrV).card=5 ∧
    ((corrCarriers CorrV).filter (fun S => S.card=2)).card=3 := by decide

theorem correspondenceExercise11KleinFourSmallerWitness :
    Nat.card {H : Subgroup CorrV // Nat.card H=2} = 3 ∧
    (∃! A : Subgroup (CorrV ⧸ corr13N), Nat.card A=1) := by
  let e := corrCarriersEquiv CorrV
  have identifies (H : Subgroup CorrV) : Nat.card H=2 ↔ (e H).val.card=2 := by
    have rep : (H : Set CorrV) = (e H).val := by
      change (H : Set CorrV) = ↑((Set.toFinite (H : Set CorrV)).toFinset)
      exact (Set.toFinite (H : Set CorrV)).coe_toFinset.symm
    rw [show Nat.card H = (e H).val.card from (congrArg Set.ncard rep).trans (Set.ncard_coe_finset _)]
  refine ⟨?_,⟨⊥,Subgroup.card_bot,fun A h => Subgroup.card_eq_one.mp h⟩⟩
  let equiv : {H : Subgroup CorrV // Nat.card H=2} ≃ {S : corrCarriers CorrV // S.val.card=2} :=
    e.subtypeEquiv identifies
  rw [Nat.card_congr equiv]
  have filters : Nat.card {S : corrCarriers CorrV // S.val.card=2} =
    ((corrCarriers CorrV).filter fun S => S.card=2).card := by
    exact (Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (p := fun S : Finset CorrV => S ∈ corrCarriers CorrV)
      (q := fun S => S.card=2))).trans (Nat.subtype_card _ (fun S => by simp [and_comm]))
  exact filters.trans corrVFourCounts.2

private abbrev corr13C8N : Subgroup (CorrC 8) := zpowers (Multiplicative.ofAdd (4 : ZMod 8))

theorem correspondenceExercise13C8AndV4Comparisons :
    Nat.card (Subgroup (CorrC 8)) = 4 ∧ Nat.card (Subgroup corr13C8N) = 2 ∧
    Nat.card (Subgroup (CorrC 8 ⧸ corr13C8N)) = 3 ∧
    Nat.card (Subgroup CorrV) = 5 ∧ Nat.card (Subgroup corr13N) = 2 ∧
    Nat.card (Subgroup (CorrV ⧸ corr13N)) = 2 := by
  let : IsCyclic (CorrC 8) := corrZModCyclic 8
  let : IsCyclic (CorrC 8 ⧸ corr13C8N) := isCyclic_of_surjective (QuotientGroup.mk' _) (QuotientGroup.mk'_surjective _)
  let : IsCyclic (CorrV ⧸ corr13N) := (corrQuotientOfSecond (G := CorrC 2) (H := CorrC 2)).isCyclic.mpr (corrZModCyclic 2)
  have cn : Nat.card corr13C8N=2 := by
    rw [Nat.card_zpowers]
    exact orderOf_eq_prime (by decide) (by decide)
  have vn : Nat.card corr13N=2 := by
    change Nat.card {x : CorrV // x.1=1} = 2
    let equiv : {x : CorrV // x.1=1} ≃ CorrC 2 :=
      { toFun := fun x => x.val.2
        invFun := fun x => ⟨(1,x),rfl⟩
        left_inv := fun x => Subtype.ext (Prod.ext x.property.symm rfl)
        right_inv := fun _ => rfl }
    exact (Nat.card_congr equiv).trans (Nat.card_zmod 2)
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  let : IsCyclic corr13N := isCyclic_of_prime_card vn
  have cq : Nat.card (CorrC 8 ⧸ corr13C8N)=4 := by
    have c := corr13C8N.index_mul_card
    rw [cn,show Nat.card (CorrC 8)=8 from Nat.card_zmod 8] at c
    change corr13C8N.index=4
    omega
  have vq : Nat.card (CorrV ⧸ corr13N)=2 :=
    (Nat.card_congr (corrQuotientOfSecond (G := CorrC 2) (H := CorrC 2)).toEquiv).trans (Nat.card_zmod 2)
  exact ⟨corrCyclicSubgroupCount.trans (by rw [show Nat.card (CorrC 8)=8 from Nat.card_zmod 8]; decide),
    corrCyclicSubgroupCount.trans (by rw [cn]; decide),
    corrCyclicSubgroupCount.trans (by rw [cq]; decide),
    (Nat.card_congr (corrCarriersEquiv CorrV)).trans ((Nat.card_eq_finsetCard _).trans corrVFourCounts.1),
    corrCyclicSubgroupCount.trans (by rw [vn]; decide),
    corrCyclicSubgroupCount.trans (by rw [vq]; decide)⟩

end

section

open Subgroup

private theorem corr15CyclicHavingFourSubgroups {Q : Type*} [Group Q] [Finite Q]
    (A B : Subgroup Q) (hA : ⊥ < A) (hB : A < B) (hTop : B < ⊤)
    (all : ∀ H : Subgroup Q, H=⊥ ∨ H=A ∨ H=B ∨ H=⊤) :
    IsCyclic Q ∧ ∃ p : ℕ, p.Prime ∧ Nat.card Q = p^3 := by
  classical
  obtain ⟨x,_,outside⟩ := not_le_iff_exists_mem_notMem.mp hTop.not_ge
  have full : zpowers x = ⊤ := by
    rcases all (zpowers x) with h | h | h | h
    · have hbot : x ∈ (⊥ : Subgroup Q) := h ▸ mem_zpowers x
      have incl : (⊥ : Subgroup Q) ≤ B := bot_le
      exact (outside (incl hbot)).elim
    · exact (outside (hB.le (h ▸ (mem_zpowers x))) |> False.elim)
    · exact (outside (h ▸ (mem_zpowers x)) |> False.elim)
    · exact h
  let : IsCyclic Q := isCyclic_iff_exists_zpowers_eq_top.mpr ⟨x,full⟩
  let n := Nat.card Q
  have nNe : n ≠ 1 := by
    intro e
    have topBot : (⊤ : Subgroup Q) = ⊥ := Subgroup.card_eq_one.mp ((Subgroup.card_top).trans e)
    exact hA.not_ge (topBot ▸ le_top)
  obtain ⟨p,hp,pdiv⟩ := Nat.exists_prime_and_dvd nNe
  have chain (H K : Subgroup Q) : H ≤ K ∨ K ≤ H := by
    rcases all H with rfl | rfl | rfl | rfl <;>
      rcases all K with rfl | rfl | rfl | rfl <;>
      first | exact Or.inl le_rfl | exact Or.inl bot_le | exact Or.inr bot_le |
        exact Or.inl le_top | exact Or.inr le_top | exact Or.inl hB.le | exact Or.inr hB.le
  have uniquePrime {q : ℕ} (hq : q.Prime) (qdiv : q ∣ n) : q=p := by
    obtain ⟨X,hX⟩ := corrCyclicIndexExists pdiv
    obtain ⟨Y,hY⟩ := corrCyclicIndexExists qdiv
    rcases chain X Y with h | h
    · have d := IsCyclic.subgroup_le_iff_index_dvd.mp h
      rw [hX,hY] at d
      exact (hp.eq_one_or_self_of_dvd _ d).resolve_left hq.ne_one
    · have d := IsCyclic.subgroup_le_iff_index_dvd.mp h
      rw [hX,hY] at d
      exact ((hq.eq_one_or_self_of_dvd _ d).resolve_left hp.ne_one).symm
  have power : n = p ^ n.primeFactorsList.length := Nat.eq_prime_pow_of_unique_prime_dvd Nat.card_pos.ne' uniquePrime
  let : Fintype (Subgroup Q) := Fintype.ofFinite _
  have listed : (Finset.univ : Finset (Subgroup Q)) = {⊥,A,B,⊤} := by
    ext H
    exact ⟨fun _ => by simpa only [Finset.mem_insert,Finset.mem_singleton] using all H,
      fun _ => Finset.mem_univ _⟩
  have count : Nat.card (Subgroup Q) = 4 := by
    rw [Nat.card_eq_fintype_card,← Finset.card_univ,listed]
    rw [Finset.card_insert_of_notMem,Finset.card_insert_of_notMem,Finset.card_insert_of_notMem,Finset.card_singleton]
    · simp [hTop.ne]
    · simp [hB.ne,hB.ne_top]
    · simp [hA.ne,hA.trans hB |>.ne, (hA.trans (hB.trans hTop)).ne]
  have divCount := corrCyclicSubgroupCount (G := Q)
  change Nat.card (Subgroup Q) = n.divisors.card at divCount
  rw [count,power,Nat.divisors_prime_pow hp,Finset.card_map,Finset.card_range] at divCount
  have exp : n.primeFactorsList.length = 3 := by omega
  exact ⟨inferInstance,⟨p,hp,power.trans (by rw [exp])⟩⟩

theorem correspondenceExercise15FourSubgroupsForcePrimeCube {G : Type*} [Group G] [Finite G]
    (N A B : Subgroup G) [N.Normal]
    (hA : N < A) (hB : A < B) (hTop : B < ⊤)
    (all : ∀ H : Subgroup G, N ≤ H → H=N ∨ H=A ∨ H=B ∨ H=⊤) :
    IsCyclic (G ⧸ N) ∧ ∃ p : ℕ, p.Prime ∧ Nat.card (G ⧸ N)=p^3 := by
  let e := (QuotientGroup.comapMk'OrderIso N).symm
  let A' := (⟨A,hA.le⟩ : Set.Ici N)
  let B' := (⟨B,hA.le.trans hB.le⟩ : Set.Ici N)
  let base : Set.Ici N := ⟨N,show N ≤ N from le_rfl⟩
  let full : Set.Ici N := ⟨⊤,show N ≤ ⊤ from le_top⟩
  have ebase : e base=⊥ := by
    change N.map (QuotientGroup.mk' N)=⊥
    ext x
    rw [mem_bot]
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact (QuotientGroup.eq_one_iff y).mpr hy
    · rintro rfl
      exact ⟨1,N.one_mem,map_one _⟩
  have efull : e full=⊤ := map_top_of_surjective _ (QuotientGroup.mk'_surjective N)
  apply corr15CyclicHavingFourSubgroups (e A') (e B')
  · rw [← ebase]; exact e.strictMono hA
  · exact e.strictMono hB
  · rw [← efull]; exact e.strictMono hTop
  · intro H
    obtain ⟨C,rfl⟩ := e.surjective H
    rcases all C.val C.property with h | h | h | h
    · exact Or.inl ((congrArg e (Subtype.ext h : C=base)).trans ebase)
    · exact Or.inr (Or.inl (congrArg e (Subtype.ext h : C=A')))
    · exact Or.inr (Or.inr (Or.inl (congrArg e (Subtype.ext h : C=B'))))
    · exact Or.inr (Or.inr (Or.inr ((congrArg e (Subtype.ext h : C=full)).trans efull)))

private abbrev Corr15G := CorrC 8 × CorrC 2
private abbrev corr15Pr : Corr15G →* CorrC 8 := MonoidHom.fst _ _
private abbrev corr15N : Subgroup Corr15G := corr15Pr.ker
private abbrev corr15a : Corr15G := (Multiplicative.ofAdd 1,1)
private abbrev corr15b : Corr15G := (1,Multiplicative.ofAdd 1)
private abbrev corr15A : Subgroup Corr15G := (zpowers (Multiplicative.ofAdd (4 : ZMod 8))).comap corr15Pr
private abbrev corr15B : Subgroup Corr15G := (zpowers (Multiplicative.ofAdd (2 : ZMod 8))).comap corr15Pr

theorem correspondenceExercise15C8TimesC2NotCyclic : ¬ IsCyclic Corr15G := by
  intro cyc
  obtain ⟨g,hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp cyc
  have ord := orderOf_eq_card_of_zpowers_eq_top hg
  have size : Nat.card Corr15G=16 := by rw [Nat.card_prod,show Nat.card (CorrC 8)=8 from Nat.card_zmod 8,show Nat.card (CorrC 2)=2 from Nat.card_zmod 2]
  have exp := orderOf_dvd_iff_pow_eq_one.mpr ((by decide : ∀ x : Corr15G, x^8=1) g)
  rw [ord,size] at exp
  exact (by decide : ¬ 16 ∣ 8) exp

theorem correspondenceExercise15C8TimesC2QuotientGenerator :
    corr15N = zpowers corr15b ∧
    orderOf (QuotientGroup.mk' corr15N corr15a)=8 ∧
    IsCyclic (Corr15G ⧸ corr15N) := by
  let e : (Corr15G ⧸ corr15N) ≃* CorrC 8 := corrQuotientOfSecond
  have mem : corr15b ∈ corr15N := rfl
  have size : Nat.card corr15N=2 := by
    change Nat.card {x : Corr15G // x.1=1} = 2
    exact (Nat.subtype_card ({1,corr15b} : Finset Corr15G) (by decide)).trans (by decide)
  have ord : orderOf corr15b=2 := orderOf_eq_prime (by decide) (by decide)
  have eq : zpowers corr15b = corr15N :=
    Subgroup.eq_of_le_of_card_ge (zpowers_le.mpr mem) (size.trans (Nat.card_zpowers corr15b |>.trans ord).symm).le
  refine ⟨eq.symm,?_,e.isCyclic.mpr (corrZModCyclic 8)⟩
  calc
    _ = orderOf (e (QuotientGroup.mk' corr15N corr15a)) := (orderOf_injective e.toMonoidHom e.injective _).symm
    _ = 8 := ZMod.addOrderOf_one 8

theorem correspondenceExercise15C8TimesC2ExactlyNamedChain :
    corr15N < corr15A ∧ corr15A < corr15B ∧ corr15B < ⊤ ∧
    (∀ H : Subgroup Corr15G, corr15N ≤ H → H=corr15N ∨ H=corr15A ∨ H=corr15B ∨ H=⊤) := by
  let : IsCyclic (CorrC 8) := corrZModCyclic 8
  let u := Multiplicative.ofAdd (4 : ZMod 8)
  let v := Multiplicative.ofAdd (2 : ZMod 8)
  have uc : Nat.card (zpowers u) = 2 := (Nat.card_zpowers u).trans (orderOf_eq_prime (by decide) (by decide))
  have vc : Nat.card (zpowers v) = 4 := (Nat.card_zpowers v).trans (by
    apply (orderOf_eq_iff (by decide : 0 < 4)).mpr
    refine ⟨by decide,fun m lt pos => ?_⟩
    exact (by decide : ∀ i : Fin 4, 0 < i.val → v^i.val≠1) ⟨m,lt⟩ pos)
  have bc : Nat.card (⊥ : Subgroup (CorrC 8)) = 1 := Subgroup.card_bot
  have tc : Nat.card (⊤ : Subgroup (CorrC 8)) = 8 := Subgroup.card_top.trans (Nat.card_zmod 8)
  have subStrict (X Y : Subgroup (CorrC 8)) (d : Nat.card X ∣ Nat.card Y) (ne : Nat.card X ≠ Nat.card Y) :
      X.comap corr15Pr < Y.comap corr15Pr := by
    have h : X < Y := lt_of_le_of_ne (IsCyclic.subgroup_le_iff_card_dvd.mpr d)
      (fun bad => ne (congrArg (fun S : Subgroup (CorrC 8) => Nat.card S) bad))
    exact strictMono_of_le_iff_le (fun _ _ => (comap_le_comap_of_surjective (f := corr15Pr) Prod.fst_surjective).symm) h
  refine ⟨?_,?_,?_,?_⟩
  · apply subStrict (⊥ : Subgroup (CorrC 8)) (zpowers u) <;> rw [bc,uc] <;> decide
  · apply subStrict (zpowers u) (zpowers v) <;> rw [uc,vc] <;> decide
  · rw [← comap_top corr15Pr]
    apply subStrict (zpowers v) (⊤ : Subgroup (CorrC 8)) <;> rw [vc,tc] <;> decide
  · intro H contain
    let J := H.map corr15Pr
    have back : J.comap corr15Pr = H := comap_map_eq_self contain
    have dvd : Nat.card J ∣ 8 := by simpa only [show Nat.card (CorrC 8)=8 from Nat.card_zmod 8] using J.card_subgroup_dvd_card
    have cases : Nat.card J = 1 ∨ Nat.card J = 2 ∨ Nat.card J = 4 ∨ Nat.card J = 8 :=
      (by decide : ∀ i : Fin 9, i.val ∣ 8 → i.val=1 ∨ i.val=2 ∨ i.val=4 ∨ i.val=8)
        ⟨_,Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) dvd)⟩ dvd
    rcases cases with h | h | h | h
    · exact Or.inl (back.symm.trans (congrArg (comap corr15Pr) (Subgroup.card_eq_one.mp h)))
    · exact Or.inr (Or.inl (back.symm.trans (congrArg (comap corr15Pr) (IsCyclic.subgroup_eq_iff_card_eq.mpr (h.trans uc.symm)))))
    · exact Or.inr (Or.inr (Or.inl (back.symm.trans (congrArg (comap corr15Pr) (IsCyclic.subgroup_eq_iff_card_eq.mpr (h.trans vc.symm))))))
    · exact Or.inr (Or.inr (Or.inr (back.symm.trans ((congrArg (comap corr15Pr)
        (IsCyclic.subgroup_eq_iff_card_eq.mpr (h.trans tc.symm))).trans (comap_top _)))))

end

section

open Subgroup

private abbrev Corr16A4 := alternatingGroup (Fin 4)

private def corr16Double1 : Corr16A4 := ⟨Equiv.swap 0 1 * Equiv.swap 2 3,Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
private def corr16Double2 : Corr16A4 := ⟨Equiv.swap 0 2 * Equiv.swap 1 3,Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
private def corr16Double3 : Corr16A4 := ⟨Equiv.swap 0 3 * Equiv.swap 1 2,Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
private def corr16Cycle : Corr16A4 := ⟨Equiv.swap 0 1 * Equiv.swap 1 2,Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
private def corr16KleinSet : Finset Corr16A4 := {1,corr16Double1,corr16Double2,corr16Double3}
private def corr16Klein : Subgroup Corr16A4 := ofDiv corr16KleinSet ⟨1,by decide⟩ (by decide)

private theorem corr16OnlyPowersOfFiniteOrder {G : Type*} [Group G] {x : G} {n : ℕ}
    (ord : orderOf x=n) (pos : 0 < n) :
    ∀ y, y ∈ zpowers x ↔ ∃ k : Fin n, x^k.val=y := by
  classical
  intro y
  have fin : IsOfFinOrder x := orderOf_pos_iff.mp (ord.symm ▸ pos)
  constructor
  · intro hy
    obtain ⟨m,hm,e⟩ := Finset.mem_image.mp (fin.mem_zpowers_iff_mem_range_orderOf.mp hy)
    exact ⟨⟨m,by rwa [← ord,← Finset.mem_range]⟩,e⟩
  · rintro ⟨k,rfl⟩
    exact npow_mem_zpowers _ _

private theorem corr16ExactTwoPowers (x : Corr16A4) (ord : orderOf x=2) (y : Corr16A4) :
    y ∈ zpowers x ↔ y=1 ∨ y=x := by
  rw [corr16OnlyPowersOfFiniteOrder ord (by decide)]
  constructor
  · rintro ⟨k,rfl⟩
    fin_cases k <;> simp
  · rintro (h | h)
    · exact ⟨0,(pow_zero x).trans h.symm⟩
    · exact ⟨1,(pow_one x).trans h.symm⟩

private theorem corr16ExactThreePowers (x : Corr16A4) (ord : orderOf x=3) (y : Corr16A4) :
    y ∈ zpowers x ↔ y=1 ∨ y=x ∨ y=x^2 := by
  rw [corr16OnlyPowersOfFiniteOrder ord (by decide)]
  constructor
  · rintro ⟨k,rfl⟩
    fin_cases k <;> simp
  · rintro (h | h | h)
    · exact ⟨0,(pow_zero x).trans h.symm⟩
    · exact ⟨1,(pow_one x).trans h.symm⟩
    · exact ⟨2,h.symm⟩

theorem correspondenceExercise16NamedConjugations :
    corr16Cycle*corr16Double1*corr16Cycle⁻¹ = corr16Double3 ∧
    corr16Cycle*corr16Double3*corr16Cycle⁻¹ = corr16Double2 ∧
    corr16Cycle*corr16Double2*corr16Cycle⁻¹ = corr16Double1 ∧
    (corr16Double1*corr16Cycle*corr16Double1⁻¹).val = Equiv.swap 0 3 * Equiv.swap 3 1 := by
  decide

theorem correspondenceExercise16NoOrderTwoCyclicSubgroupNormal (x : Corr16A4) (ord : orderOf x=2) :
    ¬ (zpowers x).Normal := by
  intro norm
  have sq : x^2=1 := (orderOf_dvd_iff_pow_eq_one).mp (by rw [ord])
  have ne : x≠1 := fun e => by rw [e,orderOf_one] at ord; contradiction
  have outside : corr16Cycle*x*corr16Cycle⁻¹ ≠ 1 ∧ corr16Cycle*x*corr16Cycle⁻¹ ≠ x :=
    (by decide : ∀ x : Corr16A4, x^2=1 → x≠1 →
      corr16Cycle*x*corr16Cycle⁻¹ ≠ 1 ∧ corr16Cycle*x*corr16Cycle⁻¹ ≠ x) x sq ne
  exact ((corr16ExactTwoPowers x ord _).mp (norm.conj_mem x (mem_zpowers x) corr16Cycle)).elim outside.1 outside.2

theorem correspondenceExercise16NoOrderThreeCyclicSubgroupNormal (x : Corr16A4) (ord : orderOf x=3) :
    ¬ (zpowers x).Normal := by
  intro norm
  have cube : x^3=1 := (orderOf_dvd_iff_pow_eq_one).mp (by rw [ord])
  have nonid : x≠1 := fun e => by rw [e,orderOf_one] at ord; contradiction
  have fixed : ∀ x : Corr16A4, x^3=1 → x≠1 →
      ∃ i : Fin 4, x.val i=i ∧ ∀ j : Fin 4, j≠i → x.val j≠j ∧ (x^2).val j≠j := by decide
  obtain ⟨i,hi,others⟩ := fixed x cube nonid
  obtain ⟨j,hj⟩ := exists_ne i
  have moves : ∀ i j : Fin 4, i≠j → ∃ g : Corr16A4,
      g ∈ corr16KleinSet ∧ g.val i=j := by decide
  obtain ⟨g,_,hg⟩ := moves i j hj.symm
  have conjugates : (g*x*g⁻¹).val j=j := by
    have formula : ∀ x g : Corr16A4, ∀ i j : Fin 4, g.val i=j → x.val i=i → (g*x*g⁻¹).val j=j := by decide
    exact formula x g i j hg hi
  have conjugateNonid : g*x*g⁻¹ ≠ 1 := by
    intro e
    apply nonid
    calc
      x = g⁻¹*(g*x*g⁻¹)*g := by group
      _ = 1 := by rw [e,mul_one,inv_mul_cancel]
  rcases (corr16ExactThreePowers x ord _).mp (norm.conj_mem x (mem_zpowers x) g) with h | h | h
  · exact conjugateNonid h
  · exact (others j hj).1 (h ▸ conjugates)
  · exact (others j hj).2 (h ▸ conjugates)

theorem correspondenceExercise16AlternatingFourSubgroupOrders (d : ℕ) (dvd : d ∣ 12) :
    (∃ H : Subgroup Corr16A4, Nat.card H=d) ↔ d ≠ 6 := by
  constructor
  · rintro ⟨H,h⟩ rfl
    exact Arche.Lessons.Cosets.Lagrange.a4HasNoSubgroupOfOrderSix H h
  · intro ne
    have list : d=1 ∨ d=2 ∨ d=3 ∨ d=4 ∨ d=12 :=
      (by decide : ∀ i : Fin 13, i.val ∣ 12 → i.val ≠ 6 →
        i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=12)
        ⟨_,Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) dvd)⟩ dvd ne
    rcases list with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⊥,Subgroup.card_bot⟩
    · exact ⟨zpowers corr16Double1,(Nat.card_zpowers _).trans (orderOf_eq_prime (by decide) (by decide))⟩
    · exact ⟨zpowers corr16Cycle,(Nat.card_zpowers _).trans (orderOf_eq_prime (by decide) (by decide))⟩
    · exact ⟨corr16Klein,(Nat.card_eq_finsetCard corr16KleinSet).trans (by decide)⟩
    · exact ⟨⊤,Subgroup.card_top.trans (by rw [nat_card_alternatingGroup,Nat.card_fin]; decide)⟩

end

section

open Subgroup

private theorem corr17CentralPrimeSubgroup {G : Type*} [Group G] [Finite G] {p n : ℕ}
    (prime : Nat.Prime p) (size : Nat.card G = p^(n+1)) :
    ∃ P : Subgroup G, P ≤ center G ∧ P.Normal ∧ Nat.card P = p := by
  let : Fact p.Prime := ⟨prime⟩
  have large : 1 < Nat.card G := by
    rw [size]
    exact one_lt_pow₀ prime.one_lt (Nat.succ_ne_zero n)
  let : Nontrivial G := (Finite.one_lt_card_iff_nontrivial).mp large
  let : Nontrivial (center G) := IsPGroup.center_nontrivial (IsPGroup.of_card size)
  obtain ⟨y,hy⟩ := exists_ne (1 : center G)
  have hy' : y.val ≠ 1 := fun e => hy (Subtype.ext e)
  have dvd := orderOf_dvd_natCard y.val
  rw [size] at dvd
  obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow prime).mp dvd
  cases j with
  | zero =>
    have e : orderOf y.val = 1 := hj
    exact (hy' (orderOf_eq_one_iff.mp e)).elim
  | succ j =>
    let z := y.val ^ (p^j)
    have zmem : z ∈ center G := (center G).pow_mem y.property _
    have zord : orderOf z = p := by
      change orderOf (y.val^(p^j))=p
      rw [orderOf_pow_of_dvd (pow_ne_zero _ prime.ne_zero) (by rw [hj,pow_succ]; exact dvd_mul_right _ _)]
      rw [hj,pow_succ,Nat.mul_div_cancel_left _ (pow_pos prime.pos _)]
    let P := zpowers z
    have incl : P ≤ center G := zpowers_le.mpr zmem
    have normal : P.Normal := by
      constructor
      intro x hx g
      have c := mem_center_iff.mp (incl hx) g
      rwa [c,mul_assoc,mul_inv_cancel,mul_one]
    exact ⟨P,incl,normal,(Nat.card_zpowers z).trans zord⟩

private theorem corr17CardComap {G : Type*} [Group G] [Finite G] (P : Subgroup G) [P.Normal]
    (H : Subgroup (G ⧸ P)) :
    Nat.card (H.comap (QuotientGroup.mk' P)) = Nat.card H * Nat.card P := by
  have a := (H.comap (QuotientGroup.mk' P)).index_mul_card
  have q := H.index_mul_card
  have p := P.index_mul_card
  rw [H.index_comap_of_surjective (QuotientGroup.mk'_surjective P),← p] at a
  change H.index * Nat.card (H.comap (QuotientGroup.mk' P)) = Nat.card (G ⧸ P) * Nat.card P at a
  rw [← q,mul_assoc] at a
  exact Nat.eq_of_mul_eq_mul_left H.index_pos a

theorem correspondenceExercise17NormalPrimePowerChain {G : Type*} [Group G] [Finite G]
    {p : ℕ} (prime : Nat.Prime p) (n : ℕ) (size : Nat.card G = p^n) :
    ∃ C : ℕ → Subgroup G, C 0 = ⊥ ∧ C n = ⊤ ∧
      (∀ k ≤ n, (C k).Normal ∧ Nat.card (C k) = p^k) ∧ (∀ k < n, C k < C (k+1)) := by
  induction n generalizing G with
  | zero =>
    refine ⟨fun _ => ⊥,rfl,?_,?_,fun _ h => (Nat.not_lt_zero _ h).elim⟩
    · symm
      apply Subgroup.card_eq_one.mp
      rw [Subgroup.card_top,size,pow_zero]
    · intro k hk
      obtain rfl : k=0 := Nat.eq_zero_of_le_zero hk
      exact ⟨inferInstance,(Subgroup.card_bot).trans (pow_zero p).symm⟩
  | succ n ih =>
    obtain ⟨P,_,normal,pcard⟩ := corr17CentralPrimeSubgroup prime size
    let : P.Normal := normal
    let q := QuotientGroup.mk' P
    have small : Nat.card (G ⧸ P) = p^n := by
      have d := P.index_mul_card
      rw [pcard,size,pow_succ] at d
      exact Nat.eq_of_mul_eq_mul_right prime.pos d
    obtain ⟨Q,q0,qn,terms,strict⟩ := ih small
    let C : ℕ → Subgroup G
      | 0 => ⊥
      | k+1 => (Q k).comap q
    refine ⟨C,rfl,?_,?_,?_⟩
    · change (Q n).comap q=⊤
      rw [qn,Subgroup.comap_top]
    · intro k hk
      cases k with
      | zero => exact ⟨inferInstance,(Subgroup.card_bot).trans (pow_zero p).symm⟩
      | succ k =>
        obtain ⟨hn,hc⟩ := terms k (Nat.le_of_succ_le_succ hk)
        change ((Q k).comap q).Normal ∧ Nat.card ((Q k).comap q)=p^(k+1)
        let : (Q k).Normal := hn
        exact ⟨inferInstance,(corr17CardComap P (Q k)).trans (by rw [hc,pcard,pow_succ])⟩
    · intro k hk
      cases k with
      | zero =>
        change (⊥ : Subgroup G) < (Q 0).comap q
        rw [q0]
        change (⊥ : Subgroup G) < q.ker
        rw [QuotientGroup.ker_mk']
        apply bot_lt_iff_ne_bot.mpr
        intro e
        rw [e,Subgroup.card_bot] at pcard
        exact prime.ne_one pcard.symm
      | succ k =>
        change (Q k).comap q < (Q (k+1)).comap q
        exact (QuotientGroup.comapMk'OrderIso P).strictMono (strict k (Nat.lt_of_succ_lt_succ hk))

theorem correspondenceExercise17NormalSubgroupOfEachDivisor {G : Type*} [Group G] [Finite G]
    {p n d : ℕ} (prime : Nat.Prime p) (size : Nat.card G = p^n) (div : d ∣ Nat.card G) :
    ∃ H : Subgroup G, H.Normal ∧ Nat.card H = d := by
  obtain ⟨C,_,_,terms,_⟩ := correspondenceExercise17NormalPrimePowerChain prime n size
  rw [size] at div
  obtain ⟨k,hk,rfl⟩ := (Nat.dvd_prime_pow prime).mp div
  exact ⟨C k,terms k hk⟩

end

section

open DihedralGroup Subgroup
open scoped BigOperators

private def corr19Reduction {k n : ℕ} (dv : k ∣ n) : DihedralGroup n →* DihedralGroup k where
  toFun
  | r i => r (ZMod.castHom dv (ZMod k) i)
  | sr i => sr (ZMod.castHom dv (ZMod k) i)
  map_one' := by change r (ZMod.castHom dv (ZMod k) 0) = 1; rw [map_zero,r_zero]
  map_mul' := by rintro (a | a) (b | b) <;> simp only [r_mul_r,r_mul_sr,sr_mul_r,sr_mul_sr,map_add,map_sub]

private theorem corr19ReductionSurjective {k n : ℕ} (dv : k ∣ n) : Function.Surjective (corr19Reduction dv) := by
  rintro (i | i)
  · obtain ⟨j,rfl⟩ := ZMod.castHom_surjective dv i; exact ⟨r j,rfl⟩
  · obtain ⟨j,rfl⟩ := ZMod.castHom_surjective dv i; exact ⟨sr j,rfl⟩

abbrev corr19Nk (n k : ℕ) : Subgroup (DihedralGroup n) := zpowers (r (k : ZMod n))

private theorem corr19ReductionKernel {k n : ℕ} (dv : k ∣ n) : corr19Nk n k = (corr19Reduction dv).ker := by
  apply le_antisymm
  · apply zpowers_le.mpr
    change r (ZMod.castHom dv (ZMod k) (k : ZMod n)) = 1
    rw [map_natCast,ZMod.natCast_self,r_zero]
  · intro x hx
    cases x with
    | sr i => nomatch hx
    | r i =>
      obtain ⟨j,rfl⟩ := ZMod.intCast_surjective i
      change r (ZMod.castHom dv (ZMod k) (j : ZMod n)) = r 0 at hx
      rw [map_intCast] at hx
      obtain ⟨t,rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd j k).mp (r.inj hx)
      exact mem_zpowers_iff.mpr ⟨t,by rw [r_zpow,Int.cast_mul,Int.cast_natCast]⟩

theorem correspondenceExercise19RotationKernelNormal {k n : ℕ} [NeZero n] (_dv : k ∣ n) : (corr19Nk n k).Normal := by
  have inside : corr19Nk n k ≤ zpowers (r (1 : ZMod n)) := zpowers_le.mpr
    (by rw [← r_one_pow]; exact npow_mem_zpowers _ _)
  exact Arche.Lessons.Cosets.NormalSubgroups.dihedralRotationSubgroupsNormalByGeneratorTest _ inside

noncomputable def correspondenceExercise19QuotientAsDihedral {k n : ℕ} (dv : k ∣ n)
    [(corr19Nk n k).Normal] : DihedralGroup n ⧸ corr19Nk n k ≃* DihedralGroup k :=
  QuotientGroup.liftEquiv _ (corr19ReductionSurjective dv) (corr19ReductionKernel dv)

theorem correspondenceExercise19NamedImages {k n : ℕ} [NeZero k] [NeZero n] (dv : k ∣ n)
    [(corr19Nk n k).Normal] :
    let q := QuotientGroup.mk' (corr19Nk n k)
    Nat.card (DihedralGroup n ⧸ corr19Nk n k) = 2*k ∧ orderOf (q (r 1)) = k ∧ orderOf (q (sr 0)) = 2 ∧
    q (sr 0) ∉ zpowers (q (r 1)) ∧ q (sr 0) * q (r 1) * (q (sr 0))⁻¹ = (q (r 1))⁻¹ := by
  let e := correspondenceExercise19QuotientAsDihedral dv
  let q := QuotientGroup.mk' (corr19Nk n k)
  have er : e (q (r 1)) = r 1 := by change r (ZMod.castHom dv _ 1)=r 1; rw [map_one]
  have es : e (q (sr 0)) = sr 0 := by change sr (ZMod.castHom dv _ 0)=sr 0; rw [map_zero]
  refine ⟨(Nat.card_congr e.toEquiv).trans ?_, ?_, ?_, ?_, ?_⟩
  · rw [Nat.card_eq_fintype_card,DihedralGroup.card,mul_comm]
  · calc
      orderOf (q (r 1)) = orderOf (e (q (r 1))) := (orderOf_injective e.toMonoidHom e.injective _).symm
      _ = k := by rw [er,orderOf_r_one]
  · calc
      orderOf (q (sr 0)) = orderOf (e (q (sr 0))) := (orderOf_injective e.toMonoidHom e.injective _).symm
      _ = 2 := by rw [es,orderOf_sr]
  · intro h
    obtain ⟨j,hj⟩ := mem_zpowers_iff.mp h
    have mapped := congrArg e hj
    rw [map_zpow,er,es,r_zpow] at mapped
    contradiction
  · apply e.injective
    change e (q (sr 0) * q (r 1) * (q (sr 0))⁻¹) = e ((q (r 1))⁻¹)
    simp only [map_mul,map_inv,er,es,sr_mul_r,zero_add,inv_sr,sr_mul_sr,zero_sub,inv_r]

private def corr19Rotations {n : ℕ} (A : AddSubgroup (ZMod n)) : Subgroup (DihedralGroup n) where
  carrier := {x | match x with | r i => i ∈ A | sr _ => False}
  one_mem' := A.zero_mem
  mul_mem' := by
    intro x y hx hy
    cases x with
    | r i =>
      cases y with
      | r j => exact A.add_mem hx hy
      | sr j => exact hy.elim
    | sr i => exact hx.elim
  inv_mem' := by
    intro x hx
    cases x with
    | r i => exact A.neg_mem hx
    | sr i => exact hx.elim

private def corr19Mixed {n : ℕ} (A : AddSubgroup (ZMod n)) (c : ZMod n ⧸ A) : Subgroup (DihedralGroup n) where
  carrier := {x | match x with | r i => i ∈ A | sr i => (i : ZMod n ⧸ A) = c}
  one_mem' := A.zero_mem
  mul_mem' := by
    intro x y hx hy
    let q := QuotientAddGroup.mk' A
    cases x with
    | r i =>
      have hi : q i = 0 := (QuotientAddGroup.eq_zero_iff _).mpr hx
      cases y with
      | r j => exact A.add_mem hx hy
      | sr j =>
        change q j = c at hy
        change q (j-i)=c
        rw [map_sub,hi,sub_zero,hy]
    | sr i =>
      change q i=c at hx
      cases y with
      | r j =>
        have hj : q j=0 := (QuotientAddGroup.eq_zero_iff _).mpr hy
        change q (i+j)=c
        rw [map_add,hj,add_zero,hx]
      | sr j =>
        change q j=c at hy
        change j-i ∈ A
        exact (QuotientAddGroup.eq_zero_iff _).mp (show q (j-i)=0 by rw [map_sub,hx,hy,sub_self])
  inv_mem' := by
    intro x hx
    cases x with
    | r i => exact A.neg_mem hx
    | sr i => exact hx

private def corr19RotationCore {n : ℕ} (H : Subgroup (DihedralGroup n)) : AddSubgroup (ZMod n) where
  carrier := {i | r i ∈ H}
  zero_mem' := H.one_mem
  add_mem' {_ _} hx hy := H.mul_mem hx hy
  neg_mem' {_} hx := H.inv_mem hx

private theorem corr19ReflectionFibre {n : ℕ} (H : Subgroup (DihedralGroup n)) (i j : ZMod n)
    (hi : sr i ∈ H) : sr j ∈ H ↔ (j : ZMod n ⧸ corr19RotationCore H) = i := by
  let q := QuotientAddGroup.mk' (corr19RotationCore H)
  constructor
  · intro hj
    have k : j-i ∈ corr19RotationCore H := H.mul_mem hi hj
    have zero : q (j-i)=0 := (QuotientAddGroup.eq_zero_iff _).mpr k
    rw [map_sub] at zero
    exact sub_eq_zero.mp zero
  · intro e
    have k : j-i ∈ corr19RotationCore H := (QuotientAddGroup.eq_zero_iff _).mp (by
      change q (j-i)=0
      rw [map_sub,show q j=q i from e,sub_self])
    have m := H.mul_mem hi (show r (j-i) ∈ H from k)
    have add : i+(j-i)=j := by abel
    rw [sr_mul_r,add] at m
    exact m

noncomputable def correspondenceExercise19SubgroupsByRotationAndReflection (n : ℕ) :
    (AddSubgroup (ZMod n) ⊕ Σ A : AddSubgroup (ZMod n), ZMod n ⧸ A) ≃ Subgroup (DihedralGroup n) := by
  let f : (AddSubgroup (ZMod n) ⊕ Σ A : AddSubgroup (ZMod n), ZMod n ⧸ A) →
      Subgroup (DihedralGroup n) := Sum.elim corr19Rotations (fun s => corr19Mixed s.1 s.2)
  have rotCore (t : AddSubgroup (ZMod n) ⊕ Σ A : AddSubgroup (ZMod n), ZMod n ⧸ A) :
      corr19RotationCore (f t) = t.elim id Sigma.fst := by
    cases t with
    | inl a => rfl
    | inr b => rfl
  have inj : Function.Injective f := by
    intro x y eq
    have eqR := (rotCore x).symm.trans ((congrArg corr19RotationCore eq).trans (rotCore y))
    rcases x with A | ⟨A,u⟩ <;> rcases y with B | ⟨B,v⟩
    · exact congrArg Sum.inl eqR
    · obtain ⟨a,ha⟩ := QuotientAddGroup.mk'_surjective B v
      have m : sr a ∈ f (Sum.inr ⟨B,v⟩) := ha
      rw [← eq] at m
      exact m.elim
    · obtain ⟨a,ha⟩ := QuotientAddGroup.mk'_surjective A u
      have m : sr a ∈ f (Sum.inr ⟨A,u⟩) := ha
      rw [eq] at m
      exact m.elim
    · change A=B at eqR
      subst B
      obtain ⟨a,ha⟩ := QuotientAddGroup.mk'_surjective A u
      have m : sr a ∈ f (Sum.inr ⟨A,u⟩) := ha
      rw [eq] at m
      have hv : (a : ZMod n ⧸ A) = v := m
      change (a : ZMod n ⧸ A) = u at ha
      rw [ha] at hv
      subst v
      rfl
  have onto : Function.Surjective f := by
    intro H
    let A := corr19RotationCore H
    by_cases reflection : ∃ a : ZMod n, sr a ∈ H
    · obtain ⟨a,h⟩ := reflection
      refine ⟨Sum.inr ⟨A,(a : ZMod n ⧸ A)⟩,Subgroup.ext fun x => ?_⟩
      cases x with
      | r i => rfl
      | sr i => exact (corr19ReflectionFibre H a i h).symm
    · refine ⟨Sum.inl A,Subgroup.ext fun x => ?_⟩
      cases x with
      | r i => rfl
      | sr i => exact ⟨False.elim,fun h => reflection ⟨i,h⟩⟩
  exact Equiv.ofBijective f ⟨inj,onto⟩

private theorem corr19CyclicIndexExists {A : Type*} [AddGroup A] [IsAddCyclic A]
    {d : ℕ} (dv : d ∣ Nat.card A) : ∃ H : AddSubgroup A, H.index = d := by
  obtain ⟨g,hg⟩ := isAddCyclic_iff_exists_zmultiples_eq_top.mp (show IsAddCyclic A from inferInstance)
  refine ⟨AddSubgroup.zmultiples ((d : ℤ) • g),?_⟩
  rw [AddSubgroup.index_zmultiples_zsmul hg, addOrderOf_eq_card_of_zmultiples_eq_top hg,
    Int.gcd_natCast_natCast,Nat.gcd_eq_left dv]

private noncomputable def corr19CyclicSubgroupsDivisors (n : ℕ) [NeZero n] :
    AddSubgroup (ZMod n) ≃ n.divisors := by
  have cyc : IsAddCyclic (ZMod n) := isAddCyclic_iff_exists_zmultiples_eq_top.mpr
    ⟨1,eq_top_iff.mpr (fun x _ => by
      obtain ⟨z,rfl⟩ := ZMod.intCast_surjective x
      exact AddSubgroup.mem_zmultiples_iff.mpr ⟨z,zsmul_one z⟩)⟩
  let : IsAddCyclic (ZMod n) := cyc
  let f (A : AddSubgroup (ZMod n)) : n.divisors :=
    ⟨A.index,Nat.mem_divisors.mpr ⟨by simpa only [Nat.card_zmod] using A.index_dvd_card,NeZero.ne n⟩⟩
  apply Equiv.ofBijective f
  constructor
  · intro A B e
    exact (IsAddCyclic.addSubgroup_eq_iff_index_eq).mpr (congrArg Subtype.val e)
  · intro d
    have dv : d.val ∣ Nat.card (ZMod n) := by rw [Nat.card_zmod]; exact (Nat.mem_divisors.mp d.property).1
    obtain ⟨A,hA⟩ := corr19CyclicIndexExists dv
    exact ⟨A,Subtype.ext hA⟩

theorem correspondenceExercise19DihedralSubgroupCount (n : ℕ) [NeZero n] :
    Nat.card (Subgroup (DihedralGroup n)) = n.divisors.card + ∑ d ∈ n.divisors, d := by
  classical
  let e := corr19CyclicSubgroupsDivisors n
  let _ : Fintype (AddSubgroup (ZMod n)) := Fintype.ofEquiv _ e.symm
  have eqIndex (A : AddSubgroup (ZMod n)) : (e A).val = A.index := rfl
  have summation : (∑ A : AddSubgroup (ZMod n), A.index) = ∑ d ∈ n.divisors, d := by
    calc
      _ = ∑ d : n.divisors, d.val := Fintype.sum_equiv e _ _ (fun A => (eqIndex A).symm)
      _ = _ := Finset.sum_coe_sort n.divisors (fun d : ℕ => d)
  rw [← Nat.card_congr (correspondenceExercise19SubgroupsByRotationAndReflection n),Nat.card_sum,
    Nat.card_congr e,Nat.card_eq_finsetCard,Nat.card_sigma]
  exact congrArg (_+·) summation

theorem correspondenceExercise19SubgroupsAboveCount {n k : ℕ} [NeZero n] [NeZero k] (dv : k ∣ n)
    [(corr19Nk n k).Normal] :
    Nat.card {H : Subgroup (DihedralGroup n) // corr19Nk n k ≤ H} = k.divisors.card + ∑ d ∈ k.divisors, d := by
  calc
    _ = Nat.card (Subgroup (DihedralGroup n ⧸ corr19Nk n k)) :=
      Nat.card_congr (QuotientGroup.comapMk'OrderIso (corr19Nk n k)).symm.toEquiv
    _ = Nat.card (Subgroup (DihedralGroup k)) :=
      Nat.card_congr (correspondenceExercise19QuotientAsDihedral dv).mapSubgroup.toEquiv
    _ = _ := correspondenceExercise19DihedralSubgroupCount k

theorem correspondenceExercise19FirstSixCounts :
    Nat.card (Subgroup (DihedralGroup 1)) = 2 ∧ Nat.card (Subgroup (DihedralGroup 2)) = 5 ∧
    Nat.card (Subgroup (DihedralGroup 3)) = 6 ∧ Nat.card (Subgroup (DihedralGroup 4)) = 10 ∧
    Nat.card (Subgroup (DihedralGroup 5)) = 8 ∧ Nat.card (Subgroup (DihedralGroup 6)) = 16 := by
  simp only [correspondenceExercise19DihedralSubgroupCount]
  decide

end

section

open DihedralGroup Subgroup

private abbrev corr19AddReduction {d n : ℕ} (dv : d ∣ n) : ZMod n →+ ZMod d :=
  (ZMod.castHom dv (ZMod d)).toAddMonoidHom

private theorem corr19AddReductionKernel {d n : ℕ} (dv : d ∣ n) :
    (corr19AddReduction dv).ker = AddSubgroup.zmultiples (d : ZMod n) := by
  ext x
  obtain ⟨t,rfl⟩ := ZMod.intCast_surjective x
  constructor
  · intro hx
    change ZMod.castHom dv (ZMod d) (t : ZMod n) = 0 at hx
    rw [map_intCast] at hx
    obtain ⟨k,rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd t d).mp hx
    exact AddSubgroup.mem_zmultiples_iff.mpr ⟨k,by rw [zsmul_eq_mul,Int.cast_mul,Int.cast_natCast,mul_comm]⟩
  · rintro hx
    obtain ⟨k,hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
    change ZMod.castHom dv (ZMod d) (t : ZMod n) = 0
    rw [← hk]
    change (corr19AddReduction dv) (k • (d : ZMod n)) = 0
    rw [map_zsmul]
    change k • (ZMod.castHom dv (ZMod d) (d : ZMod n)) = 0
    rw [map_natCast,ZMod.natCast_self,zsmul_zero]

noncomputable def correspondenceExercise19ReflectionLabelsByResidues {d n : ℕ} (dv : d ∣ n) :
    (ZMod n ⧸ AddSubgroup.zmultiples (d : ZMod n)) ≃+ ZMod d :=
  (QuotientAddGroup.quotientAddEquivOfEq (corr19AddReductionKernel dv).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective (corr19AddReduction dv) (ZMod.castHom_surjective dv))

theorem correspondenceExercise19ReflectionLabelsAreResidues {d n : ℕ} (dv : d ∣ n) (i j : ℤ) :
    ((i : ZMod n) : ZMod n ⧸ AddSubgroup.zmultiples (d : ZMod n)) =
      ((j : ZMod n) : ZMod n ⧸ AddSubgroup.zmultiples (d : ZMod n)) ↔ i ≡ j [ZMOD (d : ℤ)] := by
  let e := correspondenceExercise19ReflectionLabelsByResidues dv
  rw [← e.injective.eq_iff]
  change ZMod.castHom dv (ZMod d) (i : ZMod n) = ZMod.castHom dv (ZMod d) (j : ZMod n) ↔ _
  rw [map_intCast,map_intCast,ZMod.intCast_eq_intCast_iff]

theorem correspondenceExercise19RotationIntersectionIndex {n : ℕ} [NeZero n] (H : Subgroup (DihedralGroup n)) :
    let A := corr19RotationCore H
    let d := A.index
    d ∣ n ∧ A = AddSubgroup.zmultiples (d : ZMod n) ∧
      ∀ k : ℕ, corr19Nk n k ≤ H ↔ d ∣ k := by
  let A := corr19RotationCore H
  let d := A.index
  have dv : d ∣ n := by simpa only [Nat.card_zmod] using A.index_dvd_card
  have cyc : IsAddCyclic (ZMod n) := isAddCyclic_iff_exists_zmultiples_eq_top.mpr
    ⟨1,eq_top_iff.mpr (fun x _ => by
      obtain ⟨k,rfl⟩ := ZMod.intCast_surjective x
      exact AddSubgroup.mem_zmultiples_iff.mpr ⟨k,zsmul_one k⟩)⟩
  let : IsAddCyclic (ZMod n) := cyc
  have gen : AddSubgroup.zmultiples (1 : ZMod n) = ⊤ := by
    apply eq_top_iff.mpr
    intro x _
    obtain ⟨k,rfl⟩ := ZMod.intCast_surjective x
    exact AddSubgroup.mem_zmultiples_iff.mpr ⟨k,zsmul_one k⟩
  have equality : A = AddSubgroup.zmultiples (d : ZMod n) := by
    apply IsAddCyclic.addSubgroup_eq_iff_index_eq.mpr
    change d = (AddSubgroup.zmultiples (d : ZMod n)).index
    have cast : (d : ZMod n) = (d : ℤ) • (1 : ZMod n) := by rw [zsmul_one,Int.cast_natCast]
    rw [cast,AddSubgroup.index_zmultiples_zsmul gen,
      ZMod.addOrderOf_one,Int.gcd_natCast_natCast,Nat.gcd_eq_left dv]
  refine ⟨dv,equality,fun k =>?_⟩
  change zpowers (r (k : ZMod n)) ≤ H ↔ d ∣ k
  rw [zpowers_le]
  change (k : ZMod n) ∈ A ↔ _
  have ker : (k : ZMod n) ∈ (corr19AddReduction dv).ker ↔ d ∣ k := by
    change ZMod.castHom dv (ZMod d) (k : ZMod n) = 0 ↔ _
    rw [map_natCast,ZMod.natCast_eq_zero_iff]
  have hi : A = (corr19AddReduction dv).ker := equality.trans (corr19AddReductionKernel dv).symm
  rw [hi]
  exact ker

end

section

open Subgroup

theorem correspondenceExercise11UniqueWhenAbove {G : Type*} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] (k : ℕ)
    (unique : ∃! K : Subgroup (G ⧸ N), Nat.card K=k) :
    ∃! H : Subgroup G, N ≤ H ∧ Nat.card H=k*Nat.card N := by
  let e := QuotientGroup.comapMk'OrderIso N
  obtain ⟨K,hK,only⟩ := unique
  refine ⟨(e K).val,⟨(e K).property,?_⟩,?_⟩
  · exact (corr17CardComap N K).trans (by rw [hK])
  · intro H hh
    let L := e.symm ⟨H,hh.1⟩
    have eL : (e L).val=H := congrArg Subtype.val (e.apply_symm_apply _)
    have size := corr17CardComap N L
    change Nat.card (e L).val = Nat.card L * Nat.card N at size
    rw [eL,hh.2] at size
    have eq : L=K := only L (Nat.eq_of_mul_eq_mul_right Nat.card_pos size.symm)
    exact eL.symm.trans (congrArg (fun S : Subgroup (G ⧸ N) => (e S).val) eq)

theorem correspondenceExercise13C8EqualityAndV4Strict :
    Nat.card (Subgroup (CorrC 8)) = Nat.card (Subgroup corr13C8N) + Nat.card (Subgroup (CorrC 8 ⧸ corr13C8N)) - 1 ∧
    Nat.card (Subgroup corr13N) + Nat.card (Subgroup (CorrV ⧸ corr13N)) - 1 < Nat.card (Subgroup CorrV) := by
  obtain ⟨g,n,q,v,vn,vq⟩ := correspondenceExercise13C8AndV4Comparisons
  rw [g,n,q,v,vn,vq]
  decide

private theorem corr15TwoSubgroupsIffPrimeCard {Q : Type*} [Group Q] [Nontrivial Q] :
    (∀ H : Subgroup Q, H=⊥ ∨ H=⊤) ↔ Nat.Prime (Nat.card Q) := by
  constructor
  · intro only
    obtain ⟨x,nx⟩ := exists_ne (1 : Q)
    have full : zpowers x=⊤ := by
      rcases only (zpowers x) with h | h
      · exact (nx (Subgroup.mem_bot.mp (h ▸ mem_zpowers x))).elim
      · exact h
    let : IsCyclic Q := isCyclic_iff_exists_zpowers_eq_top.mpr ⟨x,full⟩
    have finite : Finite Q := by
      apply Nat.finite_of_card_ne_zero
      intro count
      have infiniteOrder := (orderOf_eq_card_of_zpowers_eq_top full).trans count
      have sq : x^(2 : ℤ) ≠ 1 := by
        rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast]
        exact (orderOf_eq_zero_iff'.mp infiniteOrder) 2 (by decide)
      have hd : (zpowers (x^(2 : ℤ))).index = 2 := by rw [Subgroup.index_zpowers_zpow full,infiniteOrder]; decide
      rcases only (zpowers (x^(2 : ℤ))) with h | h
      · exact sq (Subgroup.mem_bot.mp (h ▸ mem_zpowers _))
      · rw [h,index_top] at hd
        omega
    let : Finite Q := finite
    refine Nat.prime_def_lt.mpr ⟨Finite.one_lt_card,?_⟩
    intro m lt div
    obtain ⟨H,h⟩ := corrCyclicIndexExists div
    rcases only H with rfl | rfl
    · simp [index_bot] at h
      exact (lt.ne h.symm).elim
    · simpa only [index_top] using h.symm
  · intro prime H
    let : Finite Q := Nat.finite_of_card_ne_zero prime.ne_zero
    rcases prime.eq_one_or_self_of_dvd _ H.card_subgroup_dvd_card with h | h
    · exact Or.inl (Subgroup.card_eq_one.mp h)
    · exact Or.inr (H.eq_top_of_card_eq h)

theorem correspondenceExercise15PrimeIndexIffNoIntermediate {G : Type*} [Group G]
    (N : Subgroup G) [N.Normal] (proper : N ≠ ⊤) :
    (∀ H : Subgroup G, N ≤ H → H = N ∨ H=⊤) ↔ Nat.Prime N.index := by
  let : Nontrivial (G ⧸ N) := (QuotientGroup.nontrivial_iff).mpr proper
  let e := QuotientGroup.comapMk'OrderIso N
  have eb : e ⊥ = ⟨N,show N ≤ N from le_rfl⟩ := by
    apply Subtype.ext
    change (QuotientGroup.mk' N).ker=N
    exact QuotientGroup.ker_mk' N
  have et : e ⊤ = ⟨⊤,show N ≤ ⊤ from le_top⟩ := by
    apply Subtype.ext
    exact Subgroup.comap_top _
  have both : (∀ H : Subgroup G, N ≤ H → H=N ∨ H=⊤) ↔
      (∀ K : Subgroup (G ⧸ N), K=⊥ ∨ K=⊤) := by
    constructor
    · intro h K
      rcases h (e K).val (e K).property with hn | ht
      · exact Or.inl (e.injective ((Subtype.ext hn).trans eb.symm))
      · exact Or.inr (e.injective ((Subtype.ext ht).trans et.symm))
    · intro h H hn
      let K := e.symm ⟨H,hn⟩
      have ee : e K = ⟨H,hn⟩ := e.apply_symm_apply _
      rcases h K with hb | ht
      · exact Or.inl (congrArg Subtype.val (ee.symm.trans ((congrArg e hb).trans eb)))
      · exact Or.inr (congrArg Subtype.val (ee.symm.trans ((congrArg e ht).trans et)))
  exact both.trans corr15TwoSubgroupsIffPrimeCard

end

end Arche.Lessons.Homomorphisms.Correspondence
