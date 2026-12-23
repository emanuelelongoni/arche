import Mathlib
import Arche.Lessons.Homomorphisms.SecondIsomorphism
import Arche.Lessons.Cosets.DedekindLaw

import Arche.Lessons.Homomorphisms.Correspondence
import Mathlib.Data.ZMod.QuotientGroup
import Arche.Lessons.Cosets.SubgroupProducts
import Arche.Lessons.Cosets.NormalSubgroups
import Arche.Lessons.Cosets.Lagrange
namespace Arche.Lessons.Homomorphisms.Butterfly

open Subgroup
open Arche.Lessons.Homomorphisms.SecondIsomorphism
open scoped Pointwise

section Normality

variable {G : Type*} [Group G]

abbrev wingTop (A₀ C : Subgroup G) := A₀ ⊔ C
abbrev wingBottom (A₀ V : Subgroup G) := A₀ ⊔ V
abbrev bodyBottom (A₀ C V : Subgroup G) := (A₀ ⊓ C) ⊔ V

private theorem joinAsNormalizedProduct (C A₀ : Subgroup G) (h : C ≤ normalizer A₀) :
    ((A₀ ⊔ C : Subgroup G) : Set G) = (A₀ : Set G) * (C : Set G) := by
  rw [sup_comm, ← productOfNormalizerSubgroupsIsJoin C A₀ h]
  exact normalizedProductCommutes C A₀ h

private theorem normalizerOfProductDirect (C U V : Subgroup G) (hU : C ≤ normalizer U)
    (hV : C ≤ normalizer V) (product : ((U ⊔ V : Subgroup G) : Set G) = (U : Set G) * V) :
    C ≤ normalizer (U ⊔ V : Subgroup G) := by
  apply Subgroup.le_normalizer_iff.mpr
  intro c hc y hy
  change y ∈ ((U ⊔ V : Subgroup G) : Set G) at hy
  rw [product] at hy
  obtain ⟨u,hu,v,hv,rfl⟩ := hy
  have h₁ := (Subgroup.mem_set_normalizer_iff.mp (hU hc) u).mp hu
  have h₂ := (Subgroup.mem_set_normalizer_iff.mp (hV hc) v).mp hv
  change c*(u*v)*c⁻¹ ∈ ((U ⊔ V : Subgroup G) : Set G)
  rw [product]
  exact ⟨c*u*c⁻¹,h₁,c*v*c⁻¹,h₂,by group⟩

private theorem normalizesOverlapDirect (A₀ C : Subgroup G) (h : C ≤ normalizer A₀) :
    C ≤ normalizer (A₀ ⊓ C : Subgroup G) := by
  apply Subgroup.le_normalizer_iff.mpr
  intro x hx a ha
  exact ⟨(Subgroup.mem_set_normalizer_iff.mp (h hx) a).mp ha.1,
    C.mul_mem (C.mul_mem hx ha.2) (C.inv_mem hx)⟩

-- butterfly-normality.proof-conjugate-by-hand
theorem overlapNormalByConjugation (A₀ C : Subgroup G) (h : C ≤ normalizer A₀) :
    ((A₀ ⊓ C : Subgroup G).subgroupOf C).Normal :=
  (Subgroup.normal_subgroupOf_iff_le_normalizer inf_le_right).mpr (normalizesOverlapDirect A₀ C h)

theorem wingTopAndBottomAreProducts (A₀ C V : Subgroup G) (h : C ≤ normalizer A₀) (hv : V ≤ C) :
    (↑(wingTop A₀ C) : Set G) = (A₀ : Set G) * C ∧
    (↑(wingBottom A₀ V) : Set G) = (A₀ : Set G) * V :=
  ⟨joinAsNormalizedProduct C A₀ h,joinAsNormalizedProduct V A₀ (hv.trans h)⟩

theorem butterflyBodyProductTwoOrders (A₀ C V : Subgroup G) (h : C ≤ normalizer A₀) (hv : V ≤ C) :
    (↑(bodyBottom A₀ C V) : Set G) = (↑(A₀ ⊓ C : Subgroup G) : Set G) * V ∧
    (↑(bodyBottom A₀ C V) : Set G) = (V : Set G) * ↑(A₀ ⊓ C : Subgroup G) := by
  have normV := hv.trans (normalizesOverlapDirect A₀ C h)
  exact ⟨joinAsNormalizedProduct V (A₀ ⊓ C) normV,
    (joinAsNormalizedProduct V (A₀ ⊓ C) normV).trans (normalizedProductCommutes V _ normV).symm⟩

theorem butterflyBodyNormalByConjugation (A₀ C V : Subgroup G) (h : C ≤ normalizer A₀) (hv : V ≤ C)
    (vNorm : C ≤ normalizer V) : ((bodyBottom A₀ C V).subgroupOf C).Normal := by
  apply (Subgroup.normal_subgroupOf_iff_le_normalizer (sup_le inf_le_right hv)).mpr
  exact normalizerOfProductDirect C (A₀ ⊓ C) V (normalizesOverlapDirect A₀ C h) vNorm
    (butterflyBodyProductTwoOrders A₀ C V h hv).1

theorem butterflyWingNormalByConjugation (A₀ C V : Subgroup G) (h : C ≤ normalizer A₀) (hv : V ≤ C)
    (vNorm : C ≤ normalizer V) : ((wingBottom A₀ V).subgroupOf (wingTop A₀ C)).Normal := by
  have incl : wingBottom A₀ V ≤ wingTop A₀ C := sup_le le_sup_left (hv.trans le_sup_right)
  apply (Subgroup.normal_subgroupOf_iff_le_normalizer incl).mpr
  apply sup_le
  · exact (le_sup_left : A₀ ≤ wingBottom A₀ V).trans (wingBottom A₀ V).le_normalizer
  · exact normalizerOfProductDirect C A₀ V h vNorm (wingTopAndBottomAreProducts A₀ C V h hv).2

theorem bodyAndWingInclusions (A₀ C V : Subgroup G) (hv : V ≤ C) :
    A₀ ≤ wingBottom A₀ V ∧ wingBottom A₀ V ≤ wingTop A₀ C ∧
      bodyBottom A₀ C V ≤ wingBottom A₀ V ∧ C ≤ wingTop A₀ C :=
  ⟨le_sup_left, sup_le le_sup_left (hv.trans le_sup_right),
    sup_le (inf_le_left.trans le_sup_left) le_sup_right,le_sup_right⟩

-- butterfly-body-meets-wings.proof-chase-elements
theorem bodyMeetsWingByChasing (A₀ C V : Subgroup G) (h : C ≤ normalizer A₀) (hv : V ≤ C) :
    C ⊓ wingBottom A₀ V = bodyBottom A₀ C V := by
  apply le_antisymm
  · rintro x ⟨hx,hL⟩
    change x ∈ (↑(wingBottom A₀ V) : Set G) at hL
    rw [(wingTopAndBottomAreProducts A₀ C V h hv).2] at hL
    obtain ⟨a,ha,y,hy,e⟩ := hL
    have same : a = x*y⁻¹ := by rw [← e,mul_inv_cancel_right]
    have aC : a ∈ C := same ▸ C.mul_mem hx (C.inv_mem (hv hy))
    rw [← e]
    exact (bodyBottom A₀ C V).mul_mem (Subgroup.mem_sup_left ⟨ha,aC⟩) (Subgroup.mem_sup_right hy)
  · exact le_inf (sup_le inf_le_right hv) (bodyAndWingInclusions A₀ C V hv).2.2.1

theorem wingProductByMoving (A₀ C V : Subgroup G) (h : C ≤ normalizer A₀) (hv : V ≤ C) :
    (↑(wingTop A₀ C) : Set G) = (C : Set G) * ↑(wingBottom A₀ V) := by
  have lc := (bodyAndWingInclusions A₀ C V hv).2.2.2
  have ll := (bodyAndWingInclusions A₀ C V hv).2.1
  apply Set.Subset.antisymm
  · rw [(wingTopAndBottomAreProducts A₀ C V h hv).1]
    rintro _ ⟨a,ha,x,hx,rfl⟩
    have na := (Subgroup.mem_set_normalizer_iff.mp (h (C.inv_mem hx)) a).mp ha
    refine ⟨x,hx,x⁻¹*a*x,Subgroup.mem_sup_left ?_,?_⟩
    · change x⁻¹*a*x ∈ (A₀ : Set G)
      simpa only [inv_inv] using na
    · change x*(x⁻¹*a*x) = a*x
      group
  · rintro _ ⟨x,hx,y,hy,rfl⟩
    exact (wingTop A₀ C).mul_mem (lc hx) (ll hy)

-- butterfly-body-meets-wings.proof-dedekind
theorem bodyMeetsWingByDedekind (A₀ C V : Subgroup G) (h : C ≤ normalizer A₀) (hv : V ≤ C) :
    C ⊓ wingBottom A₀ V = bodyBottom A₀ C V := by
  have perm : (V : Set G) * A₀ = (A₀ : Set G) * V := normalizedProductCommutes V A₀ (hv.trans h)
  have e := (Arche.Lessons.Cosets.DedekindLaw.dedekindModularByProducts V A₀ C hv perm).2
  simpa only [bodyBottom,wingBottom,sup_comm (V : Subgroup G),inf_comm C] using e.symm

theorem wingProductByAbsorbingBottom (A₀ C V : Subgroup G) (h : C ≤ normalizer A₀) (hv : V ≤ C) :
    (↑(wingTop A₀ C) : Set G) = (↑(wingBottom A₀ V) : Set G) * C := by
  have vc : (V : Set G) * (C : Set G) = C := by
    ext x
    constructor
    · rintro ⟨y,hy,z,hz,rfl⟩
      exact C.mul_mem (hv hy) hz
    · intro hx
      exact ⟨1,V.one_mem,x,hx,one_mul _⟩
  rw [(wingTopAndBottomAreProducts A₀ C V h hv).1,(wingTopAndBottomAreProducts A₀ C V h hv).2,
    mul_assoc,vc]

end Normality

section

section WingMaps

open Arche.Lessons.Homomorphisms.KernelsAndProjections
open Arche.Lessons.Homomorphisms.FirstIsomorphism

variable {G : Type*} [Group G]

private abbrev WingQuotient (L D : Subgroup G) := L ⧸ D.subgroupOf L

private def inclusionThenWingProjection (C L D : Subgroup G) (inc : C ≤ L)
    [(D.subgroupOf L).Normal] : C →* WingQuotient L D :=
  (canonicalProjection (D.subgroupOf L)).comp (Subgroup.inclusion inc)

private theorem wingProjectionSurjective (C L D : Subgroup G) (inc : C ≤ L)
    [(D.subgroupOf L).Normal] (prod : (L : Set G) = (C : Set G) * D) :
    Function.Surjective (inclusionThenWingProjection C L D inc) := by
  intro q
  obtain ⟨x,rfl⟩ := canonicalProjection_surjective (D.subgroupOf L) q
  have hx := x.property
  change (x : G) ∈ (L : Set G) at hx
  rw [prod] at hx
  obtain ⟨a,ha,d,hd,e⟩ := hx
  refine ⟨⟨a,ha⟩,?_⟩
  apply QuotientGroup.eq.mpr
  change a⁻¹*(x : G) ∈ D
  rw [← e,inv_mul_cancel_left]
  exact hd

private theorem wingProjectionKernel (C L D K : Subgroup G) (inc : C ≤ L)
    [(D.subgroupOf L).Normal] (inter : C ⊓ D = K) :
    (inclusionThenWingProjection C L D inc).ker = K.subgroupOf C := by
  ext x
  change (⟨(x : G),inc x.property⟩ : L) ∈ (canonicalProjection (D.subgroupOf L)).ker ↔ (x : G) ∈ K
  rw [canonicalProjection_kernel,← inter]
  exact ⟨fun h => ⟨x.property,h⟩,And.right⟩

private theorem wingRepresentativesEqualIff (C L D K : Subgroup G) (inc : C ≤ L)
    [(D.subgroupOf L).Normal] (inter : C ⊓ D = K) (x y : C) :
    inclusionThenWingProjection C L D inc x = inclusionThenWingProjection C L D inc y ↔
      (x : C ⧸ K.subgroupOf C) = y := by
  rw [QuotientGroup.eq,← inter]
  change ((⟨(x : G),inc x.property⟩ : L) : WingQuotient L D) =
      (⟨(y : G),inc y.property⟩ : L) ↔ (x : G)⁻¹*(y : G) ∈ C ⊓ D
  rw [QuotientGroup.eq]
  exact ⟨fun h => ⟨C.mul_mem (C.inv_mem x.property) y.property,h⟩,And.right⟩

-- butterfly.proof-wing-to-wing
noncomputable def butterflyWingToWingByRepresentatives (C L D R E K : Subgroup G)
    (incL : C ≤ L) (incR : C ≤ R) [(D.subgroupOf L).Normal] [(E.subgroupOf R).Normal]
    (prodL : (L : Set G) = (C : Set G) * D) (prodR : (R : Set G) = (C : Set G) * E)
    (interL : C ⊓ D = K) (interR : C ⊓ E = K) : WingQuotient L D ≃* WingQuotient R E := by
  let l := inclusionThenWingProjection C L D incL
  let r := inclusionThenWingProjection C R E incR
  have equivalence (x y : C) : l x = l y ↔ r x = r y :=
    (wingRepresentativesEqualIff C L D K incL interL x y).trans
      (wingRepresentativesEqualIff C R E K incR interR x y).symm
  have covers (q : WingQuotient L D) : ∃ c : C, l c = q :=
    wingProjectionSurjective C L D incL prodL q
  let F : WingQuotient L D → WingQuotient R E := fun q => r (covers q).choose
  have onRep (x : C) : F (l x) = r x := (equivalence _ _).mp (covers (l x)).choose_spec
  let hom : WingQuotient L D →* WingQuotient R E :=
    { toFun := F
      map_one' := by simpa only [map_one] using onRep 1
      map_mul' := fun a b => by
        obtain ⟨x,rfl⟩ := covers a
        obtain ⟨y,rfl⟩ := covers b
        rw [← map_mul,onRep,onRep,onRep,map_mul] }
  refine MulEquiv.ofBijective hom ⟨?_,?_⟩
  · intro a b equal
    obtain ⟨x,rfl⟩ := covers a
    obtain ⟨y,rfl⟩ := covers b
    change F (l x) = F (l y) at equal
    rw [onRep,onRep] at equal
    exact (equivalence x y).mpr equal
  · intro y
    obtain ⟨x,rfl⟩ := wingProjectionSurjective C R E incR prodR y
    exact ⟨l x,onRep x⟩

noncomputable def butterflyBodyToWingByRepresentatives (C L D K : Subgroup G) (inc : C ≤ L)
    [(D.subgroupOf L).Normal] [(K.subgroupOf C).Normal]
    (prod : (L : Set G) = (C : Set G) * D) (inter : C ⊓ D = K) :
    C ⧸ K.subgroupOf C ≃* WingQuotient L D := by
  let r := inclusionThenWingProjection C L D inc
  have fibres {x y : C} : (x : C ⧸ K.subgroupOf C) = y ↔ r x = r y :=
    (wingRepresentativesEqualIff C L D K inc inter x y).symm
  let F : C ⧸ K.subgroupOf C → WingQuotient L D :=
    Quotient.lift r (fun _ _ h => fibres.mp (Quotient.sound h))
  let hom : C ⧸ K.subgroupOf C →* WingQuotient L D :=
    { toFun := F
      map_one' := map_one r
      map_mul' := fun a b => Quotient.inductionOn₂ a b (fun x y => map_mul r x y) }
  exact MulEquiv.ofBijective hom ⟨fun a b => Quotient.inductionOn₂ a b (fun _ _ h => fibres.mpr h),
    fun y => by obtain ⟨c,e⟩ := wingProjectionSurjective C L D inc prod y; exact ⟨c,e⟩⟩

end WingMaps

end

section

section WingDiamond

variable {G : Type*} [Group G]

private theorem leftAndRightLiftJoinTop (C L D : Subgroup G) (inc : C ≤ L) (incD : D ≤ L)
    (prod : (L : Set G) = (C : Set G) * D) :
    C.subgroupOf L ⊔ D.subgroupOf L = ⊤ := by
  apply top_unique
  intro x _
  have hx : (x : G) ∈ (L : Set G) := x.property
  rw [prod] at hx
  obtain ⟨a,ha,d,hd,eq⟩ := hx
  have same : x = (⟨a,inc ha⟩ : L) * (⟨d,incD hd⟩ : L) := Subtype.ext eq.symm
  rw [same]
  exact (C.subgroupOf L ⊔ D.subgroupOf L).mul_mem (Subgroup.mem_sup_left ha) (Subgroup.mem_sup_right hd)

private theorem liftedWingOverlapMap (C L D K : Subgroup G) (inc : C ≤ L)
    (meet : C ⊓ D = K) :
    ((D.subgroupOf L).subgroupOf (C.subgroupOf L)).map (subgroupOfEquivOfLe inc).toMonoidHom =
      K.subgroupOf C := by
  ext x
  constructor
  · rintro ⟨a,ha,rfl⟩
    change a.val.val ∈ K
    rw [← meet]
    exact ⟨a.property,ha⟩
  · intro hx
    refine ⟨(subgroupOfEquivOfLe inc).symm x,?_,(subgroupOfEquivOfLe inc).apply_symm_apply x⟩
    change (x : G) ∈ K at hx
    rw [← meet] at hx
    exact hx.2

private def wholeWingUnderlyingEquiv (C L D : Subgroup G) (inc : C ≤ L) (incD : D ≤ L)
    (prod : (L : Set G) = (C : Set G) * D) : (C.subgroupOf L ⊔ D.subgroupOf L : Subgroup L) ≃* L :=
  (MulEquiv.subgroupCongr (leftAndRightLiftJoinTop C L D inc incD prod)).trans Subgroup.topEquiv

private theorem liftedWingDenominatorMap (C L D : Subgroup G) (inc : C ≤ L) (incD : D ≤ L)
    (prod : (L : Set G) = (C : Set G) * D) :
    ((D.subgroupOf L).subgroupOf (C.subgroupOf L ⊔ D.subgroupOf L)).map
      (wholeWingUnderlyingEquiv C L D inc incD prod).toMonoidHom = D.subgroupOf L := by
  let e := wholeWingUnderlyingEquiv C L D inc incD prod
  have preserve (x : ↥(C.subgroupOf L ⊔ D.subgroupOf L : Subgroup L)) : e x = x.val := rfl
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    change e y ∈ D.subgroupOf L
    rw [preserve]
    exact hy
  · intro hx
    refine ⟨e.symm x,?_ ,e.apply_symm_apply x⟩
    change (e.symm x).val ∈ D.subgroupOf L
    rw [← preserve,e.apply_symm_apply]
    exact hx

-- butterfly.proof-diamond
noncomputable def butterflyBodyToWingByDiamond (C L D K : Subgroup G)
    (inc : C ≤ L) (incD : D ≤ L) [(D.subgroupOf L).Normal] [(K.subgroupOf C).Normal]
    (prod : (L : Set G) = (C : Set G) * D) (meet : C ⊓ D = K) :
    C ⧸ K.subgroupOf C ≃* WingQuotient L D := by
  let C' := C.subgroupOf L
  let D' := D.subgroupOf L
  let domain := QuotientGroup.congr (D'.subgroupOf C') (K.subgroupOf C)
    (subgroupOfEquivOfLe inc) (liftedWingOverlapMap C L D K inc meet)
  let codomain := QuotientGroup.congr (D'.subgroupOf (C' ⊔ D')) (D.subgroupOf L)
    (wholeWingUnderlyingEquiv C L D inc incD prod) (liftedWingDenominatorMap C L D inc incD prod)
  exact domain.symm.trans ((secondIsoByRestriction C' D').trans codomain)

theorem butterflyBodyToWingByDiamond_apply (C L D K : Subgroup G)
    (inc : C ≤ L) (incD : D ≤ L) [(D.subgroupOf L).Normal] [(K.subgroupOf C).Normal]
    (prod : (L : Set G) = (C : Set G) * D) (meet : C ⊓ D = K) (x : C) :
    butterflyBodyToWingByDiamond C L D K inc incD prod meet (x : C ⧸ K.subgroupOf C) =
      inclusionThenWingProjection C L D inc x := by
  simp only [butterflyBodyToWingByDiamond,MulEquiv.trans_apply]
  have pre :
      (QuotientGroup.congr ((D.subgroupOf L).subgroupOf (C.subgroupOf L)) (K.subgroupOf C)
        (subgroupOfEquivOfLe inc) (liftedWingOverlapMap C L D K inc meet)).symm (x : C ⧸ K.subgroupOf C) =
          ((subgroupOfEquivOfLe inc).symm x : C.subgroupOf L) := by
    apply (QuotientGroup.congr _ _ (subgroupOfEquivOfLe inc) (liftedWingOverlapMap C L D K inc meet)).injective
    rw [MulEquiv.apply_symm_apply]
    change (x : C ⧸ K.subgroupOf C) =
      ((subgroupOfEquivOfLe inc) ((subgroupOfEquivOfLe inc).symm x) : C ⧸ K.subgroupOf C)
    rw [MulEquiv.apply_symm_apply]
  rw [pre,secondIsoByRestriction_apply]
  rfl

end WingDiamond

end

section

section WingProjection

variable {G Q : Type*} [Group G] [Group Q]

open Arche.Lessons.Homomorphisms.KernelsAndProjections
open Arche.Lessons.Homomorphisms.Correspondence

private theorem restrictedProjectionKernel (f : G →* Q) (C : Subgroup G) :
    (f.subgroupMap C).ker = f.ker.subgroupOf C := by
  ext x
  change f.subgroupMap C x = 1 ↔ f x = 1
  exact ⟨congrArg Subtype.val, fun h => Subtype.ext h⟩

private abbrev projectedWing (f : G →* Q) (C : Subgroup G) := (C.map f).comap f

private abbrev projectedBottom (f : G →* Q) (C V : Subgroup G) := (V.map f).subgroupOf (C.map f)

private def projectedWingMap (f : G →* Q) (C : Subgroup G) :
    projectedWing f C →* C.map f :=
  (f.comp (projectedWing f C).subtype).codRestrict (C.map f) fun v => v.property

private theorem projectedWingMap_surjective (f : G →* Q) (C : Subgroup G) :
    Function.Surjective (projectedWingMap f C) := by
  rintro ⟨q,x,hx,rfl⟩
  exact ⟨⟨x, ⟨x,hx,rfl⟩⟩, rfl⟩

private theorem projectedBottom_image (f : G →* Q) (C V : Subgroup G) (inc : V ≤ C) :
    projectedBottom f C V = (V.subgroupOf C).map (f.subgroupMap C) := by
  ext q
  constructor
  · rintro ⟨x,hx,eq⟩
    exact ⟨⟨x,inc hx⟩,hx,Subtype.ext eq⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨x,hx,rfl⟩

private theorem projectedBottom_normal (f : G →* Q) (C V : Subgroup G) (inc : V ≤ C)
    (norm : (V.subgroupOf C).Normal) : (projectedBottom f C V).Normal := by
  rw [projectedBottom_image f C V inc]
  exact normalImageUnderSurjection (f.subgroupMap C) _ norm (f.subgroupMap_surjective C)

-- butterfly-normality.proof-kernels-and-preimages, part 1
theorem overlapNormalByProjectionKernel (N C : Subgroup G) [N.Normal] :
    ((N ⊓ C).subgroupOf C).Normal := by
  have eq : ((N ⊓ C).subgroupOf C) = ((canonicalProjection N).subgroupMap C).ker := by
    rw [restrictedProjectionKernel,canonicalProjection_kernel]
    exact Subgroup.ext fun x => ⟨fun h => h.1, fun h => ⟨h,x.property⟩⟩
  rw [eq]
  infer_instance

-- butterfly-normality.proof-kernels-and-preimages, parts 2 and 3
theorem wingAndBodyPreimages (f : G →* Q) (C V : Subgroup G) (inc : V ≤ C) :
    let p₀ := projectedBottom f C V
    let l := projectedWing f C
    ((l : Set G) = (f.ker : Set G) * C) ∧
    ((((V.map f).comap f : Subgroup G) : Set G) = (f.ker : Set G) * V) ∧
    p₀.comap (projectedWingMap f C) = ((V.map f).comap f).subgroupOf l ∧
    ((p₀.comap (f.subgroupMap C) : Subgroup C) : Set C) =
      ((V.subgroupOf C : Subgroup C) : Set C) * ((f.ker.subgroupOf C : Subgroup C) : Set C) ∧
    ((p₀.comap (f.subgroupMap C) : Subgroup C) : Set C) =
      ((f.ker.subgroupOf C : Subgroup C) : Set C) * ((V.subgroupOf C : Subgroup C) : Set C) := by
  dsimp only
  refine ⟨preimageImageLeftKernel f C, preimageImageLeftKernel f V, rfl, ?_, ?_⟩
  · rw [projectedBottom_image f C V inc, ← restrictedProjectionKernel]
    exact preimageImageRightKernel _ _
  · rw [projectedBottom_image f C V inc, ← restrictedProjectionKernel]
    exact preimageImageLeftKernel _ _

theorem wingAndBodyNormalByPreimages (f : G →* Q) (C V : Subgroup G) (inc : V ≤ C)
    (norm : (V.subgroupOf C).Normal) :
    let p₀ := projectedBottom f C V
    let l := projectedWing f C
    (((V.map f).comap f).subgroupOf l).Normal ∧ (p₀.comap (f.subgroupMap C)).Normal := by
  intro p₀ l
  let imageNormal : p₀.Normal := projectedBottom_normal f C V inc norm
  constructor
  · exact preimageNormalByConjugation (projectedWingMap f C) p₀ imageNormal
  · exact preimageNormalByConjugation (f.subgroupMap C) p₀ imageNormal

private theorem mapComapAlongSurjection (f : G →* Q) (onto : Function.Surjective f)
    (M : Subgroup Q) : (M.comap f).map f = M := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact hx
  · intro hy
    obtain ⟨x,rfl⟩ := onto y
    exact ⟨x,hy,rfl⟩

private noncomputable def quotientPreimageByCorrespondence
    (f : G →* Q) (onto : Function.Surjective f) (M : Subgroup Q) [norm : M.Normal] :
    let _ := preimageNormalByConjugation f M norm
    G ⧸ M.comap f ≃* Q ⧸ M := by
  intro preimageNormal
  have contains : f.ker ≤ M.comap f := fun x hx => by
    change f x ∈ M
    rw [MonoidHom.mem_ker.mp hx]
    exact M.one_mem
  letI : ((M.comap f).map f).Normal :=
    normalImageUnderSurjection f (M.comap f) preimageNormal onto
  exact (quotientByImageOfNormal f onto (M.comap f) contains).trans
    (QuotientGroup.quotientMulEquivOfEq (mapComapAlongSurjection f onto M))

private theorem quotientPreimageByCorrespondence_apply
    (f : G →* Q) (onto : Function.Surjective f) (M : Subgroup Q) [M.Normal] (x : G) :
    quotientPreimageByCorrespondence f onto M (x : G ⧸ M.comap f) = (f x : Q ⧸ M) := rfl

-- butterfly.proof-kill-a0-first, with f specialized to the projection by A₀.
noncomputable def butterflyBodyToWingByProjection (f : G →* Q) (C V : Subgroup G)
    (inc : V ≤ C) (norm : (V.subgroupOf C).Normal) :
    let p₀ := projectedBottom f C V
    let l := projectedWing f C
    let _ := (wingAndBodyNormalByPreimages f C V inc norm).1
    let _ := (wingAndBodyNormalByPreimages f C V inc norm).2
    C ⧸ p₀.comap (f.subgroupMap C) ≃* l ⧸ ((V.map f).comap f).subgroupOf l := by
  intro p₀ l _ _
  let _ : p₀.Normal := projectedBottom_normal f C V inc norm
  exact (quotientPreimageByCorrespondence (f.subgroupMap C) (f.subgroupMap_surjective C) p₀).trans
    (quotientPreimageByCorrespondence (projectedWingMap f C) (projectedWingMap_surjective f C) p₀).symm

theorem butterflyBodyToWingByProjection_apply
    (f : G →* Q) (C V : Subgroup G) (inc : V ≤ C) (norm : (V.subgroupOf C).Normal) (x : C) :
    let p₀ := projectedBottom f C V
    let l := projectedWing f C
    let _ := (wingAndBodyNormalByPreimages f C V inc norm).1
    butterflyBodyToWingByProjection f C V inc norm (x : C ⧸ p₀.comap (f.subgroupMap C)) =
      (⟨x,⟨x,x.property,rfl⟩⟩ : l) := by
  intro p₀ l _
  let _ : p₀.Normal := projectedBottom_normal f C V inc norm
  let wingEquiv := quotientPreimageByCorrespondence
    (projectedWingMap f C) (projectedWingMap_surjective f C) p₀
  apply wingEquiv.injective
  change wingEquiv (wingEquiv.symm
    (quotientPreimageByCorrespondence (f.subgroupMap C) (f.subgroupMap_surjective C) p₀
      (x : C ⧸ p₀.comap (f.subgroupMap C)))) = wingEquiv ((⟨x,⟨x,x.property,rfl⟩⟩ : l) :
        l ⧸ ((V.map f).comap f).subgroupOf l)
  rw [MulEquiv.apply_symm_apply]
  let y : projectedWing f C := ⟨x, ⟨x,x.property,rfl⟩⟩
  exact (quotientPreimageByCorrespondence_apply _ _ p₀ x).trans
    (quotientPreimageByCorrespondence_apply (projectedWingMap f C) _ p₀ y).symm

end WingProjection

end

section

section WingSymmetry

variable {G : Type*} [Group G]

private theorem leftOverlapEquality (A A₀ B : Subgroup G) (inc : A₀ ≤ A) :
    A₀ ⊓ (A ⊓ B) = A₀ ⊓ B := by
  ext x
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,inc h.1,h.2⟩⟩

private theorem rightOverlapEquality (A B B₀ : Subgroup G) (inc : B₀ ≤ B) :
    B₀ ⊓ (A ⊓ B) = A ⊓ B₀ := by
  ext x
  exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,inc h.2⟩⟩

private theorem leftOverlapContained (A A₀ B : Subgroup G) (inc : A₀ ≤ A) :
    A₀ ⊓ B ≤ A ⊓ B := fun _ h => ⟨inc h.1,h.2⟩

private theorem rightOverlapContained (A B B₀ : Subgroup G) (inc : B₀ ≤ B) :
    A ⊓ B₀ ≤ A ⊓ B := fun _ h => ⟨h.1,inc h.2⟩

theorem butterflyOverlapNormalizers (A A₀ B B₀ : Subgroup G) (hA : A₀ ≤ A) (hB : B₀ ≤ B)
    (nA : (A₀.subgroupOf A).Normal) (nB : (B₀.subgroupOf B).Normal) :
    A ⊓ B ≤ normalizer A₀ ∧ A ⊓ B ≤ normalizer B₀ := by
  exact ⟨inf_le_left.trans ((normal_subgroupOf_iff_le_normalizer hA).mp nA),
    inf_le_right.trans ((normal_subgroupOf_iff_le_normalizer hB).mp nB)⟩

theorem butterflyNormalityForTwoWings (A A₀ B B₀ : Subgroup G) (hA : A₀ ≤ A) (hB : B₀ ≤ B)
    (nA : A ⊓ B ≤ normalizer A₀) (nB : A ⊓ B ≤ normalizer B₀) :
    let C := A ⊓ B
    let U := A₀ ⊓ B
    let V := A ⊓ B₀
    (U.subgroupOf C).Normal ∧ (V.subgroupOf C).Normal ∧ ((U ⊔ V).subgroupOf C).Normal ∧
    ((wingBottom A₀ V).subgroupOf (wingTop A₀ C)).Normal ∧
    ((wingBottom B₀ U).subgroupOf (wingTop B₀ C)).Normal := by
  dsimp only
  have lu := leftOverlapContained A A₀ B hA
  have rv := rightOverlapContained A B B₀ hB
  have uNorm := overlapNormalByConjugation A₀ (A ⊓ B) nA
  have vNorm := overlapNormalByConjugation B₀ (A ⊓ B) nB
  rw [leftOverlapEquality A A₀ B hA] at uNorm
  rw [rightOverlapEquality A B B₀ hB] at vNorm
  have cv := (normal_subgroupOf_iff_le_normalizer rv).mp vNorm
  have cu := (normal_subgroupOf_iff_le_normalizer lu).mp uNorm
  have kn := butterflyBodyNormalByConjugation A₀ (A ⊓ B) (A ⊓ B₀) nA rv cv
  unfold bodyBottom at kn
  rw [leftOverlapEquality A A₀ B hA] at kn
  exact ⟨uNorm,vNorm,kn,butterflyWingNormalByConjugation _ _ _ nA rv cv,
    butterflyWingNormalByConjugation _ _ _ nB lu cu⟩

private theorem twoBodyBottomsAgree (A A₀ B B₀ : Subgroup G) (hA : A₀ ≤ A) (hB : B₀ ≤ B) :
    bodyBottom A₀ (A ⊓ B) (A ⊓ B₀) = bodyBottom B₀ (A ⊓ B) (A₀ ⊓ B) := by
  unfold bodyBottom
  rw [leftOverlapEquality A A₀ B hA,rightOverlapEquality A B B₀ hB,sup_comm]

theorem butterflyBodyMeetsBothWings (A A₀ B B₀ : Subgroup G) (hA : A₀ ≤ A) (hB : B₀ ≤ B)
    (nA : A ⊓ B ≤ normalizer A₀) (nB : A ⊓ B ≤ normalizer B₀) :
    let C := A ⊓ B
    let U := A₀ ⊓ B
    let V := A ⊓ B₀
    C ⊓ wingBottom A₀ V = U ⊔ V ∧ C ⊓ wingBottom B₀ U = U ⊔ V := by
  dsimp only
  have hl := bodyMeetsWingByChasing A₀ (A ⊓ B) (A ⊓ B₀) nA (rightOverlapContained A B B₀ hB)
  have hr := bodyMeetsWingByChasing B₀ (A ⊓ B) (A₀ ⊓ B) nB (leftOverlapContained A A₀ B hA)
  rw [← twoBodyBottomsAgree A A₀ B B₀ hA hB] at hr
  unfold bodyBottom at hl hr
  rw [leftOverlapEquality A A₀ B hA] at hl hr
  exact ⟨hl,hr⟩

-- The two diamond maps use the same body, so their composite identifies the two wings.
noncomputable def butterflyTwoWingsByDiamond (A A₀ B B₀ : Subgroup G)
    (hA : A₀ ≤ A) (hB : B₀ ≤ B)
    (nA : A ⊓ B ≤ normalizer A₀) (nB : A ⊓ B ≤ normalizer B₀) :
    let C := A ⊓ B
    let U := A₀ ⊓ B
    let V := A ⊓ B₀
    let normal := butterflyNormalityForTwoWings A A₀ B B₀ hA hB nA nB
    let _ := normal.2.2.2.1
    let _ := normal.2.2.2.2
    WingQuotient (wingTop A₀ C) (wingBottom A₀ V) ≃*
      WingQuotient (wingTop B₀ C) (wingBottom B₀ U) := by
  intro C U V normal _ _
  letI : ((U ⊔ V).subgroupOf C).Normal := normal.2.2.1
  have incV := rightOverlapContained A B B₀ hB
  have incU := leftOverlapContained A A₀ B hA
  have meet := butterflyBodyMeetsBothWings A A₀ B B₀ hA hB nA nB
  let L := butterflyBodyToWingByDiamond C (wingTop A₀ C) (wingBottom A₀ V) (U ⊔ V)
    le_sup_right (bodyAndWingInclusions A₀ C V incV).2.1
    (wingProductByMoving A₀ C V nA incV) meet.1
  let R := butterflyBodyToWingByDiamond C (wingTop B₀ C) (wingBottom B₀ U) (U ⊔ V)
    le_sup_right (bodyAndWingInclusions B₀ C U incU).2.1
    (wingProductByMoving B₀ C U nB incU) meet.2
  exact L.symm.trans R

end WingSymmetry

end

section

section WingProjectionSpecialization

open Arche.Lessons.Homomorphisms.KernelsAndProjections

variable {G : Type*} [Group G]

-- With A as ambient group, C is A ∩ B, V is A ∩ B₀ and N is A₀.
theorem wingAndBodyProductsAfterDividing (N C V : Subgroup G) [N.Normal] (inc : V ≤ C) :
    let π := canonicalProjection N
    let P₀ := projectedBottom π C V
    let L := projectedWing π C
    let L₀ := (V.map π).comap π
    (↑L : Set G) = (N : Set G) * C ∧ (↑L₀ : Set G) = (N : Set G) * V ∧
    (P₀.comap (projectedWingMap π C) = L₀.subgroupOf L) ∧
    (↑(P₀.comap (π.subgroupMap C)) : Set C) =
      (↑((N ⊓ C).subgroupOf C) : Set C) * ↑(V.subgroupOf C) ∧
    (↑(P₀.comap (π.subgroupMap C)) : Set C) =
      (↑(V.subgroupOf C) : Set C) * ↑((N ⊓ C).subgroupOf C) := by
  intro π P₀ L L₀
  have product := wingAndBodyPreimages π C V inc
  dsimp only at product
  have ker : π.ker = N := canonicalProjection_kernel N
  rw [ker] at product
  have same : N.subgroupOf C = (N ⊓ C).subgroupOf C :=
    Subgroup.ext fun x => ⟨fun h => ⟨h,x.property⟩,And.left⟩
  rw [same] at product
  exact ⟨product.1,product.2.1,product.2.2.1,product.2.2.2.2,product.2.2.2.1⟩

theorem butterflyLeftWingDropsNormalFactor (N C V : Subgroup G) (h : C ≤ normalizer N)
    [(wingBottom N V |>.subgroupOf (wingTop N C)).Normal] (a : N) (x : C) :
    let L := wingTop N C
    let L₀ := wingBottom N V
    let l : L := ⟨(a : G)*(x : G), L.mul_mem (Subgroup.mem_sup_left a.property) (Subgroup.mem_sup_right x.property)⟩
    (l : WingQuotient L L₀) = inclusionThenWingProjection C L L₀ le_sup_right x := by
  intro L L₀ l
  let y : L := ⟨x,Subgroup.mem_sup_right x.property⟩
  change (l : L ⧸ L₀.subgroupOf L) = (y : L ⧸ L₀.subgroupOf L)
  symm
  apply QuotientGroup.eq.mpr
  change (x : G)⁻¹*((a : G)*(x : G)) ∈ wingBottom N V
  apply Subgroup.mem_sup_left
  change (x : G)⁻¹*((a : G)*(x : G)) ∈ (N : Set G)
  have conjugated := (Subgroup.mem_set_normalizer_iff.mp (h (C.inv_mem x.property)) a).mp a.property
  simpa only [inv_inv,mul_assoc] using conjugated

end WingProjectionSpecialization

end

section

section NamedIntegerExamples

open Subgroup
open scoped Pointwise

private abbrev BFZ := Multiplicative ℤ
private abbrev BFResidue (n : ℕ) := Multiplicative (ZMod n)
private def bfZ (m : ℕ) : Subgroup BFZ := (AddSubgroup.zmultiples (m : ℤ)).toSubgroup

private theorem bfMemZ (m : ℕ) (x : BFZ) : x ∈ bfZ m ↔ (m : ℤ) ∣ x.toAdd :=
  Int.mem_zmultiples_iff

private theorem bfZSum (a b : ℕ) : bfZ a ⊔ bfZ b = bfZ (Nat.gcd a b) := by
  change (AddSubgroup.zmultiples (a : ℤ)).toSubgroup ⊔ (AddSubgroup.zmultiples (b : ℤ)).toSubgroup =
    (AddSubgroup.zmultiples (↑(a.gcd b) : ℤ)).toSubgroup
  rw [← AddSubgroup.toSubgroup.map_sup, Int.zmultiples_sup]
  rfl

private theorem bfZMeet (a b : ℕ) : bfZ a ⊓ bfZ b = bfZ (Nat.lcm a b) := by
  change (AddSubgroup.zmultiples (a : ℤ)).toSubgroup ⊓ (AddSubgroup.zmultiples (b : ℤ)).toSubgroup =
    (AddSubgroup.zmultiples (↑(a.lcm b) : ℤ)).toSubgroup
  rw [← AddSubgroup.toSubgroup.map_inf, Int.zmultiples_inf]
  rfl

private theorem bfZProduct (a b : ℕ) :
    (bfZ a : Set BFZ) * (bfZ b : Set BFZ) = bfZ (Nat.gcd a b) := by
  rw [← Arche.Lessons.Homomorphisms.SecondIsomorphism.normalProductByProjectionIsJoin, bfZSum]

private noncomputable def bfZUnscale (a : ℕ) (ha : a ≠ 0) : bfZ a ≃* BFZ :=
  (AddSubgroup.zmultiplesEquivInt (by exact_mod_cast ha : (a : ℤ) ≠ 0)).toMultiplicative

private theorem bfZUnscaleCoordinate (a : ℕ) (ha : a ≠ 0) (x : bfZ a) :
    x.val.toAdd = (a : ℤ) * (bfZUnscale a ha x).toAdd := by
  have eq := AddSubgroup.coe_zmultiplesEquivInt_symm_apply (a := (a : ℤ))
    (by exact_mod_cast ha) (bfZUnscale a ha x).toAdd
  have he : ((AddSubgroup.zmultiplesEquivInt (a := (a : ℤ)) (by exact_mod_cast ha)).symm
      (bfZUnscale a ha x).toAdd : ℤ) = x.val.toAdd := by
    exact congrArg (fun y : bfZ a => y.val.toAdd) ((bfZUnscale a ha).symm_apply_apply x)
  rw [he, zsmul_eq_mul, mul_comm] at eq
  exact eq

private noncomputable def bfZReduced (a b : ℕ) (ha : a ≠ 0) : bfZ a →* BFResidue (b/a) :=
  ((Int.castAddHom (ZMod (b/a))).toMultiplicative).comp (bfZUnscale a ha).toMonoidHom

private theorem bfZReducedKernel (a b : ℕ) (ha : a ≠ 0) (d : a ∣ b) :
    (bfZReduced a b ha).ker = (bfZ b).subgroupOf (bfZ a) := by
  ext x
  change (((bfZUnscale a ha x).toAdd : ℤ) : ZMod (b/a)) = 0 ↔ (x.val : BFZ) ∈ bfZ b
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, bfMemZ, bfZUnscaleCoordinate a ha x]
  have e : (b : ℤ) = (a : ℤ) * (↑(b/a) : ℤ) := by exact_mod_cast (Nat.mul_div_cancel' d).symm
  rw [e, mul_dvd_mul_iff_left (by exact_mod_cast ha : (a : ℤ) ≠ 0)]

private theorem bfZReducedOnto (a b : ℕ) (ha : a ≠ 0) :
    Function.Surjective (bfZReduced a b ha) := by
  intro t
  obtain ⟨x, e⟩ := ZMod.intCast_surjective t.toAdd
  refine ⟨(bfZUnscale a ha).symm (Multiplicative.ofAdd x), ?_⟩
  change Multiplicative.ofAdd (↑((bfZUnscale a ha)
    ((bfZUnscale a ha).symm (Multiplicative.ofAdd x))).toAdd : ZMod (b/a)) = t
  rw [MulEquiv.apply_symm_apply]
  exact congrArg Multiplicative.ofAdd e

private noncomputable def bfZQuotientModel (a b : ℕ) (ha : a ≠ 0) (d : a ∣ b) :
    bfZ a ⧸ (bfZ b).subgroupOf (bfZ a) ≃* BFResidue (b/a) :=
  (QuotientGroup.quotientMulEquivOfEq (bfZReducedKernel a b ha d).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (bfZReduced a b ha) (bfZReducedOnto a b ha))

private theorem bfZQuotientSize (a b : ℕ) (ha : a ≠ 0) (d : a ∣ b) :
    Nat.card (bfZ a ⧸ (bfZ b).subgroupOf (bfZ a)) = b/a :=
  (Nat.card_congr (bfZQuotientModel a b ha d).toEquiv).trans (Nat.card_zmod (b/a))

private theorem bfZLe (a b : ℕ) : bfZ a ≤ bfZ b ↔ b ∣ a := by
  change AddSubgroup.zmultiples (a : ℤ) ≤ AddSubgroup.zmultiples (b : ℤ) ↔ _
  rw [Int.zmultiples_le_zmultiples_iff, Int.natCast_dvd_natCast]

private def bfIntegerClassOfSix (a : ℕ) (d : a ∣ 6) : bfZ a :=
  ⟨Multiplicative.ofAdd 6, (bfMemZ _ _).mpr (by change (a : ℤ) ∣ (6 : ℤ); exact_mod_cast d)⟩

private theorem bfSixNonidentityCoset (a b : ℕ) (d : a ∣ 6) (no : ¬ b ∣ 6) :
    (bfIntegerClassOfSix a d : bfZ a ⧸ (bfZ b).subgroupOf (bfZ a)) ≠ 1 := by
  intro eq
  have membership := (QuotientGroup.eq_one_iff _).mp eq
  have divides := (bfMemZ b (Multiplicative.ofAdd 6)).mp membership
  change (b : ℤ) ∣ (6 : ℤ) at divides
  exact no (by exact_mod_cast divides)

theorem butterflyIntegerOpeningComputations :
    bfZ 8 ≤ bfZ 2 ∧ bfZ 12 ≤ bfZ 3 ∧
    bfZ 2 ⊓ bfZ 3 = bfZ 6 ∧ bfZ 8 ⊓ bfZ 3 = bfZ 24 ∧ bfZ 2 ⊓ bfZ 12 = bfZ 12 ∧
    (bfZ 8 : Set BFZ) * (bfZ 6 : Set BFZ) = bfZ 2 ∧
    (bfZ 8 : Set BFZ) * (bfZ 12 : Set BFZ) = bfZ 4 ∧
    (bfZ 12 : Set BFZ) * (bfZ 6 : Set BFZ) = bfZ 6 ∧
    (bfZ 12 : Set BFZ) * (bfZ 24 : Set BFZ) = bfZ 12 ∧
    (bfZ 24 : Set BFZ) * (bfZ 12 : Set BFZ) = bfZ 12 ∧
    Nat.card (bfZ 2 ⧸ (bfZ 4).subgroupOf (bfZ 2)) = 2 ∧
    Nat.card (bfZ 6 ⧸ (bfZ 12).subgroupOf (bfZ 6)) = 2 ∧
    Nat.card (bfZ 2 ⧸ (bfZ 8).subgroupOf (bfZ 2)) = 4 ∧
    Nat.card (bfZ 3 ⧸ (bfZ 12).subgroupOf (bfZ 3)) = 4 ∧
    bfZ 6 ⊓ bfZ 4 = bfZ 12 ∧
    (bfIntegerClassOfSix 2 (by decide) : bfZ 2 ⧸ (bfZ 4).subgroupOf (bfZ 2)) ≠ 1 ∧
    (bfIntegerClassOfSix 6 (by decide) : bfZ 6 ⧸ (bfZ 12).subgroupOf (bfZ 6)) ≠ 1 :=
  ⟨(bfZLe _ _).mpr (by decide), (bfZLe _ _).mpr (by decide),
    bfZMeet 2 3, bfZMeet 8 3, bfZMeet 2 12,
    bfZProduct 8 6, bfZProduct 8 12, bfZProduct 12 6, bfZProduct 12 24, bfZProduct 24 12,
    bfZQuotientSize 2 4 (by decide) (by decide),
    bfZQuotientSize 6 12 (by decide) (by decide),
    bfZQuotientSize 2 8 (by decide) (by decide),
    bfZQuotientSize 3 12 (by decide) (by decide),
    bfZMeet 6 4, bfSixNonidentityCoset 2 4 (by decide) (by decide),
    bfSixNonidentityCoset 6 12 (by decide) (by decide)⟩

theorem butterflyIntegerWrongDenominatorHasWrongOrder :
    bfZ 8 ⊓ bfZ 12 = bfZ 24 ∧ bfZ 24 < bfZ 12 ∧
    Nat.card (bfZ 6 ⧸ (bfZ 24).subgroupOf (bfZ 6)) = 4 :=
  ⟨bfZMeet 8 12, lt_of_le_not_ge ((bfZLe _ _).mpr (by decide))
      ((bfZLe _ _).not.mpr (by decide)),
    bfZQuotientSize 6 24 (by decide) (by decide)⟩

private theorem bfWingCardByBody {G : Type*} [CommGroup G]
    (A0 C V : Subgroup G) (hv : V ≤ C) :
    Nat.card ((wingTop A0 C) ⧸ (wingBottom A0 V).subgroupOf (wingTop A0 C)) =
    Nat.card (C ⧸ (bodyBottom A0 C V).subgroupOf C) := by
  have h : C ≤ normalizer A0 := by rw [A0.normalizer_eq_top]; exact le_top
  exact (Nat.card_congr (butterflyBodyToWingByRepresentatives C (wingTop A0 C)
    (wingBottom A0 V) (bodyBottom A0 C V) le_sup_right
    (wingProductByMoving A0 C V h hv) (bodyMeetsWingByChasing A0 C V h hv)).toEquiv).symm

theorem butterflyIntegerGcdLcmIdentity (a a' b b' : ℕ) (apos : 0 < a) (bpos : 0 < b)
    (apos' : 0 < a') (bpos' : 0 < b') (da : a ∣ a') (db : b ∣ b') :
    let c := Nat.lcm a b
    let u := Nat.lcm a' b
    let v := Nat.lcm a b'
    (Nat.gcd a' v)/(Nat.gcd a' c) = (Nat.gcd u v)/c ∧
    (Nat.gcd u v)/c = (Nat.gcd b' u)/(Nat.gcd b' c) := by
  intro c u v
  have cpos : 0 < c := Nat.lcm_pos apos bpos
  have ain : bfZ a' ≤ bfZ a := (bfZLe _ _).mpr da
  have bin : bfZ b' ≤ bfZ b := (bfZLe _ _).mpr db
  have C : bfZ c = bfZ a ⊓ bfZ b := (bfZMeet a b).symm
  have U : bfZ u = bfZ a' ⊓ bfZ b := (bfZMeet a' b).symm
  have V : bfZ v = bfZ a ⊓ bfZ b' := (bfZMeet a b').symm
  have uin : bfZ u ≤ bfZ c := by rw [U,C]; exact inf_le_inf_right _ ain
  have vin : bfZ v ≤ bfZ c := by rw [V,C]; exact inf_le_inf_left _ bin
  have left := bfWingCardByBody (bfZ a') (bfZ c) (bfZ v) vin
  have right := bfWingCardByBody (bfZ b') (bfZ c) (bfZ u) uin
  have meetA : bfZ a' ⊓ bfZ c = bfZ u := by rw [C,U,← inf_assoc, inf_of_le_left ain]
  have meetB : bfZ b' ⊓ bfZ c = bfZ v := by
    rw [C,V, inf_left_comm, inf_of_le_left bin]
  have topA : wingTop (bfZ a') (bfZ c) = bfZ (a'.gcd c) := bfZSum a' c
  have topB : wingTop (bfZ b') (bfZ c) = bfZ (b'.gcd c) := bfZSum b' c
  rw [topA] at left
  rw [topB] at right
  simp only [wingBottom,bodyBottom,meetA,meetB,bfZSum,Nat.gcd_comm v u] at left right
  have dvdL : Nat.gcd a' c ∣ Nat.gcd a' v := Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
    ((Nat.gcd_dvd_right _ _).trans ((bfZLe _ _).mp vin))
  have dvdR : Nat.gcd b' c ∣ Nat.gcd b' u := Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
    ((Nat.gcd_dvd_right _ _).trans ((bfZLe _ _).mp uin))
  have dvdK : c ∣ Nat.gcd u v := Nat.dvd_gcd ((bfZLe _ _).mp uin) ((bfZLe _ _).mp vin)
  rw [bfZQuotientSize _ _ (Nat.gcd_pos_of_pos_left _ apos').ne' dvdL,
    bfZQuotientSize _ _ cpos.ne' dvdK] at left
  rw [bfZQuotientSize _ _ (Nat.gcd_pos_of_pos_left _ bpos').ne' dvdR,
    bfZQuotientSize _ _ cpos.ne' dvdK] at right
  exact ⟨left,right.symm⟩

end NamedIntegerExamples
section SquareAndStabilizer

open Finset Subgroup
open scoped Pointwise

private def bfFiniteSubgroup {G : Type*} [Group G] (S : Finset G)
    (one : (1 : G) ∈ S) (mul : ∀ a ∈ S, ∀ b ∈ S, a*b ∈ S)
    (inv : ∀ a ∈ S, a⁻¹ ∈ S) : Subgroup G where
  carrier := S
  one_mem' := one
  mul_mem' {a b} ha hb := mul a ha b hb
  inv_mem' {a} ha := inv a ha

private def bfSetProduct {G : Type*} [Group G] [DecidableEq G] (U V : Finset G) : Finset G :=
  (U ×ˢ V).image (fun x => x.1*x.2)

private theorem bfSetProductAsSet {G : Type*} [Group G] [DecidableEq G] (U V : Finset G) :
    (bfSetProduct U V : Set G) = (U : Set G) * (V : Set G) := by
  ext x
  change x ∈ bfSetProduct U V ↔ _
  rw [bfSetProduct, Finset.mem_image, Set.mem_mul]
  constructor
  · rintro ⟨⟨a,b⟩, h, rfl⟩
    exact ⟨a, (Finset.mem_product.mp h).1, b, (Finset.mem_product.mp h).2, rfl⟩
  · rintro ⟨a,ha,b,hb,rfl⟩
    exact ⟨(a,b), Finset.mem_product.mpr ⟨ha,hb⟩, rfl⟩

private theorem bfRelativeCard {G : Type*} [Group G] [Finite G] (H K : Subgroup G)
    (h : K ≤ H) : Nat.card (H ⧸ K.subgroupOf H) = Nat.card H / Nat.card K := by
  rw [← Subgroup.index_eq_card, Subgroup.index_eq_card_div,
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe h).toEquiv]

private abbrev BFS4 := Equiv.Perm (Fin 4)
private def bfPSquareRotation : BFS4 := Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3
private def bfQSquareRotation : BFS4 := Equiv.swap 0 1 * Equiv.swap 1 3 * Equiv.swap 3 2
private def bf13 : BFS4 := Equiv.swap 0 2
private def bf24 : BFS4 := Equiv.swap 1 3
private def bf14 : BFS4 := Equiv.swap 0 3
private def bf23 : BFS4 := Equiv.swap 1 2
private def bf12 : BFS4 := Equiv.swap 0 1
private def bfD12 : BFS4 := Equiv.swap 0 1 * Equiv.swap 2 3
private def bfD13 : BFS4 := Equiv.swap 0 2 * Equiv.swap 1 3
private def bfD14 : BFS4 := Equiv.swap 0 3 * Equiv.swap 1 2
private def bfVSet : Finset BFS4 := {1, bfD12, bfD13, bfD14}
private def bfPSet : Finset BFS4 :=
  {1, bfPSquareRotation, bfD13, bfPSquareRotation⁻¹, bf13, bf24, bfD12, bfD14}
private def bfQSet : Finset BFS4 :=
  {1, bfQSquareRotation, bfD14, bfQSquareRotation⁻¹, bf14, bf23, bfD12, bfD13}
private def bfFix4Set : Finset BFS4 := univ.filter (fun g => g 3 = 3)
private def bfCycle : BFS4 := bf12 * bf23
private def bfFix4AltSet : Finset BFS4 := {1, bfCycle, bfCycle⁻¹}
private def bfP : Subgroup BFS4 := bfFiniteSubgroup bfPSet (by decide) (by decide) (by decide)
private def bfQ : Subgroup BFS4 := bfFiniteSubgroup bfQSet (by decide) (by decide) (by decide)
private def bfV : Subgroup BFS4 := bfFiniteSubgroup bfVSet (by decide) (by decide) (by decide)
private def bfFix4 : Subgroup BFS4 := bfFiniteSubgroup bfFix4Set (by decide) (by decide) (by decide)
private def bfFix4Alt : Subgroup BFS4 := bfFiniteSubgroup bfFix4AltSet (by decide) (by decide) (by decide)
private def bfOpeningBodySet : Finset BFS4 := {1, bf13}
private def bfOpeningBody : Subgroup BFS4 :=
  bfFiniteSubgroup bfOpeningBodySet (by decide) (by decide) (by decide)

private theorem bfVLeP : bfV ≤ bfP := (by decide : ∀ x : BFS4, x ∈ bfVSet → x ∈ bfPSet)
private theorem bfVLeQ : bfV ≤ bfQ := (by decide : ∀ x : BFS4, x ∈ bfVSet → x ∈ bfQSet)
private theorem bfFixAltLeFix : bfFix4Alt ≤ bfFix4 :=
  (by decide : ∀ x : BFS4, x ∈ bfFix4AltSet → x ∈ bfFix4Set)

private theorem bfVNormalInP : (bfV.subgroupOf bfP).Normal := by
  apply Subgroup.normal_of_index_eq_two
  rw [Subgroup.index_eq_card_div, Nat.card_congr (Subgroup.subgroupOfEquivOfLe bfVLeP).toEquiv]
  have p : Nat.card bfP = 8 := (Nat.card_eq_finsetCard bfPSet).trans (by decide)
  have v : Nat.card bfV = 4 := (Nat.card_eq_finsetCard bfVSet).trans (by decide)
  rw [p,v]

private theorem bfFixAltNormalInFix : (bfFix4Alt.subgroupOf bfFix4).Normal := by
  apply Subgroup.normal_of_index_eq_two
  rw [Subgroup.index_eq_card_div, Nat.card_congr (Subgroup.subgroupOfEquivOfLe bfFixAltLeFix).toEquiv]
  have b : Nat.card bfFix4 = 6 := (Nat.card_eq_finsetCard bfFix4Set).trans (by decide)
  have c : Nat.card bfFix4Alt = 3 := (Nat.card_eq_finsetCard bfFix4AltSet).trans (by decide)
  rw [b,c]

private theorem bfOpeningMeet : bfP ⊓ bfFix4 = bfOpeningBody := by
  ext x
  change (x ∈ bfPSet ∧ x ∈ bfFix4Set) ↔ x ∈ bfOpeningBodySet
  exact (by decide : ∀ x : BFS4, (x ∈ bfPSet ∧ x ∈ bfFix4Set) ↔ x ∈ bfOpeningBodySet) x

private theorem bfVMeetFixTrivial : bfV ⊓ bfFix4 = ⊥ := by
  ext x
  change (x ∈ bfVSet ∧ x ∈ bfFix4Set) ↔ x = 1
  exact (by decide : ∀ x : BFS4, (x ∈ bfVSet ∧ x ∈ bfFix4Set) ↔ x = 1) x

private theorem bfOpeningOppositeMeetTrivial : bfP ⊓ bfFix4Alt = ⊥ := by
  have PCard : Nat.card bfP = 8 := (Nat.card_eq_finsetCard bfPSet).trans (by decide)
  have BCard : Nat.card bfFix4Alt = 3 := (Nat.card_eq_finsetCard bfFix4AltSet).trans (by decide)
  have p := Subgroup.card_dvd_of_le (inf_le_left : bfP ⊓ bfFix4Alt ≤ bfP)
  have b := Subgroup.card_dvd_of_le (inf_le_right : bfP ⊓ bfFix4Alt ≤ bfFix4Alt)
  rw [PCard] at p
  rw [BCard] at b
  apply Subgroup.eq_bot_of_card_eq
  exact Nat.dvd_one.mp (Nat.dvd_gcd p b)

theorem butterflyS4OpeningComputations :
    Nat.card bfP = 8 ∧ Nat.card bfV = 4 ∧ Nat.card bfFix4 = 6 ∧ Nat.card bfFix4Alt = 3 ∧
    (bfV.subgroupOf bfP).Normal ∧ (bfFix4Alt.subgroupOf bfFix4).Normal ∧
    bfP ⊓ bfFix4 = bfOpeningBody ∧ bfV ⊓ bfFix4 = ⊥ ∧ bfP ⊓ bfFix4Alt = ⊥ ∧
    (bfV : Set BFS4) * (bfOpeningBody : Set BFS4) = bfP ∧
    (bfFix4Alt : Set BFS4) * (bfOpeningBody : Set BFS4) = bfFix4 ∧
    Nat.card (bfP ⧸ bfV.subgroupOf bfP) = 2 ∧
    Nat.card (bfFix4 ⧸ bfFix4Alt.subgroupOf bfFix4) = 2 ∧
    Nat.card (bfOpeningBody ⧸ (⊥ : Subgroup bfOpeningBody)) = 2 := by
  have p : Nat.card bfP = 8 := (Nat.card_eq_finsetCard bfPSet).trans (by decide)
  have v : Nat.card bfV = 4 := (Nat.card_eq_finsetCard bfVSet).trans (by decide)
  have b : Nat.card bfFix4 = 6 := (Nat.card_eq_finsetCard bfFix4Set).trans (by decide)
  have c : Nat.card bfFix4Alt = 3 := (Nat.card_eq_finsetCard bfFix4AltSet).trans (by decide)
  have body : Nat.card bfOpeningBody = 2 := (Nat.card_eq_finsetCard bfOpeningBodySet).trans (by decide)
  refine ⟨p,v,b,c,bfVNormalInP,bfFixAltNormalInFix,bfOpeningMeet,bfVMeetFixTrivial,
    bfOpeningOppositeMeetTrivial,?_,?_,?_,?_,?_⟩
  · change (bfVSet : Set BFS4) * (bfOpeningBodySet : Set BFS4) = bfPSet
    rw [← bfSetProductAsSet, show bfSetProduct bfVSet bfOpeningBodySet = bfPSet by decide]
  · change (bfFix4AltSet : Set BFS4) * (bfOpeningBodySet : Set BFS4) = bfFix4Set
    rw [← bfSetProductAsSet, show bfSetProduct bfFix4AltSet bfOpeningBodySet = bfFix4Set by decide]
  · rw [bfRelativeCard bfP bfV bfVLeP,p,v]
  · rw [bfRelativeCard bfFix4 bfFix4Alt bfFixAltLeFix,b,c]
  · rw [← Subgroup.index_eq_card, Subgroup.index_bot, body]

theorem butterflyS4OpeningNonidentityRepresentative :
    bf13 ∈ bfOpeningBody ∧ bf13 ∈ bfP ∧ bf13 ∈ bfFix4 ∧
      bf13 ∉ bfV ∧ bf13 ∉ bfFix4Alt ∧ bf13 ≠ 1 :=
  ⟨(by decide : bf13 ∈ bfOpeningBodySet), (by decide : bf13 ∈ bfPSet),
    (by decide : bf13 ∈ bfFix4Set), (by decide : bf13 ∉ bfVSet),
    (by decide : bf13 ∉ bfFix4AltSet), by decide⟩

end SquareAndStabilizer
section SignAndSylowExamples

open Finset Subgroup
open scoped Pointwise

private abbrev bfS4Alt := alternatingGroup (Fin 4)

private theorem bfVNormalInS4 : bfV.Normal where
  conj_mem x hx y := (by decide : ∀ x : BFS4, x ∈ bfVSet → ∀ y : BFS4, y*x*y⁻¹ ∈ bfVSet) x hx y

private theorem bfSignMeet : bfFix4 ⊓ bfS4Alt = bfFix4Alt := by
  ext x
  change (x ∈ bfFix4Set ∧ x.sign = 1) ↔ x ∈ bfFix4AltSet
  exact (by decide : ∀ x : BFS4, (x ∈ bfFix4Set ∧ x.sign = 1) ↔ x ∈ bfFix4AltSet) x

private theorem bfSignFullProduct : (bfV : Set BFS4) * (bfFix4 : Set BFS4) = Set.univ := by
  change (bfVSet : Set BFS4) * (bfFix4Set : Set BFS4) = _
  rw [← bfSetProductAsSet, show bfSetProduct bfVSet bfFix4Set = univ by decide, Finset.coe_univ]

private theorem bfSignEvenProduct : (bfV : Set BFS4) * (bfFix4Alt : Set BFS4) = bfS4Alt := by
  change (bfVSet : Set BFS4) * (bfFix4AltSet : Set BFS4) = _
  rw [← bfSetProductAsSet, show bfSetProduct bfVSet bfFix4AltSet = univ.filter (fun x => x.sign = 1) by decide]
  ext x
  change x ∈ (univ.filter fun x : BFS4 => x.sign = 1) ↔ x.sign = 1
  simp

private theorem bfSignWingProduct : ((⊤ : Subgroup BFS4) : Set BFS4) = (bfFix4 : Set BFS4) * bfS4Alt := by
  ext x
  change x ∈ Set.univ ↔ ∃ a ∈ bfFix4Set, ∃ d : BFS4, d.sign = 1 ∧ a*d = x
  exact (by decide : ∀ x : BFS4, True ↔ ∃ a ∈ bfFix4Set, ∃ d : BFS4, d.sign = 1 ∧ a*d = x) x

private instance bfS4SignWingBottomNormal : (bfS4Alt.subgroupOf (⊤ : Subgroup BFS4)).Normal :=
  Subgroup.Normal.comap inferInstance _

private instance bfS4StabilizerSignNormal : (bfFix4Alt.subgroupOf bfFix4).Normal := bfFixAltNormalInFix

private noncomputable def bfSignWingIso :
    bfFix4 ⧸ bfFix4Alt.subgroupOf bfFix4 ≃*
      (⊤ : Subgroup BFS4) ⧸ bfS4Alt.subgroupOf (⊤ : Subgroup BFS4) :=
  butterflyBodyToWingByDiamond bfFix4 ⊤ bfS4Alt bfFix4Alt le_top le_top bfSignWingProduct bfSignMeet

theorem butterflySignSeenTwice :
    bfV.Normal ∧ bfV ⊓ bfFix4 = ⊥ ∧
    ((bfV : Set BFS4) * (bfFix4 : Set BFS4)).ncard = 24 ∧
    ((bfV : Set BFS4) * (bfFix4Alt : Set BFS4)).ncard = 12 ∧
    (bfV : Set BFS4) * (bfFix4 : Set BFS4) = Set.univ ∧
    (bfV : Set BFS4) * (bfFix4Alt : Set BFS4) = bfS4Alt ∧
    Nat.card (bfFix4 ⧸ bfFix4Alt.subgroupOf bfFix4) = 2 ∧
    Nat.card (BFS4 ⧸ bfS4Alt) = 2 ∧
    Nat.card (BFS4 ⧸ bfV) = 6 := by
  have PCard : Nat.card bfV = 4 := (Nat.card_eq_finsetCard bfVSet).trans (by decide)
  have BCard : Nat.card bfFix4 = 6 := (Nat.card_eq_finsetCard bfFix4Set).trans (by decide)
  have ACard : Nat.card bfFix4Alt = 3 := (Nat.card_eq_finsetCard bfFix4AltSet).trans (by decide)
  have all : Nat.card BFS4 = 24 := Nat.card_eq_fintype_card.trans (by decide)
  have even : Nat.card bfS4Alt = 12 := Nat.card_eq_fintype_card.trans (by decide)
  have bot : bfV ⊓ bfFix4Alt = ⊥ := by
    exact le_antisymm ((inf_le_inf_left _ bfFixAltLeFix).trans bfVMeetFixTrivial.le) bot_le
  let : bfV.Normal := bfVNormalInS4
  refine ⟨bfVNormalInS4,bfVMeetFixTrivial,?_,?_,bfSignFullProduct,bfSignEvenProduct,?_,?_,?_⟩
  · rw [SecondIsomorphism.diamondSizeByCosetCount, PCard, BCard, bfVMeetFixTrivial, Subgroup.card_bot]
  · rw [SecondIsomorphism.diamondSizeByCosetCount, PCard, ACard, bot, Subgroup.card_bot]
  · rw [bfRelativeCard bfFix4 bfFix4Alt bfFixAltLeFix, BCard, ACard]
  · rw [← Subgroup.index_eq_card, Subgroup.index_eq_card_div, all, even]
  · rw [← Subgroup.index_eq_card, Subgroup.index_eq_card_div, all, PCard]

theorem butterflySignRepresentative :
    let t : bfFix4 := ⟨bf12, (by decide : bf12 ∈ bfFix4Set)⟩
    bfSignWingIso (t : bfFix4 ⧸ bfFix4Alt.subgroupOf bfFix4) =
      (⟨bf12, Subgroup.mem_top bf12⟩ : ↥(⊤ : Subgroup BFS4)) ∧ bf12.sign = -1 := by
  intro t
  refine ⟨?_,by decide⟩
  exact butterflyBodyToWingByDiamond_apply bfFix4 ⊤ bfS4Alt bfFix4Alt
    le_top le_top bfSignWingProduct bfSignMeet t

private def bfZPSet : Finset BFS4 := {1, bfD13}
private def bfZQSet : Finset BFS4 := {1, bfD14}
private def bfZP : Subgroup BFS4 := bfFiniteSubgroup bfZPSet (by decide) (by decide) (by decide)
private def bfZQ : Subgroup BFS4 := bfFiniteSubgroup bfZQSet (by decide) (by decide) (by decide)

private theorem bfPCenter : bfZP.subgroupOf bfP = center bfP := by
  ext x
  rw [Subgroup.mem_center_iff]
  change x.val ∈ bfZPSet ↔ ∀ (y : bfP), y*x = x*y
  have table : ∀ x : BFS4, x ∈ bfPSet → (x ∈ bfZPSet ↔ ∀ y ∈ bfPSet, y*x = x*y) := by decide
  rw [table x.val x.property]
  exact ⟨fun h y => Subtype.ext (h y.val y.property),
    fun h y hy => congrArg (fun z : bfP => z.val) (h ⟨y,hy⟩)⟩

private theorem bfQCenter : bfZQ.subgroupOf bfQ = center bfQ := by
  ext x
  rw [Subgroup.mem_center_iff]
  change x.val ∈ bfZQSet ↔ ∀ (y : bfQ), y*x = x*y
  have table : ∀ x : BFS4, x ∈ bfQSet → (x ∈ bfZQSet ↔ ∀ y ∈ bfQSet, y*x = x*y) := by decide
  rw [table x.val x.property]
  exact ⟨fun h y => Subtype.ext (h y.val y.property),
    fun h y hy => congrArg (fun z : bfQ => z.val) (h ⟨y,hy⟩)⟩

private theorem bfPQMeet : bfP ⊓ bfQ = bfV := by
  ext x
  change (x ∈ bfPSet ∧ x ∈ bfQSet) ↔ x ∈ bfVSet
  exact (by decide : ∀ x : BFS4, (x ∈ bfPSet ∧ x ∈ bfQSet) ↔ x ∈ bfVSet) x

private theorem bfZPInV : bfZP ≤ bfV := (by decide : ∀ x : BFS4, x ∈ bfZPSet → x ∈ bfVSet)
private theorem bfZQInV : bfZQ ≤ bfV := (by decide : ∀ x : BFS4, x ∈ bfZQSet → x ∈ bfVSet)

theorem butterflyTwoSylowCentres :
    Nat.card bfP = 8 ∧ Nat.card bfQ = 8 ∧
    bfP ⊓ bfQ = bfV ∧ bfZP.subgroupOf bfP = center bfP ∧ bfZQ.subgroupOf bfQ = center bfQ ∧
    (bfZP.subgroupOf bfP).Normal ∧ (bfZQ.subgroupOf bfQ).Normal :=
  ⟨(Nat.card_eq_finsetCard bfPSet).trans (by decide),
    (Nat.card_eq_finsetCard bfQSet).trans (by decide),bfPQMeet,bfPCenter,bfQCenter,
    bfPCenter.symm ▸ inferInstance,bfQCenter.symm ▸ inferInstance⟩

theorem butterflyTwoSylowsWingOfOrderTwo :
    bfQ ⊓ bfP = bfV ∧ bfZQ ⊓ bfP = bfZQ ∧ bfQ ⊓ (⊥ : Subgroup BFS4) = ⊥ ∧
    (bfZQ : Set BFS4) * (bfV : Set BFS4) = bfV ∧
    (bfZQ : Set BFS4) * ((⊥ : Subgroup BFS4) : Set BFS4) = bfZQ ∧
    ((⊥ : Subgroup BFS4) : Set BFS4) * (bfZQ : Set BFS4) = bfZQ ∧
    Nat.card (bfV ⧸ bfZQ.subgroupOf bfV) = 2 := by
  have zs : Nat.card bfZQ = 2 := (Nat.card_eq_finsetCard bfZQSet).trans (by decide)
  have v : Nat.card bfV = 4 := (Nat.card_eq_finsetCard bfVSet).trans (by decide)
  refine ⟨(inf_comm _ _).trans bfPQMeet, inf_of_le_left (bfZQInV.trans bfVLeP), inf_bot_eq _,
    ?_, ?_, ?_, ?_⟩
  · change (bfZQSet : Set BFS4) * (bfVSet : Set BFS4) = bfVSet
    rw [← bfSetProductAsSet, show bfSetProduct bfZQSet bfVSet = bfVSet by decide]
  · rw [Subgroup.coe_bot]
    exact mul_one _
  · rw [Subgroup.coe_bot]
    exact one_mul _
  · rw [bfRelativeCard bfV bfZQ bfZQInV,v,zs]

theorem butterflyTwoSylowsCollapsedWing :
    bfQ ⊓ bfZP = bfZP ∧ (bfZP : Set BFS4) * (bfV : Set BFS4) = bfV ∧
    (bfZQ : Set BFS4) * (bfZP : Set BFS4) = bfV ∧
    (bfZP : Set BFS4) * (bfZQ : Set BFS4) = bfV ∧ Nat.card (bfV ⧸ (⊤ : Subgroup bfV)) = 1 := by
  refine ⟨inf_of_le_right (bfZPInV.trans bfVLeQ), ?_, ?_, ?_, ?_⟩
  · change (bfZPSet : Set BFS4) * (bfVSet : Set BFS4) = bfVSet
    rw [← bfSetProductAsSet, show bfSetProduct bfZPSet bfVSet = bfVSet by decide]
  · change (bfZQSet : Set BFS4) * (bfZPSet : Set BFS4) = bfVSet
    rw [← bfSetProductAsSet, show bfSetProduct bfZQSet bfZPSet = bfVSet by decide]
  · change (bfZPSet : Set BFS4) * (bfZQSet : Set BFS4) = bfVSet
    rw [← bfSetProductAsSet, show bfSetProduct bfZPSet bfZQSet = bfVSet by decide]
  · rw [← Subgroup.index_eq_card, Subgroup.index_top]

end SignAndSylowExamples
section NamedCounterexamples

open Finset Subgroup
open scoped Pointwise

private abbrev BFS3 := Equiv.Perm (Fin 3)
private def bfT : BFS3 := Equiv.swap 0 1
private def bfU : BFS3 := Equiv.swap 0 2
private def bfW : BFS3 := Equiv.swap 1 2
private def bfS3Cycle := bfT * bfW
private def bfTSet : Finset BFS3 := {1, bfT}
private def bfUSet : Finset BFS3 := {1, bfU}
private def bfTGroup : Subgroup BFS3 := bfFiniteSubgroup bfTSet (by decide) (by decide) (by decide)
private def bfUGroup : Subgroup BFS3 := bfFiniteSubgroup bfUSet (by decide) (by decide) (by decide)

private theorem bfS3Conjugation : bfU*bfT*bfU⁻¹ = bfW ∧ bfW ∉ bfTGroup :=
  ⟨by decide,(by decide : bfW ∉ bfTSet)⟩

private theorem bfTGroupNotNormal : ¬ bfTGroup.Normal := by
  intro normal
  have wrong := normal.conj_mem _ (by change bfT ∈ bfTSet; decide) bfU
  rw [bfS3Conjugation.1] at wrong
  exact bfS3Conjugation.2 wrong

theorem butterflyNoNormalityFirstWitness :
    ((⊤ : Subgroup BFS3) ⊓ bfUGroup) = bfUGroup ∧
    (bfTGroup : Set BFS3) * (bfUGroup : Set BFS3) =
      (({1, bfT, bfU, bfS3Cycle⁻¹} : Finset BFS3) : Set BFS3) ∧
    ((bfTGroup : Set BFS3) * (bfUGroup : Set BFS3)).ncard = 4 ∧
    ¬ ∃ L : Subgroup BFS3, (L : Set BFS3) = (bfTGroup : Set BFS3) * (bfUGroup : Set BFS3) := by
  have prod : (bfTGroup : Set BFS3) * (bfUGroup : Set BFS3) =
      (({1,bfT,bfU,bfS3Cycle⁻¹} : Finset BFS3) : Set BFS3) := by
    change (bfTSet : Set BFS3) * (bfUSet : Set BFS3) = _
    rw [← bfSetProductAsSet, show bfSetProduct bfTSet bfUSet = {1,bfT,bfU,bfS3Cycle⁻¹} by decide]
  have count : ((bfTGroup : Set BFS3) * (bfUGroup : Set BFS3)).ncard = 4 := by
    rw [prod, Set.ncard_coe_finset]
    decide
  refine ⟨top_inf_eq _,prod,count,?_⟩
  rintro ⟨L, table⟩
  have card : Nat.card L = 4 := by
    change Nat.card (L : Set BFS3) = 4
    rw [table]
    exact (Nat.card_coe_set_eq _).trans count
  have six : Nat.card BFS3 = 6 := Nat.card_eq_fintype_card.trans (by decide)
  have dvd := L.card_subgroup_dvd_card
  rw [card,six] at dvd
  exact (by decide : ¬ (4 : ℕ) ∣ 6) dvd

theorem butterflyNoNormalityFirstWitnessFailedConjugation :
    ¬ bfUGroup ≤ normalizer bfTGroup := by
  intro incl
  have h := (Subgroup.le_normalizer_iff.mp incl)
    bfU (by change bfU ∈ bfUSet; decide) bfT (by change bfT ∈ bfTSet; decide)
  rw [bfS3Conjugation.1] at h
  exact bfS3Conjugation.2 h

theorem butterflyNoNormalitySecondWitness :
    wingTop bfTGroup (⊤ : Subgroup BFS3) = ⊤ ∧
    wingBottom bfTGroup (⊥ : Subgroup BFS3) = bfTGroup ∧
    bodyBottom bfTGroup ⊤ ⊥ = bfTGroup ∧
    bfU*bfT*bfU⁻¹ = bfW ∧ bfW ∉ bfTGroup ∧ ¬ bfTGroup.Normal := by
  simp only [wingTop,wingBottom,bodyBottom,sup_top_eq,sup_bot_eq,inf_top_eq]
  exact ⟨trivial,trivial,trivial,bfS3Conjugation.1,bfS3Conjugation.2,bfTGroupNotNormal⟩

theorem butterflyLowerWingNeedNotBeNormalInBigGroup :
    wingTop (⊥ : Subgroup BFS3) bfTGroup = bfTGroup ∧
    wingBottom (⊥ : Subgroup BFS3) bfTGroup = bfTGroup ∧
    bodyBottom (⊥ : Subgroup BFS3) bfTGroup bfTGroup = bfTGroup ∧
    ¬ (wingBottom (⊥ : Subgroup BFS3) bfTGroup).Normal ∧
    ¬ (bodyBottom (⊥ : Subgroup BFS3) bfTGroup bfTGroup).Normal ∧
    Nat.card (bfTGroup ⧸ (bfTGroup.subgroupOf bfTGroup)) = 1 := by
  simp only [wingTop,wingBottom,bodyBottom,bot_sup_eq,bot_inf_eq]
  refine ⟨trivial,trivial,trivial,bfTGroupNotNormal,bfTGroupNotNormal,?_⟩
  have equalTop : bfTGroup.subgroupOf bfTGroup = ⊤ :=
    Subgroup.subgroupOf_eq_top.mpr le_rfl
  rw [equalTop, ← Subgroup.index_eq_card, Subgroup.index_top]

private abbrev BFBit := Multiplicative (ZMod 2)
private abbrev BFKlein := BFBit × BFBit
private def bfBit : BFBit := Multiplicative.ofAdd 1
private def bfKa : BFKlein := (bfBit,1)
private def bfKb : BFKlein := (1,bfBit)
private def bfKDiag : BFKlein := bfKa*bfKb
private def bfKXSet : Finset BFKlein := {1,bfKDiag}
private def bfKYSet : Finset BFKlein := {1,bfKa}
private def bfKZSet : Finset BFKlein := {1,bfKb}
private def bfKX : Subgroup BFKlein :=
  bfFiniteSubgroup bfKXSet (by decide) (by decide) (by decide)
private def bfKY : Subgroup BFKlein :=
  bfFiniteSubgroup bfKYSet (by decide) (by decide) (by decide)
private def bfKZ : Subgroup BFKlein :=
  bfFiniteSubgroup bfKZSet (by decide) (by decide) (by decide)

theorem butterflyIntersectionDoesNotDistribute :
    (bfKY : Set BFKlein) * (bfKZ : Set BFKlein) = Set.univ ∧
    (bfKX : Set BFKlein) ∩ ((bfKY : Set BFKlein) * (bfKZ : Set BFKlein)) = bfKX ∧
    bfKX ⊓ bfKY = ⊥ ∧ bfKX ⊓ bfKZ = ⊥ ∧
    bfKDiag ∈ bfKX ∧ bfKa ∉ bfKX ∧ bfKb ∉ bfKX ∧
    bfKDiag ∉ ((bfKX ⊓ bfKY : Subgroup BFKlein) : Set BFKlein) *
      ((bfKX ⊓ bfKZ : Subgroup BFKlein) : Set BFKlein) := by
  have product : (bfKY : Set BFKlein) * (bfKZ : Set BFKlein) = Set.univ := by
    change (bfKYSet : Set BFKlein) * (bfKZSet : Set BFKlein) = _
    rw [← bfSetProductAsSet, show bfSetProduct bfKYSet bfKZSet = univ by decide, Finset.coe_univ]
  have y : bfKX ⊓ bfKY = ⊥ := by
    ext x
    change (x ∈ bfKXSet ∧ x ∈ bfKYSet) ↔ x = 1
    exact (by decide : ∀ x : BFKlein, (x ∈ bfKXSet ∧ x ∈ bfKYSet) ↔ x = 1) x
  have z : bfKX ⊓ bfKZ = ⊥ := by
    ext x
    change (x ∈ bfKXSet ∧ x ∈ bfKZSet) ↔ x = 1
    exact (by decide : ∀ x : BFKlein, (x ∈ bfKXSet ∧ x ∈ bfKZSet) ↔ x = 1) x
  refine ⟨product,?_,y,z,(by decide : bfKDiag ∈ bfKXSet),(by decide : bfKa ∉ bfKXSet),
    (by decide : bfKb ∉ bfKXSet),?_⟩
  · rw [product, Set.inter_univ]
  · rw [y,z,Subgroup.coe_bot]
    change bfKDiag ∉ (1 : Set BFKlein) * 1
    rw [one_mul]
    exact (by decide : bfKDiag ≠ 1)

private instance bfVNormalAbsolute : bfV.Normal := bfVNormalInS4

theorem butterflyWholeQuotientsCanDiffer :
    ¬ Nonempty ((BFS4 ⧸ bfV) ≃* (bfFix4 ⧸ bfFix4Alt.subgroupOf bfFix4)) := by
  rintro ⟨e⟩
  have counts := butterflySignSeenTwice
  have equal := Nat.card_congr e.toEquiv
  rw [counts.2.2.2.2.2.2.2.2, counts.2.2.2.2.2.2.1] at equal
  omega

end NamedCounterexamples
section OpeningQuotientMaps

open Subgroup
open scoped Pointwise

private instance bfOpeningLeftNormal : (bfV.subgroupOf bfP).Normal := bfVNormalInP

private theorem bfOpeningLeftContainsBody : bfOpeningBody ≤ bfP := bfOpeningMeet ▸ inf_le_left
private theorem bfOpeningRightContainsBody : bfOpeningBody ≤ bfFix4 := bfOpeningMeet ▸ inf_le_right

private theorem bfOpeningLeftProduct :
    (bfP : Set BFS4) = (bfOpeningBody : Set BFS4) * bfV := by
  change (bfPSet : Set BFS4) = (bfOpeningBodySet : Set BFS4) * (bfVSet : Set BFS4)
  rw [← bfSetProductAsSet, show bfSetProduct bfOpeningBodySet bfVSet = bfPSet by decide]

private theorem bfOpeningRightProduct :
    (bfFix4 : Set BFS4) = (bfOpeningBody : Set BFS4) * bfFix4Alt := by
  change (bfFix4Set : Set BFS4) = (bfOpeningBodySet : Set BFS4) * (bfFix4AltSet : Set BFS4)
  rw [← bfSetProductAsSet, show bfSetProduct bfOpeningBodySet bfFix4AltSet = bfFix4Set by decide]

private theorem bfOpeningLeftIntersection : bfOpeningBody ⊓ bfV = ⊥ := by
  ext x
  change (x ∈ bfOpeningBodySet ∧ x ∈ bfVSet) ↔ x = 1
  exact (by decide : ∀ x : BFS4, (x ∈ bfOpeningBodySet ∧ x ∈ bfVSet) ↔ x = 1) x

private theorem bfOpeningRightIntersection : bfOpeningBody ⊓ bfFix4Alt = ⊥ := by
  ext x
  change (x ∈ bfOpeningBodySet ∧ x ∈ bfFix4AltSet) ↔ x = 1
  exact (by decide : ∀ x : BFS4, (x ∈ bfOpeningBodySet ∧ x ∈ bfFix4AltSet) ↔ x = 1) x

noncomputable def butterflyOpeningS4BodyToLeft :
    bfOpeningBody ⧸ (⊥ : Subgroup BFS4).subgroupOf bfOpeningBody ≃* bfP ⧸ bfV.subgroupOf bfP :=
  butterflyBodyToWingByDiamond _ _ _ _ bfOpeningLeftContainsBody bfVLeP
    bfOpeningLeftProduct bfOpeningLeftIntersection

noncomputable def butterflyOpeningS4BodyToRight :
    bfOpeningBody ⧸ (⊥ : Subgroup BFS4).subgroupOf bfOpeningBody ≃*
      bfFix4 ⧸ bfFix4Alt.subgroupOf bfFix4 :=
  butterflyBodyToWingByDiamond _ _ _ _ bfOpeningRightContainsBody bfFixAltLeFix
    bfOpeningRightProduct bfOpeningRightIntersection

theorem butterflyOpeningS4MapsItsTransposition :
    let x : bfOpeningBody := ⟨bf13, butterflyS4OpeningNonidentityRepresentative.1⟩
    butterflyOpeningS4BodyToLeft x =
      (⟨bf13, butterflyS4OpeningNonidentityRepresentative.2.1⟩ : bfP) ∧
    butterflyOpeningS4BodyToRight x =
      (⟨bf13, butterflyS4OpeningNonidentityRepresentative.2.2.1⟩ : bfFix4) := by
  intro x
  exact ⟨butterflyBodyToWingByDiamond_apply _ _ _ _
    bfOpeningLeftContainsBody bfVLeP bfOpeningLeftProduct bfOpeningLeftIntersection x,
    butterflyBodyToWingByDiamond_apply _ _ _ _
      bfOpeningRightContainsBody bfFixAltLeFix bfOpeningRightProduct bfOpeningRightIntersection x⟩

noncomputable def butterflyOpeningIntegerBodyToLeft :
    bfZ 6 ⧸ (bfZ 12).subgroupOf (bfZ 6) ≃* bfZ 2 ⧸ (bfZ 4).subgroupOf (bfZ 2) :=
  butterflyBodyToWingByDiamond _ _ _ _ ((bfZLe _ _).mpr (by decide)) ((bfZLe _ _).mpr (by decide))
    (bfZProduct 6 4).symm (bfZMeet 6 4)

theorem butterflyOpeningIntegerMapSendsSixToSix :
    butterflyOpeningIntegerBodyToLeft (bfIntegerClassOfSix 6 (by decide)) =
      (bfIntegerClassOfSix 2 (by decide) : bfZ 2) :=
  butterflyBodyToWingByDiamond_apply _ _ _ _
    ((bfZLe _ _).mpr (by decide)) ((bfZLe _ _).mpr (by decide))
    (bfZProduct 6 4).symm (bfZMeet 6 4) (bfIntegerClassOfSix 6 (by decide))

theorem butterflySquareGroupsAreSylow :
    ∃ P Q : Sylow 2 BFS4, P.toSubgroup = bfP ∧ Q.toSubgroup = bfQ := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have size : Nat.card BFS4 = 24 := Nat.card_eq_fintype_card.trans (by decide)
  have p : Nat.card bfP = 8 := (Nat.card_eq_finsetCard bfPSet).trans (by decide)
  have q : Nat.card bfQ = 8 := (Nat.card_eq_finsetCard bfQSet).trans (by decide)
  have pIdx : ¬ 2 ∣ bfP.index := by
    rw [Subgroup.index_eq_card_div, size, p]
    decide
  have qIdx : ¬ 2 ∣ bfQ.index := by
    rw [Subgroup.index_eq_card_div, size, q]
    decide
  exact ⟨(IsPGroup.of_card (p := 2) (n := 3) p).toSylow pIdx,
    (IsPGroup.of_card (p := 2) (n := 3) q).toSylow qIdx, rfl, rfl⟩

theorem butterflyBodyTrivialExactlyWhenWingsCollapse {G : Type*} [Group G]
    (C L D K : Subgroup G) (inc : C ≤ L) (kin : K ≤ C)
    [(D.subgroupOf L).Normal] [(K.subgroupOf C).Normal]
    (prod : (L : Set G) = (C : Set G) * D) (meet : C ⊓ D = K) :
    Subsingleton (L ⧸ D.subgroupOf L) ↔ C = K := by
  let e := butterflyBodyToWingByRepresentatives C L D K inc prod meet
  constructor
  · intro collapsed
    apply le_antisymm _ kin
    intro x hx
    let xC : C := ⟨x,hx⟩
    have eq : (xC : C ⧸ K.subgroupOf C) = 1 := e.injective (collapsed.allEq _ _)
    exact (QuotientGroup.eq_one_iff xC).mp eq
  · intro equal
    constructor
    intro x y
    obtain ⟨a,rfl⟩ := e.surjective x
    obtain ⟨b,rfl⟩ := e.surjective y
    suffices a = b by rw [this]
    obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective (K.subgroupOf C) a
    obtain ⟨v,rfl⟩ := QuotientGroup.mk'_surjective (K.subgroupOf C) b
    have u1 : QuotientGroup.mk' (K.subgroupOf C) u = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (equal ▸ u.property)
    have v1 : QuotientGroup.mk' (K.subgroupOf C) v = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (equal ▸ v.property)
    exact u1.trans v1.symm

end OpeningQuotientMaps

end

section

section ButterflyExercises01And04

open AddSubgroup

private abbrev butterflyExZ (m : ℕ) := zmultiples (m : ℤ)
private abbrev butterflyExResidues (m : ℕ) := zmultiples (m : ZMod 36)

private theorem butterflyExIntIntersection (m n : ℕ) :
    butterflyExZ m ⊓ butterflyExZ n = butterflyExZ (m.lcm n) := by
  rw [Int.zmultiples_inf, Int.lcm, Int.natAbs_natCast, Int.natAbs_natCast]

private theorem butterflyExIntSum (m n : ℕ) :
    butterflyExZ m ⊔ butterflyExZ n = butterflyExZ (m.gcd n) := by
  rw [Int.zmultiples_sup, Int.gcd, Int.natAbs_natCast, Int.natAbs_natCast]

private theorem butterflyExIntQuotientOrder (m n : ℕ) (pos : 0 < m) (divides : m ∣ n) :
    Nat.card (butterflyExZ m ⧸ (butterflyExZ n).addSubgroupOf (butterflyExZ m)) = n / m := by
  have product := Int.relIndex_zmultiples_mul n m
  rw [Nat.gcd_eq_right divides] at product
  exact Nat.eq_of_mul_eq_mul_right pos (product.trans (Nat.div_mul_cancel divides).symm)

theorem butterflyEx01IntegerDiagram :
    let A := butterflyExZ 3
    let A₀ := butterflyExZ 36
    let B := butterflyExZ 10
    let B₀ := butterflyExZ 40
    A ⊓ B = butterflyExZ 30 ∧ A₀ ⊓ B = butterflyExZ 180 ∧ A ⊓ B₀ = butterflyExZ 120 ∧
    (A₀ ⊓ B) ⊔ (A ⊓ B₀) = butterflyExZ 60 ∧
    A₀ ⊔ (A ⊓ B) = butterflyExZ 6 ∧ A₀ ⊔ (A ⊓ B₀) = butterflyExZ 12 ∧
    B₀ ⊔ (A ⊓ B) = butterflyExZ 10 ∧ B₀ ⊔ (A₀ ⊓ B) = butterflyExZ 20 := by
  dsimp only
  simp only [butterflyExIntIntersection, butterflyExIntSum]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem butterflyEx01FiveQuotientOrders :
    Nat.card (butterflyExZ 6 ⧸ (butterflyExZ 12).addSubgroupOf (butterflyExZ 6)) = 2 ∧
    Nat.card (butterflyExZ 30 ⧸ (butterflyExZ 60).addSubgroupOf (butterflyExZ 30)) = 2 ∧
    Nat.card (butterflyExZ 10 ⧸ (butterflyExZ 20).addSubgroupOf (butterflyExZ 10)) = 2 ∧
    Nat.card (butterflyExZ 3 ⧸ (butterflyExZ 36).addSubgroupOf (butterflyExZ 3)) = 12 ∧
    Nat.card (butterflyExZ 10 ⧸ (butterflyExZ 40).addSubgroupOf (butterflyExZ 10)) = 4 :=
  ⟨butterflyExIntQuotientOrder 6 12 (by decide) (by decide),
    butterflyExIntQuotientOrder 30 60 (by decide) (by decide),
    butterflyExIntQuotientOrder 10 20 (by decide) (by decide),
    butterflyExIntQuotientOrder 3 36 (by decide) (by decide),
    butterflyExIntQuotientOrder 10 40 (by decide) (by decide)⟩

theorem butterflyEx01RightTopUnchangedBottomLarger :
    butterflyExZ 40 < butterflyExZ 20 := by
  have inc : butterflyExZ 40 ≤ butterflyExZ 20 := by
    rw [zmultiples_le, Int.mem_zmultiples_iff]
    decide
  refine lt_of_le_of_ne inc (fun eq => ?_)
  have equal := congrArg AddSubgroup.index eq
  rw [Int.index_zmultiples, Int.index_zmultiples] at equal
  exact (by decide : (40 : ℕ) ≠ 20) equal

private abbrev butterflyExIntTo36 := Int.castAddHom (ZMod 36)

private theorem butterflyExResidueImage (m : ℕ) :
    (butterflyExZ m).map butterflyExIntTo36 = butterflyExResidues m := by
  rw [AddMonoidHom.map_zmultiples]
  rfl

private theorem butterflyExResidueKernelIncluded (m : ℕ) (divides : m ∣ 36) :
    butterflyExIntTo36.ker ≤ butterflyExZ m := by
  rw [ZMod.ker_intCastAddHom, zmultiples_le, Int.mem_zmultiples_iff]
  exact_mod_cast divides

private theorem butterflyExResidueIntersection (m n : ℕ) (hm : m ∣ 36) (hn : n ∣ 36) :
    butterflyExResidues m ⊓ butterflyExResidues n = butterflyExResidues (m.lcm n) := by
  rw [← butterflyExResidueImage, ← butterflyExResidueImage, ← butterflyExResidueImage,
    ← butterflyExIntIntersection]
  apply AddSubgroup.comap_injective (f := butterflyExIntTo36) (ZMod.intCast_surjective (n := 36))
  rw [AddSubgroup.comap_inf, AddSubgroup.comap_map_eq, AddSubgroup.comap_map_eq, AddSubgroup.comap_map_eq,
    sup_eq_left.mpr (butterflyExResidueKernelIncluded m hm),
    sup_eq_left.mpr (butterflyExResidueKernelIncluded n hn),
    sup_eq_left.mpr (le_inf (butterflyExResidueKernelIncluded m hm) (butterflyExResidueKernelIncluded n hn))]

private theorem butterflyExResidueSum (m n : ℕ) :
    butterflyExResidues m ⊔ butterflyExResidues n = butterflyExResidues (m.gcd n) := by
  rw [← butterflyExResidueImage, ← butterflyExResidueImage, ← AddSubgroup.map_sup,
    butterflyExIntSum, butterflyExResidueImage]

private theorem butterflyExResidueOne :
    butterflyExResidues 1 = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x
  exact mem_zmultiples_iff.mpr ⟨k, by rw [zsmul_eq_mul, Nat.cast_one, mul_one]⟩

theorem butterflyEx04ResidueDiagram :
    let A := (⊤ : AddSubgroup (ZMod 36))
    let A₀ := butterflyExResidues 9
    let B := butterflyExResidues 2
    let B₀ := butterflyExResidues 12
    A ⊓ B = butterflyExResidues 2 ∧ A₀ ⊓ B = butterflyExResidues 18 ∧ A ⊓ B₀ = butterflyExResidues 12 ∧
    (A₀ ⊓ B) ⊔ (A ⊓ B₀) = butterflyExResidues 6 ∧
    A₀ ⊔ (A ⊓ B) = butterflyExResidues 1 ∧ A₀ ⊔ (A ⊓ B₀) = butterflyExResidues 3 ∧
    B₀ ⊔ (A ⊓ B) = butterflyExResidues 2 ∧ B₀ ⊔ (A₀ ⊓ B) = butterflyExResidues 6 := by
  dsimp only
  rw [top_inf_eq, top_inf_eq, butterflyExResidueIntersection 9 2 (by decide) (by decide)]
  simp only [butterflyExResidueSum]
  repeat' constructor

private theorem butterflyExResidueCard (m : ℕ) (divides : m ∣ 36) :
    Nat.card (butterflyExResidues m) = 36 / m := by
  rw [Nat.card_zmultiples, ZMod.addOrderOf_coe _ (by decide), Nat.gcd_eq_right divides]

private theorem butterflyExResidueQuotientCard (m n : ℕ) (hm : m ∣ 36) (hn : n ∣ 36)
    (divides : m ∣ n) :
    Nat.card (butterflyExResidues m ⧸ (butterflyExResidues n).addSubgroupOf (butterflyExResidues m)) =
      (36 / m) / (36 / n) := by
  have inc : butterflyExResidues n ≤ butterflyExResidues m := by
    rw [← butterflyExResidueImage, ← butterflyExResidueImage]
    apply AddSubgroup.map_mono
    rw [zmultiples_le, Int.mem_zmultiples_iff]
    exact_mod_cast divides
  have h : Nat.card ((butterflyExResidues n).addSubgroupOf (butterflyExResidues m)) =
      Nat.card (butterflyExResidues n) :=
    Nat.card_congr (AddSubgroup.addSubgroupOfEquivOfLe inc).toEquiv
  change ((butterflyExResidues n).addSubgroupOf (butterflyExResidues m)).toSubgroup.index = _
  rw [Subgroup.index_eq_card_div]
  change Nat.card (butterflyExResidues m) /
    Nat.card ((butterflyExResidues n).addSubgroupOf (butterflyExResidues m)) = _
  rw [h, butterflyExResidueCard m hm, butterflyExResidueCard n hn]

theorem butterflyEx04OrdersAndGenerators :
    let L := butterflyExResidues 1
    let L₀ := butterflyExResidues 3
    let C := butterflyExResidues 2
    let K := butterflyExResidues 6
    let a : L := ⟨2, by change (2 : ZMod 36) ∈ butterflyExResidues 1; rw [butterflyExResidueOne]; trivial⟩
    let b : C := ⟨2, mem_zmultiples _⟩
    Nat.card (L ⧸ L₀.addSubgroupOf L) = 3 ∧ Nat.card (C ⧸ K.addSubgroupOf C) = 3 ∧
    zmultiples (a : L ⧸ L₀.addSubgroupOf L) = ⊤ ∧ zmultiples (b : C ⧸ K.addSubgroupOf C) = ⊤ := by
  dsimp only
  have left := butterflyExResidueQuotientCard 1 3 (by decide) (by decide) (by decide)
  have body := butterflyExResidueQuotientCard 2 6 (by decide) (by decide) (by decide)
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have not3 : (2 : ZMod 36) ∉ butterflyExResidues 3 := by
    have order : addOrderOf ((3 : ℕ) : ZMod 36) = 12 := ZMod.addOrderOf_coe 3 (by decide)
    rw [mem_zmultiples_iff_mem_range_addOrderOf, order]
    decide
  have not6 : (2 : ZMod 36) ∉ butterflyExResidues 6 := by
    have order : addOrderOf ((6 : ℕ) : ZMod 36) = 6 := ZMod.addOrderOf_coe 6 (by decide)
    rw [mem_zmultiples_iff_mem_range_addOrderOf, order]
    decide
  refine ⟨left, body, zmultiples_eq_top_of_prime_card left ?_, zmultiples_eq_top_of_prime_card body ?_⟩
  · intro eq
    have m := (QuotientAddGroup.eq_zero_iff _).mp eq
    exact not3 m
  · intro eq
    have m := (QuotientAddGroup.eq_zero_iff _).mp eq
    exact not6 m

end ButterflyExercises01And04
section ButterflyExercises02And03

open Subgroup
open Arche.Lessons.Homomorphisms.SecondIsomorphism
open scoped Pointwise

private def butterflyExSubgroupFromFinset {G : Type*} [Group G] (S : Finset G)
    (one : 1 ∈ S) (div : ∀ a ∈ S, ∀ b ∈ S, a / b ∈ S) : Subgroup G :=
  Subgroup.ofDiv S ⟨1, one⟩ (fun a ha b hb => by
    change a * b⁻¹ ∈ S
    simpa only [div_eq_mul_inv] using div a ha b hb)

private theorem butterflyExCardFromCarrier {G : Type*} [Group G] (H : Subgroup G)
    (S : Finset G) (carrier : (H : Set G) = S) : Nat.card H = S.card := by
  change Nat.card (↑(H : Set G)) = _
  rw [carrier]
  exact Nat.card_eq_finsetCard S

private theorem butterflyExFiniteQuotientOrder {G : Type*} [Group G] [Finite G]
    (H N : Subgroup G) (inc : N ≤ H) :
    Nat.card (H ⧸ N.subgroupOf H) = Nat.card H / Nat.card N := by
  rw [← Subgroup.index_eq_card, Subgroup.index_eq_card_div,
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe inc).toEquiv]

private theorem butterflyExJoinOrder {G : Type*} [Group G] [Finite G] (A B : Subgroup G) [A.Normal] :
    Nat.card (A ⊔ B : Subgroup G) = Nat.card A * Nat.card B / Nat.card (A ⊓ B : Subgroup G) := by
  have formula := diamondSizeByCosetCount B A
  rw [← normalProductByProjectionIsJoin B A, sup_comm B A, inf_comm B A, mul_comm] at formula
  exact formula

private theorem butterflyExQuotientOfTopOrder {G : Type*} [Group G] :
    Nat.card (G ⧸ (⊤ : Subgroup G)) = 1 :=
  Nat.card_eq_one_iff_unique.mpr
    ⟨⟨fun x y => Quotient.inductionOn₂ x y fun a b => QuotientGroup.eq.mpr
      (Subgroup.mem_top (a⁻¹ * b))⟩, ⟨1⟩⟩

private abbrev ButterflyExA4 := alternatingGroup (Fin 4)
private abbrev ButterflyExS4 := Equiv.Perm (Fin 4)
private def butterflyExDoubleA : ButterflyExS4 := Equiv.swap 0 1 * Equiv.swap 2 3
private def butterflyExDoubleB : ButterflyExS4 := Equiv.swap 0 2 * Equiv.swap 1 3
private def butterflyExDoubleC : ButterflyExS4 := Equiv.swap 0 3 * Equiv.swap 1 2
private def butterflyExThree : ButterflyExA4 :=
  ⟨Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
private def butterflyExDoubleA4 : ButterflyExA4 :=
  ⟨butterflyExDoubleA, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
private def butterflyExDoubleC4 : ButterflyExA4 :=
  ⟨butterflyExDoubleC, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
private def butterflyExVSet : Finset ButterflyExS4 := {1, butterflyExDoubleA, butterflyExDoubleB, butterflyExDoubleC}
private def butterflyExVS4 : Subgroup ButterflyExS4 :=
  butterflyExSubgroupFromFinset butterflyExVSet (by decide)
    (by decide : ∀ x ∈ butterflyExVSet, ∀ y ∈ butterflyExVSet, x / y ∈ butterflyExVSet)
private abbrev butterflyExV := butterflyExVS4.comap (alternatingGroup (Fin 4)).subtype
private abbrev butterflyExT := zpowers butterflyExThree
private abbrev butterflyExA4Bad := zpowers butterflyExDoubleA4

private instance : butterflyExV.Normal := by
  have ns : butterflyExVS4.Normal := ⟨(by decide : ∀ x ∈ butterflyExVSet, ∀ y : ButterflyExS4,
    y * x * y⁻¹ ∈ butterflyExVSet)⟩
  exact ns.comap _

private theorem butterflyExA4Card : Nat.card ButterflyExA4 = 12 := by rw [Nat.card_eq_fintype_card]; decide

private theorem butterflyExVCard : Nat.card butterflyExV = 4 := by
  let S : Finset ButterflyExA4 := Finset.univ.filter fun p => p.val ∈ butterflyExVSet
  have carrier : (butterflyExV : Set ButterflyExA4) = S := by
    ext x
    change x.val ∈ butterflyExVSet ↔ x ∈ S
    simp [S]
  exact (butterflyExCardFromCarrier _ S carrier).trans (by decide)

private theorem butterflyExTCard : Nat.card butterflyExT = 3 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact (Nat.card_zpowers _).trans (orderOf_eq_prime (by decide) (by decide))

private theorem butterflyExA4Meet : butterflyExV ⊓ butterflyExT = ⊥ := by
  have card := card_dvd_of_le (inf_le_left : butterflyExV ⊓ butterflyExT ≤ butterflyExV)
  have card' := card_dvd_of_le (inf_le_right : butterflyExV ⊓ butterflyExT ≤ butterflyExT)
  rw [butterflyExVCard] at card
  rw [butterflyExTCard] at card'
  have one : Nat.card (butterflyExV ⊓ butterflyExT : Subgroup ButterflyExA4) ∣ 1 :=
    Nat.dvd_gcd card card'
  exact (Subgroup.eq_bot_iff_card _).mpr (Nat.dvd_one.mp one)

private theorem butterflyExA4Join : butterflyExV ⊔ butterflyExT = ⊤ := by
  apply (Subgroup.card_eq_iff_eq_top _).mp
  rw [butterflyExJoinOrder, butterflyExA4Meet, Subgroup.card_bot, butterflyExVCard,
    butterflyExTCard, butterflyExA4Card]

theorem butterflyEx02TwoConfigurations :
    let A : Subgroup ButterflyExA4 := ⊤
    let A₀ := butterflyExV
    let B := butterflyExT
    let C := A ⊓ B
    ((A₀.subgroupOf A).Normal ∧ ((⊥ : Subgroup ButterflyExA4).subgroupOf B).Normal ∧
      (B.subgroupOf B).Normal) ∧
    C = B ∧ A₀ ⊓ B = ⊥ ∧ A₀ ⊔ C = A ∧
    ((A₀ ⊓ B) ⊔ (A ⊓ ⊥) = ⊥ ∧ A₀ ⊔ (A ⊓ ⊥) = A₀ ∧ ⊥ ⊔ C = B ∧ ⊥ ⊔ (A₀ ⊓ B) = ⊥) ∧
    ((A₀ ⊓ B) ⊔ (A ⊓ B) = C ∧ A₀ ⊔ (A ⊓ B) = A ∧ B ⊔ C = B ∧ B ⊔ (A₀ ⊓ B) = B) := by
  dsimp only
  exact ⟨⟨inferInstance, by simp only [Subgroup.bot_subgroupOf]; infer_instance,
    by rw [Subgroup.subgroupOf_self]; infer_instance⟩, by
    simp only [top_inf_eq, butterflyExA4Meet, butterflyExA4Join, bot_sup_eq, sup_bot_eq, sup_idem, and_self]⟩

noncomputable def butterflyEx02TToA4OverV : butterflyExT ≃* (ButterflyExA4 ⧸ butterflyExV) :=
  (complementIsoOfWholeProduct butterflyExT butterflyExV
    (by rw [inf_comm, butterflyExA4Meet]) (by rw [sup_comm, butterflyExA4Join])).symm

theorem butterflyEx02QuotientOrders :
    Nat.card (ButterflyExA4 ⧸ butterflyExV) = 3 ∧
    Nat.card (butterflyExT ⧸ (⊥ : Subgroup ButterflyExA4).subgroupOf butterflyExT) = 3 ∧
    Nat.card (ButterflyExA4 ⧸ (⊤ : Subgroup ButterflyExA4)) = 1 ∧
    Nat.card (butterflyExT ⧸ butterflyExT.subgroupOf butterflyExT) = 1 := by
  refine ⟨(Nat.card_congr butterflyEx02TToA4OverV.symm.toEquiv).trans butterflyExTCard, ?_,
    butterflyExQuotientOfTopOrder, ?_⟩
  · rw [butterflyExFiniteQuotientOrder _ _ bot_le, butterflyExTCard, Subgroup.card_bot]
  · rw [Subgroup.subgroupOf_self]
    exact butterflyExQuotientOfTopOrder

theorem butterflyEx02BadA0AndSurvivingDiagram :
    ¬ butterflyExA4Bad.Normal ∧
    butterflyExThree * butterflyExDoubleA4 * butterflyExThree⁻¹ = butterflyExDoubleC4 ∧
    butterflyExDoubleC4 ∉ butterflyExA4Bad ∧
    butterflyExA4Bad ≤ butterflyExV ∧
    (⊤ : Subgroup ButterflyExA4) ⊓ butterflyExV = butterflyExV ∧
    butterflyExA4Bad ⊔ butterflyExV = butterflyExV ∧
    (butterflyExA4Bad ⊓ butterflyExV) ⊔ ⊥ = butterflyExA4Bad ∧
    Nat.card (butterflyExV ⧸ butterflyExA4Bad.subgroupOf butterflyExV) = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have order : orderOf butterflyExDoubleA4 = 2 := orderOf_eq_prime (by decide) (by decide)
  have conjugate : butterflyExThree * butterflyExDoubleA4 * butterflyExThree⁻¹ = butterflyExDoubleC4 := by decide
  have notin : butterflyExDoubleC4 ∉ butterflyExA4Bad := by
    rw [mem_zpowers_iff_mem_range_orderOf, order]
    decide
  have le : butterflyExA4Bad ≤ butterflyExV :=
    zpowers_le_of_mem (by change butterflyExDoubleA ∈ butterflyExVSet; decide)
  refine ⟨fun hn => notin (conjugate ▸ hn.conj_mem _ (mem_zpowers _) butterflyExThree),
    conjugate, notin, le, top_inf_eq _, sup_eq_right.mpr le, ?_, ?_⟩
  · rw [inf_eq_left.mpr le, sup_bot_eq]
  · rw [butterflyExFiniteQuotientOrder _ _ le, butterflyExVCard, Nat.card_zpowers, order]

private abbrev ButterflyExD6 := DihedralGroup 6
private def butterflyExD6r : ButterflyExD6 := DihedralGroup.r 1
private def butterflyExD6s : ButterflyExD6 := DihedralGroup.sr 0
private def butterflyExD6A0Set : Finset ButterflyExD6 := {1, butterflyExD6r ^ 2, butterflyExD6r ^ 4}
private def butterflyExD6BSet : Finset ButterflyExD6 :=
  {1, butterflyExD6r ^ 3, butterflyExD6s, butterflyExD6r ^ 3 * butterflyExD6s}
private def butterflyExD6B0Set (i : Fin 2) : Finset ButterflyExD6 :=
  ![{1, butterflyExD6s}, {1, butterflyExD6r ^ 3}] i
private def butterflyExD6L0Set (i : Fin 2) : Finset ButterflyExD6 :=
  ![{1, butterflyExD6r ^ 2, butterflyExD6r ^ 4, butterflyExD6s,
      butterflyExD6r ^ 2 * butterflyExD6s, butterflyExD6r ^ 4 * butterflyExD6s},
    {1, butterflyExD6r, butterflyExD6r ^ 2, butterflyExD6r ^ 3, butterflyExD6r ^ 4, butterflyExD6r ^ 5}] i

private def butterflyExD6A0 : Subgroup ButterflyExD6 :=
  butterflyExSubgroupFromFinset butterflyExD6A0Set (by decide)
    (by decide : ∀ x ∈ butterflyExD6A0Set, ∀ y ∈ butterflyExD6A0Set, x / y ∈ butterflyExD6A0Set)

private def butterflyExD6B : Subgroup ButterflyExD6 :=
  butterflyExSubgroupFromFinset butterflyExD6BSet (by decide)
    (by decide : ∀ x ∈ butterflyExD6BSet, ∀ y ∈ butterflyExD6BSet, x / y ∈ butterflyExD6BSet)

private def butterflyExD6B0 (i : Fin 2) : Subgroup ButterflyExD6 :=
  butterflyExSubgroupFromFinset (butterflyExD6B0Set i)
    ((by decide : ∀ i, 1 ∈ butterflyExD6B0Set i) i)
    ((by decide : ∀ i, ∀ a ∈ butterflyExD6B0Set i, ∀ b ∈ butterflyExD6B0Set i,
      a / b ∈ butterflyExD6B0Set i) i)

private def butterflyExD6L0 (i : Fin 2) : Subgroup ButterflyExD6 :=
  butterflyExSubgroupFromFinset (butterflyExD6L0Set i)
    ((by decide : ∀ i, 1 ∈ butterflyExD6L0Set i) i)
    ((by decide : ∀ i, ∀ a ∈ butterflyExD6L0Set i, ∀ b ∈ butterflyExD6L0Set i,
      a / b ∈ butterflyExD6L0Set i) i)

private instance : butterflyExD6A0.Normal := by
  let N := normalizer (butterflyExD6A0 : Set ButterflyExD6)
  have rN : butterflyExD6r ∈ N := (mem_set_normalizer_iff.mpr
    (by decide : ∀ x : ButterflyExD6, x ∈ butterflyExD6A0Set ↔
      butterflyExD6r * x * butterflyExD6r⁻¹ ∈ butterflyExD6A0Set))
  have sN : butterflyExD6s ∈ N := (mem_set_normalizer_iff.mpr
    (by decide : ∀ x : ButterflyExD6, x ∈ butterflyExD6A0Set ↔
      butterflyExD6s * x * butterflyExD6s⁻¹ ∈ butterflyExD6A0Set))
  have normalForm : ∀ x : ButterflyExD6, ∃ i : Fin 6,
      x = butterflyExD6r ^ i.val ∨ x = butterflyExD6r ^ i.val * butterflyExD6s := by decide
  apply Subgroup.normalizer_eq_top_iff.mp
  apply top_unique
  intro x _
  obtain ⟨i, rfl | rfl⟩ := normalForm x
  · exact N.pow_mem rN _
  · exact N.mul_mem (N.pow_mem rN _) sN

theorem butterflyEx03ConjugationAndCommutativity :
    butterflyExD6s * butterflyExD6r ^ 2 * butterflyExD6s⁻¹ = butterflyExD6r ^ 4 ∧
    butterflyExD6r ^ 3 ∈ center ButterflyExD6 ∧
    (butterflyExD6r ^ 3 * butterflyExD6s) ^ 2 = 1 ∧
    ∀ x y : butterflyExD6B, x * y = y * x := by
  refine ⟨by decide, mem_center_iff.mpr (by decide : ∀ x : ButterflyExD6,
    x * butterflyExD6r ^ 3 = butterflyExD6r ^ 3 * x), by decide, ?_⟩
  intro x y
  exact Subtype.ext ((by decide : ∀ x ∈ butterflyExD6BSet, ∀ y ∈ butterflyExD6BSet,
    x * y = y * x) x.val x.property y.val y.property)

private instance (i : Fin 2) : ((butterflyExD6B0 i).subgroupOf butterflyExD6B).Normal := by
  constructor
  intro x hx y
  change (y * x * y⁻¹).val ∈ butterflyExD6B0 i
  rw [butterflyEx03ConjugationAndCommutativity.2.2.2 y x, mul_assoc, mul_inv_cancel, mul_one]
  exact hx

private instance (i : Fin 2) : (butterflyExD6L0 i).Normal :=
  ⟨(by decide : ∀ i : Fin 2, ∀ x ∈ butterflyExD6L0Set i, ∀ y : ButterflyExD6,
    y * x * y⁻¹ ∈ butterflyExD6L0Set i) i⟩

private theorem butterflyExD6Included (i : Fin 2) : butterflyExD6B0 i ≤ butterflyExD6B :=
  (by decide : ∀ i : Fin 2, butterflyExD6B0Set i ⊆ butterflyExD6BSet) i

private theorem butterflyExD6Meet : butterflyExD6A0 ⊓ butterflyExD6B = ⊥ := by
  ext x
  change (x ∈ butterflyExD6A0Set ∧ x ∈ butterflyExD6BSet) ↔ x = 1
  exact (by decide : ∀ x : ButterflyExD6, (x ∈ butterflyExD6A0Set ∧ x ∈ butterflyExD6BSet) ↔ x = 1) x

private theorem butterflyExD6ACard : Nat.card butterflyExD6A0 = 3 :=
  (butterflyExCardFromCarrier _ butterflyExD6A0Set rfl).trans (by decide)

private theorem butterflyExD6BCard : Nat.card butterflyExD6B = 4 :=
  (butterflyExCardFromCarrier _ butterflyExD6BSet rfl).trans (by decide)

private theorem butterflyExD6Join : butterflyExD6A0 ⊔ butterflyExD6B = ⊤ := by
  apply (Subgroup.card_eq_iff_eq_top _).mp
  rw [butterflyExJoinOrder, butterflyExD6Meet, Subgroup.card_bot, butterflyExD6ACard,
    butterflyExD6BCard, DihedralGroup.nat_card]

private theorem butterflyExD6SmallJoin (i : Fin 2) : butterflyExD6A0 ⊔ butterflyExD6B0 i = butterflyExD6L0 i := by
  apply SetLike.coe_injective
  rw [sup_comm, normalProductByProjectionIsJoin]
  change (↑(butterflyExD6B0Set i) : Set ButterflyExD6) * ↑butterflyExD6A0Set = ↑(butterflyExD6L0Set i)
  rw [← Finset.coe_mul]
  exact congrArg (fun S : Finset ButterflyExD6 => (S : Set ButterflyExD6))
    ((by decide : ∀ i : Fin 2, butterflyExD6B0Set i * butterflyExD6A0Set = butterflyExD6L0Set i) i)

theorem butterflyEx03SixSubgroups (i : Fin 2) :
    let A := (⊤ : Subgroup ButterflyExD6)
    let A₀ := butterflyExD6A0
    let B := butterflyExD6B
    let B₀ := butterflyExD6B0 i
    A ⊓ B = B ∧ (A₀ ⊓ B) ⊔ (A ⊓ B₀) = B₀ ∧ A₀ ⊔ (A ⊓ B) = A ∧
    A₀ ⊔ (A ⊓ B₀) = butterflyExD6L0 i ∧ B₀ ⊔ (A ⊓ B) = B ∧ B₀ ⊔ (A₀ ⊓ B) = B₀ := by
  dsimp only
  rw [top_inf_eq, butterflyExD6Meet, top_inf_eq, bot_sup_eq, butterflyExD6Join,
    butterflyExD6SmallJoin, sup_eq_right.mpr (butterflyExD6Included i), sup_bot_eq]
  repeat' constructor

private def butterflyExD6Projection (i : Fin 2) : butterflyExD6B →* ButterflyExD6 ⧸ butterflyExD6L0 i :=
  (QuotientGroup.mk' _).comp butterflyExD6B.subtype

private theorem butterflyExD6ProjectionKernel (i : Fin 2) :
    (butterflyExD6Projection i).ker = (butterflyExD6B0 i).subgroupOf butterflyExD6B := by
  ext b
  change (b.val : ButterflyExD6 ⧸ butterflyExD6L0 i) = 1 ↔ b.val ∈ butterflyExD6B0Set i
  rw [QuotientGroup.eq_one_iff]
  exact (by decide : ∀ i : Fin 2, ∀ x ∈ butterflyExD6BSet,
    x ∈ butterflyExD6L0Set i ↔ x ∈ butterflyExD6B0Set i) i b.val b.property

private theorem butterflyExD6ProjectionSurj (i : Fin 2) : Function.Surjective (butterflyExD6Projection i) := by
  intro q
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (butterflyExD6L0 i) q
  have table : ∀ i : Fin 2, ∀ x : ButterflyExD6,
      ∃ b ∈ butterflyExD6BSet, b⁻¹ * x ∈ butterflyExD6L0Set i := by decide
  obtain ⟨b, hb, approx⟩ := table i x
  exact ⟨⟨b, hb⟩, QuotientGroup.eq.mpr approx⟩

noncomputable def butterflyEx03BodyToWing (i : Fin 2) :
    butterflyExD6B ⧸ (butterflyExD6B0 i).subgroupOf butterflyExD6B ≃*
      ButterflyExD6 ⧸ butterflyExD6L0 i :=
  (QuotientGroup.quotientMulEquivOfEq (butterflyExD6ProjectionKernel i).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ (butterflyExD6ProjectionSurj i))

theorem butterflyEx03RepresentativeMaps :
    let a : butterflyExD6B := ⟨butterflyExD6r ^ 3, by change butterflyExD6r ^ 3 ∈ butterflyExD6BSet; decide⟩
    let b : butterflyExD6B := ⟨butterflyExD6s, by change butterflyExD6s ∈ butterflyExD6BSet; decide⟩
    butterflyEx03BodyToWing 0 1 = 1 ∧
    butterflyEx03BodyToWing 0 (a : butterflyExD6B ⧸ (butterflyExD6B0 0).subgroupOf butterflyExD6B) =
      (butterflyExD6r : ButterflyExD6 ⧸ butterflyExD6L0 0) ∧
    (butterflyExD6r : ButterflyExD6 ⧸ butterflyExD6L0 0) ≠ 1 ∧
    butterflyEx03BodyToWing 1 (b : butterflyExD6B ⧸ (butterflyExD6B0 1).subgroupOf butterflyExD6B) =
      (butterflyExD6s : ButterflyExD6 ⧸ butterflyExD6L0 1) := by
  dsimp only
  refine ⟨map_one _, ?_, ?_, rfl⟩
  · change ((butterflyExD6r ^ 3 : ButterflyExD6) : ButterflyExD6 ⧸ butterflyExD6L0 0) = _
    exact QuotientGroup.eq.mpr (by change (butterflyExD6r ^ 3)⁻¹ * butterflyExD6r ∈ butterflyExD6L0Set 0; decide)
  · intro eq
    exact (by decide : butterflyExD6r ∉ butterflyExD6L0Set 0) ((QuotientGroup.eq_one_iff _).mp eq)

theorem butterflyEx03BothOrders (i : Fin 2) :
    Nat.card (butterflyExD6B ⧸ (butterflyExD6B0 i).subgroupOf butterflyExD6B) = 2 ∧
      Nat.card (ButterflyExD6 ⧸ butterflyExD6L0 i) = 2 := by
  have size := (butterflyExCardFromCarrier (butterflyExD6B0 i) (butterflyExD6B0Set i) rfl).trans
    ((by decide : ∀ i : Fin 2, (butterflyExD6B0Set i).card = 2) i)
  have body : Nat.card (butterflyExD6B ⧸ (butterflyExD6B0 i).subgroupOf butterflyExD6B) = 2 := by
    rw [butterflyExFiniteQuotientOrder _ _ (butterflyExD6Included i), butterflyExD6BCard, size]
  exact ⟨body, (Nat.card_congr (butterflyEx03BodyToWing i).symm.toEquiv).trans body⟩

theorem butterflyEx03NamedNonidentityCosets :
    (butterflyExD6B0Set 0).image ((butterflyExD6r ^ 3) * ·) =
      {butterflyExD6r ^ 3, butterflyExD6r ^ 3 * butterflyExD6s} ∧
    (butterflyExD6B0Set 1).image (butterflyExD6s * ·) =
      {butterflyExD6s, butterflyExD6r ^ 3 * butterflyExD6s} ∧
    (butterflyExD6L0Set 1).image (butterflyExD6s * ·) =
      (Finset.range 6).image (fun i => butterflyExD6r ^ i * butterflyExD6s) :=
  ⟨by decide, by decide, by decide⟩

end ButterflyExercises02And03
section ButterflyExercises05And06

open Subgroup
open Arche.Lessons.Homomorphisms.SecondIsomorphism
open scoped Pointwise

variable {G : Type*} [Group G]

private abbrev butterflyExC (A B : Subgroup G) := A ⊓ B
private abbrev butterflyExU (A₀ B : Subgroup G) := A₀ ⊓ B
private abbrev butterflyExW (A B₀ : Subgroup G) := A ⊓ B₀
private abbrev butterflyExK (A A₀ B B₀ : Subgroup G) := butterflyExU A₀ B ⊔ butterflyExW A B₀

private theorem butterflyExUEqualsLeftOverlap (A A₀ B : Subgroup G) (a : A₀ ≤ A) :
    A₀ ⊓ (A ⊓ B) = A₀ ⊓ B := by rw [← inf_assoc, inf_eq_left.mpr a]

private theorem butterflyExWEqualsRightOverlap (A B B₀ : Subgroup G) (b : B₀ ≤ B) :
    B₀ ⊓ (A ⊓ B) = A ⊓ B₀ := by
  calc
    B₀ ⊓ (A ⊓ B) = (B₀ ⊓ B) ⊓ A := by ac_rfl
    _ = A ⊓ B₀ := by rw [inf_eq_left.mpr b, inf_comm]

private theorem butterflyExWNInC (A B B₀ : Subgroup G) (b : B₀ ≤ B)
    [(B₀.subgroupOf B).Normal] : A ⊓ B ≤ normalizer (A ⊓ B₀ : Subgroup G) := by
  have hn : A ⊓ B ≤ normalizer (B₀ : Set G) := inf_le_right.trans (Subgroup.le_normalizer_of_normal_subgroupOf b)
  rw [← butterflyExWEqualsRightOverlap A B B₀ b]
  exact (Subgroup.normal_subgroupOf_iff_le_normalizer inf_le_right).mp
    (overlapNormalByConjugation B₀ (A ⊓ B) hn)

private theorem butterflyExKInC (A A₀ B B₀ : Subgroup G) (a : A₀ ≤ A) (b : B₀ ≤ B) :
    butterflyExK A A₀ B B₀ ≤ A ⊓ B :=
  sup_le (inf_le_inf_right B a) (inf_le_inf_left A b)

private theorem butterflyExBodyNormal (A A₀ B B₀ : Subgroup G) (a : A₀ ≤ A) (b : B₀ ≤ B)
    [(A₀.subgroupOf A).Normal] [(B₀.subgroupOf B).Normal] :
    ((butterflyExK A A₀ B B₀).subgroupOf (A ⊓ B)).Normal := by
  have h : A ⊓ B ≤ normalizer (A₀ : Set G) :=
    inf_le_left.trans (Subgroup.le_normalizer_of_normal_subgroupOf a)
  have f := butterflyBodyNormalByConjugation A₀ (A ⊓ B) (A ⊓ B₀) h
    (inf_le_inf_left _ b) (butterflyExWNInC A B B₀ b)
  change (((A₀ ⊓ (A ⊓ B)) ⊔ (A ⊓ B₀) : Subgroup G).subgroupOf (A ⊓ B)).Normal at f
  rwa [butterflyExUEqualsLeftOverlap A A₀ B a] at f

private theorem butterflyExQuotientTrivialIffEq {C K : Subgroup G} [(K.subgroupOf C).Normal] (inc : K ≤ C) :
    Subsingleton (C ⧸ K.subgroupOf C) ↔ C = K := by
  constructor
  · intro trivial
    apply le_antisymm ?_ inc
    intro x h
    have eq : ((⟨x, h⟩ : C) : C ⧸ K.subgroupOf C) = 1 := Subsingleton.elim _ _
    exact (QuotientGroup.eq_one_iff (⟨x, h⟩ : C)).mp eq
  · rintro rfl
    constructor
    intro x y
    refine Quotient.inductionOn₂ x y fun u v => QuotientGroup.eq.mpr ?_
    exact (u⁻¹ * v).property

private theorem butterflyExSubsingletonTransport {X Y : Type*} (e : X ≃ Y) :
    Subsingleton Y ↔ Subsingleton X :=
  ⟨fun h => ⟨fun a b => e.injective (h.elim (e a) (e b))⟩,
    fun h => ⟨fun a b => e.symm.injective (h.elim (e.symm a) (e.symm b))⟩⟩

theorem butterflyEx05WingAndBodyTriviality (A A₀ B B₀ : Subgroup G)
    (a : A₀ ≤ A) (b : B₀ ≤ B) [(A₀.subgroupOf A).Normal] [(B₀.subgroupOf B).Normal] :
    let C := A ⊓ B
    let K := butterflyExK A A₀ B B₀
    let L := A₀ ⊔ C
    let L₀ := A₀ ⊔ (A ⊓ B₀)
    let R := B₀ ⊔ C
    let R₀ := B₀ ⊔ (A₀ ⊓ B)
    (Subsingleton (L ⧸ L₀.subgroupOf L) ↔ C = K) ∧
      (Subsingleton (R ⧸ R₀.subgroupOf R) ↔ C = K) := by
  dsimp only
  let C := A ⊓ B
  let V := A ⊓ B₀
  let U := A₀ ⊓ B
  let K := butterflyExK A A₀ B B₀
  have hA : C ≤ normalizer (A₀ : Set G) := inf_le_left.trans (Subgroup.le_normalizer_of_normal_subgroupOf a)
  have hB : C ≤ normalizer (B₀ : Set G) := inf_le_right.trans (Subgroup.le_normalizer_of_normal_subgroupOf b)
  have hv : V ≤ C := inf_le_inf_left _ b
  have hu : U ≤ C := inf_le_inf_right _ a
  have vn : C ≤ normalizer (V : Set G) := butterflyExWNInC A B B₀ b
  have un : C ≤ normalizer (U : Set G) := by
    have h := (Subgroup.normal_subgroupOf_iff_le_normalizer
      (inf_le_right : A₀ ⊓ C ≤ C)).mp (overlapNormalByConjugation A₀ C hA)
    rwa [butterflyExUEqualsLeftOverlap A A₀ B a] at h
  have normL := butterflyWingNormalByConjugation A₀ C V hA hv vn
  have normR := butterflyWingNormalByConjugation B₀ C U hB hu un
  have normK := butterflyExBodyNormal A A₀ B B₀ a b
  have meetL : C ⊓ wingBottom A₀ V = K := (bodyMeetsWingByChasing A₀ C V hA hv).trans (by
    change (A₀ ⊓ (A ⊓ B)) ⊔ V = U ⊔ V
    rw [butterflyExUEqualsLeftOverlap A A₀ B a])
  have meetR : C ⊓ wingBottom B₀ U = K := (bodyMeetsWingByChasing B₀ C U hB hu).trans (by
    change (B₀ ⊓ (A ⊓ B)) ⊔ U = U ⊔ V
    rw [butterflyExWEqualsRightOverlap A B B₀ b, sup_comm])
  let eL := butterflyBodyToWingByRepresentatives C (wingTop A₀ C) (wingBottom A₀ V) K le_sup_right
    (wingProductByMoving A₀ C V hA hv) meetL
  let eR := butterflyBodyToWingByRepresentatives C (wingTop B₀ C) (wingBottom B₀ U) K le_sup_right
    (wingProductByMoving B₀ C U hB hu) meetR
  have exactBody : Subsingleton (C ⧸ K.subgroupOf C) ↔ C = K :=
    butterflyExQuotientTrivialIffEq (butterflyExKInC A A₀ B B₀ a b)
  exact ⟨(butterflyExSubsingletonTransport eL.toEquiv).trans exactBody,
    (butterflyExSubsingletonTransport eR.toEquiv).trans exactBody⟩

theorem butterflyEx05BothTrivialOfOverlapInA0 (A A₀ B B₀ : Subgroup G)
    (a : A₀ ≤ A) (b : B₀ ≤ B) [(A₀.subgroupOf A).Normal] [(B₀.subgroupOf B).Normal]
    (h : A ⊓ B ≤ A₀) :
    let C := A ⊓ B
    Subsingleton ((A₀ ⊔ C : Subgroup G) ⧸ (A₀ ⊔ (A ⊓ B₀) : Subgroup G).subgroupOf (A₀ ⊔ C)) ∧
    Subsingleton ((B₀ ⊔ C : Subgroup G) ⧸ (B₀ ⊔ (A₀ ⊓ B) : Subgroup G).subgroupOf (B₀ ⊔ C)) := by
  have equal : A ⊓ B = butterflyExK A A₀ B B₀ := le_antisymm
    ((le_inf h inf_le_right).trans le_sup_left) (butterflyExKInC A A₀ B B₀ a b)
  obtain ⟨left, right⟩ := butterflyEx05WingAndBodyTriviality A A₀ B B₀ a b
  exact ⟨left.mpr equal, right.mpr equal⟩

theorem butterflyEx05LeftTrivialIffRightTrivial (A A₀ B B₀ : Subgroup G)
    (a : A₀ ≤ A) (b : B₀ ≤ B) [(A₀.subgroupOf A).Normal] [(B₀.subgroupOf B).Normal] :
    let C := A ⊓ B
    Subsingleton ((A₀ ⊔ C : Subgroup G) ⧸ (A₀ ⊔ (A ⊓ B₀) : Subgroup G).subgroupOf (A₀ ⊔ C)) ↔
    Subsingleton ((B₀ ⊔ C : Subgroup G) ⧸ (B₀ ⊔ (A₀ ⊓ B) : Subgroup G).subgroupOf (B₀ ⊔ C)) :=
  (butterflyEx05WingAndBodyTriviality A A₀ B B₀ a b).1.trans
    (butterflyEx05WingAndBodyTriviality A A₀ B B₀ a b).2.symm

private abbrev ButterflyExKlein := Multiplicative (ZMod 2 × ZMod 2)
private def butterflyExKleinA : ButterflyExKlein := Multiplicative.ofAdd (1, 0)
private def butterflyExKleinB : ButterflyExKlein := Multiplicative.ofAdd (0, 1)
private abbrev butterflyExKleinU := zpowers butterflyExKleinA
private abbrev butterflyExKleinV := zpowers butterflyExKleinB

theorem butterflyEx06KleinCollapse :
    butterflyExKleinU ⊔ butterflyExKleinV = ⊤ ∧ (¬ (⊤ : Subgroup ButterflyExKlein) ≤ butterflyExKleinU) ∧
    (¬ (⊤ : Subgroup ButterflyExKlein) ≤ butterflyExKleinV) := by
  have table : ∀ x : ButterflyExKlein, ∃ i j : Fin 2, butterflyExKleinA ^ i.val * butterflyExKleinB ^ j.val = x := by decide
  have aSquare : butterflyExKleinA ^ 2 = 1 := by decide
  have bSquare : butterflyExKleinB ^ 2 = 1 := by decide
  have aNonid : butterflyExKleinA ≠ 1 := by decide
  have bNonid : butterflyExKleinB ≠ 1 := by decide
  have bExcluded : butterflyExKleinB ∉ (Finset.range 2).image (butterflyExKleinA ^ ·) := by decide
  have aExcluded : butterflyExKleinA ∉ (Finset.range 2).image (butterflyExKleinB ^ ·) := by decide
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have aOrd : orderOf butterflyExKleinA = 2 := orderOf_eq_prime aSquare aNonid
  have bOrd : orderOf butterflyExKleinB = 2 := orderOf_eq_prime bSquare bNonid
  refine ⟨?_, ?_, ?_⟩
  · apply top_unique
    intro x _
    obtain ⟨i, j, rfl⟩ := table x
    exact mul_mem_sup (npow_mem_zpowers _ _) (npow_mem_zpowers _ _)
  · intro le
    have bU := le (Subgroup.mem_top butterflyExKleinB)
    rw [mem_zpowers_iff_mem_range_orderOf, aOrd] at bU
    exact bExcluded bU
  · intro le
    have aV := le (Subgroup.mem_top butterflyExKleinA)
    rw [mem_zpowers_iff_mem_range_orderOf, bOrd] at aV
    exact aExcluded aV

theorem butterflyEx06BothKleinWingsTrivial :
    let A : Subgroup ButterflyExKlein := ⊤
    let L := butterflyExKleinU ⊔ (A ⊓ A)
    let D := butterflyExKleinU ⊔ (A ⊓ butterflyExKleinV)
    let R := butterflyExKleinV ⊔ (A ⊓ A)
    let E := butterflyExKleinV ⊔ (butterflyExKleinU ⊓ A)
    L = D ∧ R = E := by
  dsimp only
  rw [top_inf_eq, top_inf_eq, inf_top_eq, sup_top_eq, sup_top_eq,
    butterflyEx06KleinCollapse.1, sup_comm butterflyExKleinV butterflyExKleinU,
    butterflyEx06KleinCollapse.1]
  exact ⟨rfl, rfl⟩

theorem butterflyEx06AllTwelveNormal
    (A A₀ B B₀ : Subgroup G) [A.Normal] [A₀.Normal] [B.Normal] [B₀.Normal] :
    A.Normal ∧ A₀.Normal ∧ B.Normal ∧ B₀.Normal ∧
    (A ⊓ B : Subgroup G).Normal ∧ (A₀ ⊓ B : Subgroup G).Normal ∧ (A ⊓ B₀ : Subgroup G).Normal ∧
    ((A₀ ⊓ B) ⊔ (A ⊓ B₀) : Subgroup G).Normal ∧
    (A₀ ⊔ (A ⊓ B) : Subgroup G).Normal ∧ (A₀ ⊔ (A ⊓ B₀) : Subgroup G).Normal ∧
    (B₀ ⊔ (A ⊓ B) : Subgroup G).Normal ∧ (B₀ ⊔ (A₀ ⊓ B) : Subgroup G).Normal :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩

private abbrev ButterflyExS3 := Equiv.Perm (Fin 3)
private def butterflyExS3t12 : ButterflyExS3 := Equiv.swap 0 1
private def butterflyExS3t13 : ButterflyExS3 := Equiv.swap 0 2
private def butterflyExS3t23 : ButterflyExS3 := Equiv.swap 1 2
private abbrev butterflyExS3A := zpowers butterflyExS3t12

theorem butterflyEx06S3NonNormalWingBottom :
    (⊥ : Subgroup ButterflyExS3).Normal ∧ (⊤ : Subgroup ButterflyExS3).Normal ∧
    ((⊥ : Subgroup ButterflyExS3) ⊔ (butterflyExS3A ⊓ ⊤)) = butterflyExS3A ∧
    ¬ ((⊥ : Subgroup ButterflyExS3) ⊔ (butterflyExS3A ⊓ ⊤)).Normal := by
  have eq : ((⊥ : Subgroup ButterflyExS3) ⊔ (butterflyExS3A ⊓ ⊤)) = butterflyExS3A := by simp
  refine ⟨inferInstance, inferInstance, eq, ?_⟩
  rw [eq]
  intro hn
  have conjugate : butterflyExS3t13 * butterflyExS3t12 * butterflyExS3t13⁻¹ = butterflyExS3t23 := by decide
  have m := conjugate ▸ hn.conj_mem _ (mem_zpowers butterflyExS3t12) butterflyExS3t13
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have ord : orderOf butterflyExS3t12 = 2 := orderOf_eq_prime (by decide) (by decide)
  rw [mem_zpowers_iff_mem_range_orderOf, ord] at m
  exact (by decide : butterflyExS3t23 ∉ (Finset.range 2).image (butterflyExS3t12 ^ ·)) m

end ButterflyExercises05And06
section ButterflyExercises07And08And05Witness

open Subgroup
open Arche.Lessons.Homomorphisms.SecondIsomorphism
open scoped Pointwise

private def butterflyExSquareR : ButterflyExS4 := Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3
private def butterflyExSquareS : ButterflyExS4 := Equiv.swap 0 2
private def butterflyExSquareR' : ButterflyExS4 := Equiv.swap 0 1 * Equiv.swap 1 3 * Equiv.swap 3 2
private def butterflyExSquareS' : ButterflyExS4 := Equiv.swap 0 3
private def butterflyExPSet : Finset ButterflyExS4 :=
  ((Finset.range 4).image (butterflyExSquareR ^ ·)) ∪
    (Finset.range 4).image (fun j => butterflyExSquareR ^ j * butterflyExSquareS)
private def butterflyExQSet : Finset ButterflyExS4 :=
  ((Finset.range 4).image (butterflyExSquareR' ^ ·)) ∪
    (Finset.range 4).image (fun j => butterflyExSquareR' ^ j * butterflyExSquareS')
private def butterflyExP : Subgroup ButterflyExS4 :=
  butterflyExSubgroupFromFinset butterflyExPSet (by decide)
    (by decide : ∀ a ∈ butterflyExPSet, ∀ b ∈ butterflyExPSet, a / b ∈ butterflyExPSet)
private def butterflyExQ : Subgroup ButterflyExS4 :=
  butterflyExSubgroupFromFinset butterflyExQSet (by decide)
    (by decide : ∀ a ∈ butterflyExQSet, ∀ b ∈ butterflyExQSet, a / b ∈ butterflyExQSet)

private def butterflyExFixSet (i : Fin 4) : Finset ButterflyExS4 :=
  Finset.univ.filter fun p => p i = i

private def butterflyExFix (i : Fin 4) : Subgroup ButterflyExS4 :=
  butterflyExSubgroupFromFinset (butterflyExFixSet i)
    ((by decide : ∀ i, 1 ∈ butterflyExFixSet i) i)
    ((by decide : ∀ i, ∀ a ∈ butterflyExFixSet i, ∀ b ∈ butterflyExFixSet i,
      a / b ∈ butterflyExFixSet i) i)

private def butterflyExS4C3Set : Finset ButterflyExS4 :=
  {1, butterflyExThree.val, butterflyExThree.val⁻¹}
private def butterflyExS4C3 : Subgroup ButterflyExS4 :=
  butterflyExSubgroupFromFinset butterflyExS4C3Set (by decide)
    (by decide : ∀ a ∈ butterflyExS4C3Set, ∀ b ∈ butterflyExS4C3Set, a / b ∈ butterflyExS4C3Set)

theorem butterflyEx05S4WingTopsHaveDifferentOrders :
    let A := butterflyExP
    let B := butterflyExFix 3
    let A₀ := butterflyExVS4
    let B₀ := butterflyExS4C3
    let C := A ⊓ B
    A₀ ≤ A ∧ B₀ ≤ B ∧ (A₀.subgroupOf A).Normal ∧ (B₀.subgroupOf B).Normal ∧
    A₀ ⊔ C = A ∧ B₀ ⊔ C = B ∧
    Nat.card (A₀ ⊔ C : Subgroup ButterflyExS4) = 8 ∧
    Nat.card (B₀ ⊔ C : Subgroup ButterflyExS4) = 6 ∧
    ¬ Nonempty ((A₀ ⊔ C : Subgroup ButterflyExS4) ≃* (B₀ ⊔ C : Subgroup ButterflyExS4)) := by
  dsimp only
  have a : butterflyExVS4 ≤ butterflyExP := (by decide : butterflyExVSet ⊆ butterflyExPSet)
  have b : butterflyExS4C3 ≤ butterflyExFix 3 := (by decide : butterflyExS4C3Set ⊆ butterflyExFixSet 3)
  have na : (butterflyExVS4.subgroupOf butterflyExP).Normal := by
    have ns : butterflyExVS4.Normal := ⟨(by decide : ∀ x ∈ butterflyExVSet, ∀ y : ButterflyExS4,
      y * x * y⁻¹ ∈ butterflyExVSet)⟩
    exact ns.comap _
  have nb : (butterflyExS4C3.subgroupOf (butterflyExFix 3)).Normal := by
    exact ⟨fun x hx y => (by decide : ∀ x ∈ butterflyExS4C3Set, ∀ y ∈ butterflyExFixSet 3,
      y * x * y⁻¹ ∈ butterflyExS4C3Set) x.val hx y.val y.property⟩
  let C := butterflyExP ⊓ butterflyExFix 3
  have cA : C ≤ normalizer (butterflyExVS4 : Set ButterflyExS4) :=
    inf_le_left.trans (Subgroup.le_normalizer_of_normal_subgroupOf a)
  have cB : C ≤ normalizer (butterflyExS4C3 : Set ButterflyExS4) :=
    inf_le_right.trans (Subgroup.le_normalizer_of_normal_subgroupOf b)
  have both : (C : Set ButterflyExS4) = (({1, Equiv.swap 0 2} : Finset ButterflyExS4) : Set ButterflyExS4) := by
    ext x
    change (x ∈ butterflyExPSet ∧ x ∈ butterflyExFixSet 3) ↔ x ∈ ({1, Equiv.swap 0 2} : Finset ButterflyExS4)
    exact (by decide : ∀ x : ButterflyExS4, (x ∈ butterflyExPSet ∧ x ∈ butterflyExFixSet 3) ↔
      x ∈ ({1, Equiv.swap 0 2} : Finset ButterflyExS4)) x
  have l : butterflyExVS4 ⊔ C = butterflyExP := by
    apply SetLike.coe_injective
    rw [(wingTopAndBottomAreProducts butterflyExVS4 C C cA le_rfl).1, both]
    change (↑butterflyExVSet : Set ButterflyExS4) * ↑({1, Equiv.swap 0 2} : Finset ButterflyExS4) = ↑butterflyExPSet
    rw [← Finset.coe_mul]
    exact congrArg (fun S : Finset ButterflyExS4 => (S : Set ButterflyExS4)) (by decide)
  have r : butterflyExS4C3 ⊔ C = butterflyExFix 3 := by
    apply SetLike.coe_injective
    rw [(wingTopAndBottomAreProducts butterflyExS4C3 C C cB le_rfl).1, both]
    change (↑butterflyExS4C3Set : Set ButterflyExS4) * ↑({1, Equiv.swap 0 2} : Finset ButterflyExS4) =
      ↑(butterflyExFixSet 3)
    rw [← Finset.coe_mul]
    exact congrArg (fun S : Finset ButterflyExS4 => (S : Set ButterflyExS4)) (by decide)
  have eight : Nat.card (butterflyExVS4 ⊔ C : Subgroup ButterflyExS4) = 8 :=
    (congrArg (fun H : Subgroup ButterflyExS4 => Nat.card H) l).trans
      ((butterflyExCardFromCarrier _ butterflyExPSet rfl).trans (by decide))
  have six : Nat.card (butterflyExS4C3 ⊔ C : Subgroup ButterflyExS4) = 6 :=
    (congrArg (fun H : Subgroup ButterflyExS4 => Nat.card H) r).trans
      ((butterflyExCardFromCarrier _ (butterflyExFixSet 3) rfl).trans (by decide))
  refine ⟨a, b, na, nb, l, r, eight, six, ?_⟩
  rintro ⟨e⟩
  have equality := Nat.card_congr e.toEquiv
  rw [eight, six] at equality
  contradiction

theorem butterflyEx07S4BodyNormalInNeither :
    let A := butterflyExFix 1
    let B := butterflyExFix 3
    let K := butterflyExK A A B B
    Nat.card A = 6 ∧ Nat.card B = 6 ∧ (A.subgroupOf A).Normal ∧ (B.subgroupOf B).Normal ∧
    (K : Set ButterflyExS4) = {1, Equiv.swap 0 2} ∧
    ¬ (K.subgroupOf A).Normal ∧ ¬ (K.subgroupOf B).Normal := by
  dsimp only
  let A := butterflyExFix 1
  let B := butterflyExFix 3
  let K := butterflyExK A A B B
  have eq : K = A ⊓ B := sup_idem _
  have carrier : (K : Set ButterflyExS4) = {1, Equiv.swap 0 2} := by
    rw [eq]
    ext x
    change (x ∈ butterflyExFixSet 1 ∧ x ∈ butterflyExFixSet 3) ↔ x = 1 ∨ x = Equiv.swap 0 2
    exact (by decide : ∀ x : ButterflyExS4, (x ∈ butterflyExFixSet 1 ∧ x ∈ butterflyExFixSet 3) ↔
      x = 1 ∨ x = Equiv.swap 0 2) x
  have cA : Nat.card A = 6 := (butterflyExCardFromCarrier _ (butterflyExFixSet 1) rfl).trans (by decide)
  have cB : Nat.card B = 6 := (butterflyExCardFromCarrier _ (butterflyExFixSet 3) rfl).trans (by decide)
  have normA : (A.subgroupOf A).Normal := by rw [Subgroup.subgroupOf_self]; infer_instance
  have normB : (B.subgroupOf B).Normal := by rw [Subgroup.subgroupOf_self]; infer_instance
  refine ⟨cA, cB, normA, normB, carrier, ?_, ?_⟩
  · intro hn
    let x : A := ⟨Equiv.swap 0 2, (by decide : Equiv.swap (0 : Fin 4) 2 ∈ butterflyExFixSet 1)⟩
    let g : A := ⟨Equiv.swap 0 3, (by decide : Equiv.swap (0 : Fin 4) 3 ∈ butterflyExFixSet 1)⟩
    have inK : x ∈ K.subgroupOf A := by
      change x.val ∈ (K : Set ButterflyExS4)
      rw [carrier]
      exact Or.inr rfl
    have m : g.val * x.val * g.val⁻¹ ∈ (K : Set ButterflyExS4) := hn.conj_mem x inK g
    have conj : g.val * x.val * g.val⁻¹ = Equiv.swap 2 3 := by decide
    rw [carrier, conj] at m
    exact (by decide : Equiv.swap (2 : Fin 4) 3 ≠ 1) (m.elim id
      (fun p => False.elim ((by decide : Equiv.swap (2 : Fin 4) 3 ≠ Equiv.swap 0 2) p)))
  · intro hn
    let x : B := ⟨Equiv.swap 0 2, (by decide : Equiv.swap (0 : Fin 4) 2 ∈ butterflyExFixSet 3)⟩
    let g : B := ⟨Equiv.swap 0 1, (by decide : Equiv.swap (0 : Fin 4) 1 ∈ butterflyExFixSet 3)⟩
    have inK : x ∈ K.subgroupOf B := by
      change x.val ∈ (K : Set ButterflyExS4)
      rw [carrier]
      exact Or.inr rfl
    have m : g.val * x.val * g.val⁻¹ ∈ (K : Set ButterflyExS4) := hn.conj_mem x inK g
    have conj : g.val * x.val * g.val⁻¹ = Equiv.swap 1 2 := by decide
    rw [carrier, conj] at m
    exact (by decide : Equiv.swap (1 : Fin 4) 2 ≠ 1) (m.elim id
      (fun p => False.elim ((by decide : Equiv.swap (1 : Fin 4) 2 ≠ Equiv.swap 0 2) p)))

private theorem butterflyEx07SmallGroupCommutes (G : Type*) [Group G] [Finite G]
    (small : Nat.card G ≤ 4) : IsMulCommutative G := by
  have pos : 0 < Nat.card G := Nat.card_pos
  have counts : Nat.card G = 1 ∨ Nat.card G = 2 ∨ Nat.card G = 3 ∨ Nat.card G = 4 := by omega
  rcases counts with one | two | three | four
  · have : Subsingleton G := (Nat.card_eq_one_iff_unique.mp one).1
    exact ⟨⟨fun _ _ => Subsingleton.elim _ _⟩⟩
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have : IsCyclic G := isCyclic_of_prime_card two
    exact IsCyclic.isMulCommutative
  · have : Fact (Nat.Prime 3) := ⟨by decide⟩
    have : IsCyclic G := isCyclic_of_prime_card three
    exact IsCyclic.isMulCommutative
  · by_cases order : ∃ x : G, orderOf x = 4
    · obtain ⟨x, hx⟩ := order
      have : IsCyclic G := isCyclic_of_orderOf_eq_card x (hx.trans four.symm)
      exact IsCyclic.isMulCommutative
    · have squares (x : G) : x ^ 2 = 1 := by
        have dvd := _root_.orderOf_dvd_natCard x
        rw [four] at dvd
        apply orderOf_dvd_iff_pow_eq_one.mp
        exact (by decide : ∀ i : Fin 5, i.val ∣ 4 → i.val ≠ 4 → i.val ∣ 2)
          ⟨orderOf x, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) dvd)⟩ dvd (fun hx => order ⟨x, hx⟩)
      have inv (x : G) : x⁻¹ = x := inv_eq_of_mul_eq_one_left (by rw [← pow_two]; exact squares x)
      exact ⟨⟨fun a b => by calc
        a*b = (a*b)⁻¹ := (inv (a*b)).symm
        _ = b*a := by rw [mul_inv_rev, inv b, inv a]⟩⟩

private theorem butterflyEx07NormalInAbelian {G : Type*} [Group G] (H : Subgroup G)
    (abelian : IsMulCommutative G) : H.Normal :=
  ⟨fun x hx g => by rwa [abelian.is_comm.comm g x, mul_assoc, mul_inv_cancel, mul_one]⟩

theorem butterflyEx07NoSmallerWitness {G : Type*} [Group G] [Finite G] (size : Nat.card G = 6 ∨ Nat.card G = 8)
    (A A₀ B B₀ : Subgroup G) (a : A₀ ≤ A) (b : B₀ ≤ B)
    [(A₀.subgroupOf A).Normal] [(B₀.subgroupOf B).Normal] :
    let K := butterflyExK A A₀ B B₀
    (K.subgroupOf A).Normal ∨ (K.subgroupOf B).Normal := by
  dsimp only
  by_cases same : A = B
  · left
    have normal := butterflyExBodyNormal A A₀ B B₀ a b
    subst B
    rwa [inf_idem] at normal
  have sizeBound (H : Subgroup G) (proper : H ≠ ⊤) : Nat.card H ≤ 4 := by
    have dvd := H.card_subgroup_dvd_card
    have small : Nat.card H < Nat.card G := by
      have strict : H < ⊤ := lt_of_le_of_ne le_top proper
      simpa only [Subgroup.card_top] using Subgroup.card_lt_of_lt strict
    have gSmall : Nat.card G < 9 := by rcases size with h | h <;> rw [h] <;> decide
    have b : Nat.card H < 9 := small.trans gSmall
    exact (by decide : ∀ i : Fin 9, ∀ j : Fin 9,
      (j.val = 6 ∨ j.val = 8) → i.val ∣ j.val → i.val < j.val → i.val ≤ 4)
      ⟨_, b⟩ ⟨_, gSmall⟩ size dvd small
  by_cases topA : A = ⊤
  · right
    have properB : B ≠ ⊤ := fun e => same (topA.trans e.symm)
    exact butterflyEx07NormalInAbelian _ (butterflyEx07SmallGroupCommutes B (sizeBound B properB))
  · left
    exact butterflyEx07NormalInAbelian _ (butterflyEx07SmallGroupCommutes A (sizeBound A topA))

/-- Exercise 8 reproduces the order R, T, P, S, Q and places the recovered factor in B. -/
theorem butterflyEx08Chase {G : Type*} [Group G] (A A₀ B B₀ : Subgroup G) (b : B₀ ≤ B) :
    (↑(A ⊓ B : Subgroup G) : Set G) ∩ ((A₀ : Set G) * ↑(A ⊓ B₀ : Subgroup G)) ⊆
      (↑(A₀ ⊓ B : Subgroup G) : Set G) * ↑(A ⊓ B₀ : Subgroup G) := by
  rintro x ⟨⟨_, xB⟩, a, aA, y, ⟨yA, yB⟩, eq⟩
  have P : a = x * y⁻¹ := by rw [← eq, mul_inv_cancel_right]
  have S : a ∈ B := P ▸ B.mul_mem xB (B.inv_mem (b yB))
  exact ⟨a, ⟨aA, S⟩, y, ⟨yA, yB⟩, eq⟩

theorem butterflyEx08ReorderLineTrue {G : Type*} [Group G] (A A₀ V : Subgroup G)
    (included : A₀ ≤ A) [(A₀.subgroupOf A).Normal] (va : V ≤ A) :
    (A₀ : Set G) * (V : Set G) = (V : Set G) * (A₀ : Set G) :=
  (normalizedProductCommutes V A₀ (va.trans (Subgroup.le_normalizer_of_normal_subgroupOf included))).symm

private def butterflyExQCenterSet : Finset ButterflyExS4 := {1, butterflyExDoubleC}
private def butterflyExQCenter : Subgroup ButterflyExS4 :=
  butterflyExSubgroupFromFinset butterflyExQCenterSet (by decide)
    (by decide : ∀ x ∈ butterflyExQCenterSet, ∀ y ∈ butterflyExQCenterSet, x / y ∈ butterflyExQCenterSet)

theorem butterflyEx08UFalseNamedWitness :
    let A := butterflyExQ
    let B := butterflyExP
    let A₀ := butterflyExQCenter
    let B₀ : Subgroup ButterflyExS4 := ⊥
    A₀ ≤ A ∧ (A₀.subgroupOf A).Normal ∧ (B₀.subgroupOf B).Normal ∧
    butterflyExDoubleC ∈ A ⊓ B ∧ butterflyExDoubleC ∈ A₀ ∧
    (1 : ButterflyExS4) ∈ A ⊓ B₀ ∧ butterflyExDoubleC * 1 = butterflyExDoubleC ∧
    butterflyExDoubleC ∉ B₀ := by
  dsimp only
  have incl : butterflyExQCenter ≤ butterflyExQ := (by decide : butterflyExQCenterSet ⊆ butterflyExQSet)
  have na : (butterflyExQCenter.subgroupOf butterflyExQ).Normal := by
    exact ⟨fun x hx y => (by decide : ∀ x ∈ butterflyExQCenterSet, ∀ y ∈ butterflyExQSet,
      y * x * y⁻¹ ∈ butterflyExQCenterSet) x.val hx y.val y.property⟩
  have nb : ((⊥ : Subgroup ButterflyExS4).subgroupOf butterflyExP).Normal := by
    rw [Subgroup.bot_subgroupOf]
    infer_instance
  have c : butterflyExDoubleC ∈ butterflyExQ ⊓ butterflyExP :=
    (by decide : butterflyExDoubleC ∈ butterflyExQSet ∧ butterflyExDoubleC ∈ butterflyExPSet)
  exact ⟨incl, na, nb, c, (by decide : butterflyExDoubleC ∈ butterflyExQCenterSet),
    ⟨butterflyExQ.one_mem, (⊥ : Subgroup ButterflyExS4).one_mem⟩, mul_one _,
    fun eq => (by decide : butterflyExDoubleC ≠ 1) (Subgroup.mem_bot.mp eq)⟩

end ButterflyExercises07And08And05Witness
section ButterflyEarlySupplement

open Subgroup
open scoped Pointwise

theorem butterflyEx02A4IsomorphismOnRepresentatives :
    ∃ e : butterflyExT ≃* (ButterflyExA4 ⧸ butterflyExV),
      ∀ x : butterflyExT, e x = ((x : ButterflyExA4) : ButterflyExA4 ⧸ butterflyExV) := by
  let f := (QuotientGroup.mk' butterflyExV).comp butterflyExT.subtype
  have inj : Function.Injective f := by
    intro x y he
    have mem : x.val⁻¹ * y.val ∈ butterflyExV := QuotientGroup.eq.mp he
    have inT : x.val⁻¹ * y.val ∈ butterflyExT :=
      butterflyExT.mul_mem (butterflyExT.inv_mem x.property) y.property
    have both : x.val⁻¹ * y.val ∈ butterflyExV ⊓ butterflyExT := ⟨mem, inT⟩
    rw [butterflyExA4Meet, Subgroup.mem_bot] at both
    exact Subtype.ext (inv_mul_eq_one.mp both)
  let _ := Fintype.ofFinite (ButterflyExA4 ⧸ butterflyExV)
  let _ := Fintype.ofFinite butterflyExT
  have equal : Fintype.card butterflyExT = Fintype.card (ButterflyExA4 ⧸ butterflyExV) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, butterflyExTCard, butterflyEx02QuotientOrders.1]
  exact ⟨MulEquiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj, equal⟩),
    fun _ => rfl⟩

theorem butterflyEx02SurvivingRightBottomNormal : (butterflyExA4Bad.subgroupOf butterflyExV).Normal := by
  constructor
  intro x hx y
  have table : ∀ a ∈ butterflyExVSet, ∀ b ∈ butterflyExVSet, a * b = b * a := by decide
  have commute : y * x = x * y := Subtype.ext (Subtype.ext
    (table y.val.val y.property x.val.val x.property))
  rw [commute, mul_assoc, mul_inv_cancel, mul_one]
  exact hx

theorem butterflyEx03SecondLeftBottomIsRotationSubgroup :
    butterflyExD6L0 1 = zpowers butterflyExD6r := by
  ext x
  change x ∈ butterflyExD6L0Set 1 ↔ x ∈ zpowers butterflyExD6r
  rw [mem_zpowers_iff_mem_range_orderOf, show orderOf butterflyExD6r = 6 from DihedralGroup.orderOf_r_one]
  exact (by decide : ∀ x : ButterflyExD6, x ∈ butterflyExD6L0Set 1 ↔
    x ∈ (Finset.range 6).image (butterflyExD6r ^ ·)) x

theorem butterflyEx06KleinBodyIsWhole :
    butterflyExK (⊤ : Subgroup ButterflyExKlein) butterflyExKleinU ⊤ butterflyExKleinV = ⊤ := by
  change (butterflyExKleinU ⊓ ⊤) ⊔ (⊤ ⊓ butterflyExKleinV) = ⊤
  rw [inf_top_eq, top_inf_eq, butterflyEx06KleinCollapse.1]

theorem butterflyEx08NamedSubgroupIsCentre :
    butterflyExQCenter.subgroupOf butterflyExQ = center butterflyExQ := by
  have byTable : ∀ x ∈ butterflyExQSet,
      x ∈ butterflyExQCenterSet ↔ ∀ y ∈ butterflyExQSet, y * x = x * y := by decide
  ext x
  rw [Subgroup.mem_center_iff]
  change x.val ∈ butterflyExQCenterSet ↔ ∀ y : butterflyExQ, y * x = x * y
  constructor
  · intro hx y
    exact Subtype.ext ((byTable x.val x.property).mp hx y.val y.property)
  · intro hx
    apply (byTable x.val x.property).mpr
    intro y hy
    exact congrArg Subtype.val (hx ⟨y, hy⟩)

end ButterflyEarlySupplement

end

section

open Subgroup

section ProjectingAwayFirstFactor

variable {G Q : Type*} [Group G] [Group Q]

-- butterfly.proof-kill-a0-first, the inverse on a general wing representative.
theorem butterflyProjectionInverseDropsFirstFactor
    (f : G →* Q) (C V : Subgroup G) (inc : V ≤ C) (norm : (V.subgroupOf C).Normal)
    (a : f.ker) (x : C) :
    let p₀ := projectedBottom f C V
    let l := projectedWing f C
    let _ := (wingAndBodyNormalByPreimages f C V inc norm).1
    let _ := (wingAndBodyNormalByPreimages f C V inc norm).2
    let z : l := ⟨(a : G)*(x : G), ⟨x,x.property,by
      rw [map_mul,MonoidHom.mem_ker.mp a.property,one_mul]⟩⟩
    (butterflyBodyToWingByProjection f C V inc norm).symm
      (z : l ⧸ ((V.map f).comap f).subgroupOf l) = (x : C ⧸ p₀.comap (f.subgroupMap C)) := by
  intro p₀ l _ _ z
  let e := butterflyBodyToWingByProjection f C V inc norm
  apply e.injective
  change e (e.symm _) = e (x : C ⧸ p₀.comap (f.subgroupMap C))
  rw [e.apply_symm_apply]
  have onX := butterflyBodyToWingByProjection_apply f C V inc norm x
  change e (x : C ⧸ p₀.comap (f.subgroupMap C)) =
    ((⟨x, ⟨x,x.property,rfl⟩⟩ : l) : l ⧸ ((V.map f).comap f).subgroupOf l) at onX
  rw [onX]
  apply QuotientGroup.eq.mpr
  change f (((a : G)*(x : G))⁻¹*(x : G)) ∈ V.map f
  rw [map_mul,map_inv,map_mul,MonoidHom.mem_ker.mp a.property,one_mul,inv_mul_cancel]
  exact (V.map f).one_mem

end ProjectingAwayFirstFactor

end

section

section Specializations

variable {G : Type*} [Group G]

theorem butterflyExercise09DedekindRepair (A A₀ B B₀ : Subgroup G)
    (ha : A₀ ≤ A) (hb : B₀ ≤ B) (na : (A₀.subgroupOf A).Normal) :
    let C := A ⊓ B
    let V := A ⊓ B₀
    ((wingBottom A₀ V : Subgroup G) : Set G) = (A₀ : Set G) * (V : Set G) ∧
    C ⊓ A₀ = A₀ ⊓ B ∧ C ⊓ V = V ∧ C ⊓ wingBottom A₀ V = (A₀ ⊓ B) ⊔ V := by
  dsimp only
  have nA : A ⊓ B ≤ normalizer A₀ :=
    inf_le_left.trans ((normal_subgroupOf_iff_le_normalizer ha).mp na)
  have incV := rightOverlapContained A B B₀ hb
  have repair := bodyMeetsWingByDedekind A₀ (A ⊓ B) (A ⊓ B₀) nA incV
  unfold bodyBottom at repair
  rw [leftOverlapEquality A A₀ B ha] at repair
  exact ⟨(wingTopAndBottomAreProducts _ _ _ nA incV).2,
    (inf_comm _ _).trans (leftOverlapEquality A A₀ B ha), inf_of_le_right incV, repair⟩

private abbrev BF11Config (A A₀ B B₀ : Subgroup G) :
    Subgroup G × Subgroup G × Subgroup G × Subgroup G × Subgroup G × Subgroup G :=
  let C := A ⊓ B
  let U := A₀ ⊓ B
  let V := A ⊓ B₀
  (C,U ⊔ V,wingTop A₀ C,wingBottom A₀ V,wingTop B₀ C,wingBottom B₀ U)

theorem butterflyExercise11Configuration (H N : Subgroup G) :
    BF11Config ⊤ N H ⊥ = (H,H ⊓ N,N ⊔ H,N,H,H ⊓ N) := by
  simp [BF11Config,wingTop,wingBottom,inf_comm H N]

theorem butterflyExercise11PermuteNormalFactor (H N : Subgroup G) [N.Normal] :
    ((N ⊔ H : Subgroup G) : Set G) = (N : Set G) * (H : Set G) ∧
    (N : Set G) * (H : Set G) = (H : Set G) * (N : Set G) := by
  have hn : H ≤ normalizer N := by rw [normalizer_eq_top]; exact le_top
  exact ⟨joinAsNormalizedProduct H N hn,
    (normalizedProductCommutes H N hn).symm⟩

private theorem bfQuotientTransportMap (P Q D E : Subgroup G) (hp : P = Q) (hd : D = E) :
    (D.subgroupOf P).map (MulEquiv.subgroupCongr hp).toMonoidHom = E.subgroupOf Q := by
  subst Q
  subst E
  ext x
  constructor
  · rintro ⟨y,hy,eq⟩
    change (↑y : G) ∈ D at hy
    change (↑x : G) ∈ D
    exact (congrArg (fun z : P => (z : G)) eq) ▸ hy
  · intro hx
    exact ⟨x,hx,rfl⟩

private noncomputable def bfQuotientTransport (P Q D E : Subgroup G) (hp : P = Q) (hd : D = E)
    [(D.subgroupOf P).Normal] [(E.subgroupOf Q).Normal] :
    P ⧸ D.subgroupOf P ≃* Q ⧸ E.subgroupOf Q :=
  QuotientGroup.congr _ _ (MulEquiv.subgroupCongr hp) (bfQuotientTransportMap P Q D E hp hd)

private theorem bf11DenomNormal (H N : Subgroup G) [N.Normal] :
    ((N ⊓ H : Subgroup G).subgroupOf H).Normal := by
  have same : (N ⊓ H : Subgroup G).subgroupOf H = N.subgroupOf H := by
    ext x
    exact ⟨And.left,fun h => ⟨h,x.property⟩⟩
  rw [same]
  infer_instance

private theorem bf11ProductForMap (H N : Subgroup G) [N.Normal] :
    ((N ⊔ H : Subgroup G) : Set G) = (H : Set G) * (N : Set G) :=
  (butterflyExercise11PermuteNormalFactor H N).1.trans
    (butterflyExercise11PermuteNormalFactor H N).2

noncomputable def butterflyExercise11FromDiamond (H N : Subgroup G) [N.Normal] :
    letI := bf11DenomNormal H N
    H ⧸ (N ⊓ H : Subgroup G).subgroupOf H ≃*
    (N ⊔ H : Subgroup G) ⧸ N.subgroupOf (N ⊔ H) := by
  letI := bf11DenomNormal H N
  exact butterflyBodyToWingByDiamond H (N ⊔ H) N (N ⊓ H)
    le_sup_right le_sup_left (bf11ProductForMap H N) (inf_comm H N)

theorem butterflyExercise11Representative (H N : Subgroup G) [N.Normal] (h : H) :
    butterflyExercise11FromDiamond H N (QuotientGroup.mk h) =
      QuotientGroup.mk (Subgroup.inclusion (le_sup_right : H ≤ N ⊔ H) h) := by
  let := bf11DenomNormal H N
  exact butterflyBodyToWingByDiamond_apply H (N ⊔ H) N (N ⊓ H)
    le_sup_right le_sup_left (bf11ProductForMap H N) (inf_comm H N) h


theorem butterflyExercise13NormalChains (M N : Subgroup G) [M.Normal] [N.Normal] :
    (M ⊔ N).Normal ∧ (M.subgroupOf (M ⊔ N)).Normal ∧ (N.subgroupOf (M ⊔ N)).Normal ∧
    ((M ⊓ N : Subgroup G).subgroupOf M).Normal ∧
    ((M ⊓ N : Subgroup G).subgroupOf N).Normal ∧
    ((⊥ : Subgroup G).subgroupOf (M ⊓ N)).Normal := by
  exact ⟨inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    by rw [bot_subgroupOf]; infer_instance⟩

theorem butterflyExercise13FourConfigurations (M N : Subgroup G) :
    BF11Config ⊤ M N ⊥ = (N,M ⊓ N,M ⊔ N,M,N,M ⊓ N) ∧
    BF11Config M ⊥ ⊤ N = (M,M ⊓ N,M,M ⊓ N,M ⊔ N,N) ∧
    BF11Config ⊤ M ⊤ N = (⊤,M ⊔ N,⊤,M ⊔ N,⊤,M ⊔ N) ∧
    BF11Config M ⊥ N ⊥ = (M ⊓ N,⊥,M ⊓ N,⊥,M ⊓ N,⊥) := by
  simp [BF11Config,wingTop,wingBottom,sup_comm N M]

end Specializations

end

section

section RefinementPairs

variable {G : Type*} [Group G]

noncomputable def butterflyExercise13FirstMiddleMatch (M N : Subgroup G) [M.Normal] :
    letI := bf11DenomNormal N M
    WingQuotient (M ⊔ N) M ≃* WingQuotient N (M ⊓ N) := by
  letI := bf11DenomNormal N M
  exact (butterflyExercise11FromDiamond N M).symm

noncomputable def butterflyExercise13SecondMiddleMatch (M N : Subgroup G) [N.Normal] :
    letI := (bf11DenomNormal M N)
    WingQuotient M (N ⊓ M) ≃* WingQuotient (M ⊔ N) N := by
  letI := bf11DenomNormal M N
  exact (butterflyExercise11FromDiamond M N).trans
    (bfQuotientTransport (N ⊔ M) (M ⊔ N) N N (sup_comm N M) rfl)

private theorem bf13FullBottomNormal (M N : Subgroup G) [M.Normal] [N.Normal] :
    ((M ⊔ N : Subgroup G).subgroupOf (⊤ : Subgroup G)).Normal := inferInstance

noncomputable def butterflyExercise13TopMatch (M N : Subgroup G) [M.Normal] [N.Normal] :
    letI := bf13FullBottomNormal M N
    WingQuotient (⊤ : Subgroup G) (M ⊔ N) ≃* WingQuotient (⊤ : Subgroup G) (M ⊔ N) :=
  MulEquiv.refl _

private theorem bf13TrivialBottomNormal (H : Subgroup G) :
    ((⊥ : Subgroup G).subgroupOf H).Normal := by
  rw [Subgroup.bot_subgroupOf]
  infer_instance

noncomputable def butterflyExercise13BottomMatch (M N : Subgroup G) :
    letI := bf13TrivialBottomNormal (M ⊓ N)
    WingQuotient (M ⊓ N) (⊥ : Subgroup G) ≃* WingQuotient (M ⊓ N) (⊥ : Subgroup G) :=
  MulEquiv.refl _

end RefinementPairs

end

section

section FactoringWing

variable {G : Type*} [Group G]

private theorem bf10CosetsAgree (A₀ C K : Subgroup G) [(K.subgroupOf C).Normal]
    (overlap : A₀ ⊓ C ≤ K) (a a' : A₀) (x x' : C)
    (h : (a : G)*(x : G) = (a' : G)*(x' : G)) :
    (x : C ⧸ K.subgroupOf C) = x' := by
  have move : (a' : G)⁻¹ * a = (x' : G) * (x : G)⁻¹ := by
    calc
      _ = (a' : G)⁻¹ * ((a : G) * (x : G)) * (x : G)⁻¹ := by group
      _ = _ := by rw [h]; group
  have right : (x' : G) * (x : G)⁻¹ ∈ K :=
    overlap ⟨move ▸ A₀.mul_mem (A₀.inv_mem a'.property) a.property,
      C.mul_mem x'.property (C.inv_mem x.property)⟩
  let q := QuotientGroup.mk' (K.subgroupOf C)
  have one : q (x' * x⁻¹) = 1 := (QuotientGroup.eq_one_iff _).mpr right
  change q x = q x'
  rw [map_mul,map_inv] at one
  exact (mul_inv_eq_one.mp one).symm

private theorem bf10Factors (A₀ C : Subgroup G) (h : C ≤ normalizer A₀)
    (z : wingTop A₀ C) : ∃ a : A₀, ∃ x : C, (a : G)*(x : G) = (z : G) := by
  have hz : (z : G) ∈ (wingTop A₀ C : Set G) := z.property
  rw [joinAsNormalizedProduct C A₀ h] at hz
  obtain ⟨a,ha,x,hx,e⟩ := Set.mem_mul.mp hz
  exact ⟨⟨a,ha⟩,⟨x,hx⟩,e⟩

private noncomputable def bf10WingHom (A₀ C V : Subgroup G) (h : C ≤ normalizer A₀)
    [(bodyBottom A₀ C V |>.subgroupOf C).Normal] :
    wingTop A₀ C →* C ⧸ (bodyBottom A₀ C V).subgroupOf C := by
  let K := bodyBottom A₀ C V
  let q := QuotientGroup.mk' (K.subgroupOf C)
  let F : wingTop A₀ C → C ⧸ K.subgroupOf C := fun z => q (bf10Factors A₀ C h z).choose_spec.choose
  have value (a : A₀) (x : C) (z : wingTop A₀ C)
      (hz : (a : G)*(x : G) = (z : G)) : F z = q x :=
    bf10CosetsAgree A₀ C K le_sup_left _ _ _ _
      ((bf10Factors A₀ C h z).choose_spec.choose_spec.trans hz.symm)
  refine { toFun := F, map_one' := ?_, map_mul' := ?_ }
  · exact (value 1 1 1 (by simp)).trans (map_one q)
  · intro z z'
    obtain ⟨a,x,ex⟩ := bf10Factors A₀ C h z
    obtain ⟨a',x',ex'⟩ := bf10Factors A₀ C h z'
    have hc : (x : G)*(a' : G)*(x : G)⁻¹ ∈ A₀ :=
      (Subgroup.mem_normalizer_iff.mp (h x.property) _).mp a'.property
    let a'' : A₀ := a * ⟨(x : G)*(a' : G)*(x : G)⁻¹,hc⟩
    have ep : (a'' : G)*((x*x' : C) : G) = ((z*z' : wingTop A₀ C) : G) := by
      change ((a : G)*((x : G)*(a' : G)*(x : G)⁻¹))*((x : G)*(x' : G)) = (z : G)*(z' : G)
      rw [← ex,← ex']
      group
    rw [value a'' (x*x') (z*z') ep,value a x z ex,value a' x' z' ex',map_mul]

private theorem bf10WingValue (A₀ C V : Subgroup G) (h : C ≤ normalizer A₀)
    [(bodyBottom A₀ C V |>.subgroupOf C).Normal] (a : A₀) (x : C) (z : wingTop A₀ C)
    (e : (a : G)*(x : G) = (z : G)) :
    bf10WingHom A₀ C V h z = (x : C ⧸ (bodyBottom A₀ C V).subgroupOf C) := by
  change (↑(bf10Factors A₀ C h z).choose_spec.choose : C ⧸ (bodyBottom A₀ C V).subgroupOf C) = x
  exact bf10CosetsAgree A₀ C _ le_sup_left _ _ _ _
    ((bf10Factors A₀ C h z).choose_spec.choose_spec.trans e.symm)

theorem butterflyExercise10HomomorphismKernelAndSurjectivity
    (A₀ C V : Subgroup G) (h : C ≤ normalizer A₀) (hv : V ≤ C)
    [(bodyBottom A₀ C V |>.subgroupOf C).Normal] :
    let φ := bf10WingHom A₀ C V h
    φ.ker = (wingBottom A₀ V).subgroupOf (wingTop A₀ C) ∧ Function.Surjective φ := by
  intro φ
  have prod := (wingTopAndBottomAreProducts A₀ C V h hv).2
  have body := (butterflyBodyProductTwoOrders A₀ C V h hv).1
  constructor
  · ext z
    change φ z = 1 ↔ (z : G) ∈ wingBottom A₀ V
    obtain ⟨a,x,e⟩ := bf10Factors A₀ C h z
    rw [show φ z = (x : C ⧸ (bodyBottom A₀ C V).subgroupOf C) from bf10WingValue _ _ _ h _ _ _ e,
      QuotientGroup.eq_one_iff]
    constructor
    · intro hx
      change (x : G) ∈ (bodyBottom A₀ C V : Set G) at hx
      rw [body] at hx
      obtain ⟨u,hu,v,hv',ex⟩ := Set.mem_mul.mp hx
      change (z : G) ∈ (wingBottom A₀ V : Set G)
      rw [prod]
      exact Set.mem_mul.mpr ⟨(a : G)*u,A₀.mul_mem a.property hu.1,v,hv',by rw [mul_assoc,ex,e]⟩
    · intro hz
      change (z : G) ∈ (wingBottom A₀ V : Set G) at hz
      rw [prod] at hz
      obtain ⟨a',ha',v,hv',ev⟩ := Set.mem_mul.mp hz
      let v' : C := ⟨v,hv hv'⟩
      have vv : (v' : C ⧸ (bodyBottom A₀ C V).subgroupOf C) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr (show v ∈ bodyBottom A₀ C V from (le_sup_right : V ≤ bodyBottom A₀ C V) hv')
      apply (QuotientGroup.eq_one_iff _).mp
      exact (bf10WingValue A₀ C V h a x z e).symm.trans
        ((bf10WingValue A₀ C V h ⟨a',ha'⟩ v' z ev).trans vv)
  · intro y
    obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective y
    exact ⟨⟨x,(le_sup_right : C ≤ wingTop A₀ C) x.property⟩,bf10WingValue A₀ C V h 1 x _ (one_mul _)⟩

noncomputable def butterflyExercise10LeftWingByFactoring
    (A₀ C V : Subgroup G) (h : C ≤ normalizer A₀) (hv : V ≤ C)
    [(bodyBottom A₀ C V |>.subgroupOf C).Normal]
    [(wingBottom A₀ V |>.subgroupOf (wingTop A₀ C)).Normal] :
    wingTop A₀ C ⧸ (wingBottom A₀ V).subgroupOf (wingTop A₀ C) ≃*
      C ⧸ (bodyBottom A₀ C V).subgroupOf C := by
  let φ := bf10WingHom A₀ C V h
  obtain ⟨ker,surj⟩ := butterflyExercise10HomomorphismKernelAndSurjectivity A₀ C V h hv
  exact (QuotientGroup.congr _ _ (MulEquiv.refl _) (by
    rw [MulEquiv.toMonoidHom_refl,Subgroup.map_id,ker])).trans (QuotientGroup.quotientKerEquivOfSurjective φ surj)

end FactoringWing

end

section

open Subgroup
open scoped Pointwise

private theorem bf12ProductCount {G : Type*} [Group G] [Finite G] (X Y : Subgroup G) :
    (((X : Set G) * (Y : Set G)).ncard : ℚ) =
      (Nat.card X : ℚ) * Nat.card Y / Nat.card (X ⊓ Y : Subgroup G) := by
  have count := (Arche.Lessons.Cosets.SubgroupProducts.productCountByMultiplicationFibres X Y).1
  have nz : (Nat.card (X ⊓ Y : Subgroup G) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := ↥(X ⊓ Y))).ne'
  apply (eq_div_iff nz).mpr
  exact_mod_cast count.symm

private theorem bf12LeftCount {G : Type*} [Group G] [Finite G]
    (A A₀ B B₀ : Subgroup G) (ha : A₀ ≤ A) (hb : B₀ ≤ B) :
    let C := A ⊓ B
    let U := A₀ ⊓ B
    let V := A ⊓ B₀
    let L := (A₀ : Set G) * (C : Set G)
    let L₀ := (A₀ : Set G) * (V : Set G)
    let K := (U : Set G) * (V : Set G)
    (L.ncard : ℚ) / L₀.ncard =
      (Nat.card C : ℚ) * Nat.card (A₀ ⊓ B₀ : Subgroup G) / (Nat.card U * Nat.card V) ∧
    (Nat.card C : ℚ) / K.ncard =
      (Nat.card C : ℚ) * Nat.card (A₀ ⊓ B₀ : Subgroup G) / (Nat.card U * Nat.card V) := by
  dsimp only
  have meetLC : A₀ ⊓ (A ⊓ B) = A₀ ⊓ B := by rw [← inf_assoc, inf_of_le_left ha]
  have meetLD : A₀ ⊓ (A ⊓ B₀) = A₀ ⊓ B₀ := by rw [← inf_assoc, inf_of_le_left ha]
  have meetK : (A₀ ⊓ B) ⊓ (A ⊓ B₀) = A₀ ⊓ B₀ := by
    calc
      _ = (A₀ ⊓ A) ⊓ (B ⊓ B₀) := by ac_rfl
      _ = _ := by rw [inf_of_le_left ha, inf_of_le_right hb]
  rw [bf12ProductCount A₀ (A ⊓ B), bf12ProductCount A₀ (A ⊓ B₀),
    bf12ProductCount (A₀ ⊓ B) (A ⊓ B₀), meetLC, meetLD, meetK]
  have nA : (Nat.card A₀ : ℚ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := A₀)).ne'
  have nU : (Nat.card (A₀ ⊓ B : Subgroup G) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := ↥(A₀ ⊓ B))).ne'
  have nV : (Nat.card (A ⊓ B₀ : Subgroup G) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := ↥(A ⊓ B₀))).ne'
  have nMeet : (Nat.card (A₀ ⊓ B₀ : Subgroup G) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := ↥(A₀ ⊓ B₀))).ne'
  constructor <;> field_simp

theorem butterflyExercise12CardinalityRatiosWithoutNormality {G : Type*} [Group G] [Finite G]
    (A A₀ B B₀ : Subgroup G) (ha : A₀ ≤ A) (hb : B₀ ≤ B) :
    let C := A ⊓ B
    let U := A₀ ⊓ B
    let V := A ⊓ B₀
    let L := (A₀ : Set G) * (C : Set G)
    let L₀ := (A₀ : Set G) * (V : Set G)
    let R := (B₀ : Set G) * (C : Set G)
    let R₀ := (B₀ : Set G) * (U : Set G)
    let K := (U : Set G) * (V : Set G)
    let formula := (Nat.card C : ℚ) * Nat.card (A₀ ⊓ B₀ : Subgroup G) /
      (Nat.card U * Nat.card V)
    (L.ncard : ℚ) / L₀.ncard = formula ∧
    (R.ncard : ℚ) / R₀.ncard = formula ∧
    (Nat.card C : ℚ) / K.ncard = formula := by
  dsimp only
  obtain ⟨left, body⟩ := bf12LeftCount A A₀ B B₀ ha hb
  have right := (bf12LeftCount B B₀ A A₀ hb ha).1
  rw [inf_comm B A, inf_comm B A₀, inf_comm B₀ A, inf_comm B₀ A₀,
    mul_comm (Nat.card (A ⊓ B₀ : Subgroup G) : ℚ)] at right
  exact ⟨left,right,body⟩

end

section

section GraphProof

variable {G : Type*} [Group G]

private def bf14Delta (C L D R E : Subgroup G) (incL : C ≤ L) (incR : C ≤ R)
    [(D.subgroupOf L).Normal] [(E.subgroupOf R).Normal] :
    C →* WingQuotient L D × WingQuotient R E :=
  (inclusionThenWingProjection C L D incL).prod (inclusionThenWingProjection C R E incR)

theorem butterflyExercise14Graph {C L D R E K : Subgroup G}
    (incL : C ≤ L) (incR : C ≤ R) [(D.subgroupOf L).Normal] [(E.subgroupOf R).Normal]
    [(K.subgroupOf C).Normal]
    (prodL : (L : Set G) = (C : Set G) * D) (prodR : (R : Set G) = (C : Set G) * E)
    (interL : C ⊓ D = K) (interR : C ⊓ E = K) :
    let δ := bf14Delta C L D R E incL incR
    let Γ := δ.range
    δ.ker = K.subgroupOf C ∧
    Function.Surjective (fun z : Γ => z.val.1) ∧ Function.Surjective (fun z : Γ => z.val.2) ∧
    ∃ θ : WingQuotient L D ≃* WingQuotient R E,
      (∀ u v, (u,v) ∈ Γ ↔ v = θ u) ∧
      (∀ x : C, θ (δ x).1 = (δ x).2) := by
  intro δ Γ
  let l := inclusionThenWingProjection C L D incL
  let r := inclusionThenWingProjection C R E incR
  have lKer := wingProjectionKernel C L D K incL interL
  have rKer := wingProjectionKernel C R E K incR interR
  have kernel : δ.ker = K.subgroupOf C := by
    ext x
    change (l x,r x) = (1,1) ↔ x ∈ K.subgroupOf C
    rw [Prod.ext_iff]
    change x ∈ l.ker ∧ x ∈ r.ker ↔ x ∈ K.subgroupOf C
    rw [lKer,rKer,and_self]
  have ontoL : Function.Surjective (fun z : Γ => z.val.1) := by
    intro u
    obtain ⟨x,hx⟩ := wingProjectionSurjective C L D incL prodL u
    exact ⟨⟨δ x,⟨x,rfl⟩⟩,hx⟩
  have ontoR : Function.Surjective (fun z : Γ => z.val.2) := by
    intro v
    obtain ⟨x,hx⟩ := wingProjectionSurjective C R E incR prodR v
    exact ⟨⟨δ x,⟨x,rfl⟩⟩,hx⟩
  have agree (x y : C) : l x = l y ↔ r x = r y :=
    (wingRepresentativesEqualIff C L D K incL interL x y).trans
      (wingRepresentativesEqualIff C R E K incR interR x y).symm
  have uniqueR (u : WingQuotient L D) (v v' : WingQuotient R E)
      (h : (u,v) ∈ Γ) (h' : (u,v') ∈ Γ) : v = v' := by
    obtain ⟨x,hx⟩ := h
    obtain ⟨y,hy⟩ := h'
    have hxl : l x = u := congrArg Prod.fst hx
    have hyl : l y = u := congrArg Prod.fst hy
    exact (congrArg Prod.snd hx).symm.trans
      (((agree x y).mp (hxl.trans hyl.symm)).trans (congrArg Prod.snd hy))
  have uniqueL (u u' : WingQuotient L D) (v : WingQuotient R E)
      (h : (u,v) ∈ Γ) (h' : (u',v) ∈ Γ) : u = u' := by
    obtain ⟨x,hx⟩ := h
    obtain ⟨y,hy⟩ := h'
    have hxr : r x = v := congrArg Prod.snd hx
    have hyr : r y = v := congrArg Prod.snd hy
    exact (congrArg Prod.fst hx).symm.trans
      (((agree x y).mpr (hxr.trans hyr.symm)).trans (congrArg Prod.fst hy))
  have covers (u : WingQuotient L D) : ∃ v, (u,v) ∈ Γ := by
    obtain ⟨⟨⟨x,y⟩,h⟩,he⟩ := ontoL u
    change x = u at he
    exact ⟨y,he ▸ h⟩
  let F : WingQuotient L D → WingQuotient R E := fun u => (covers u).choose
  have mem (u : WingQuotient L D) : (u,F u) ∈ Γ := (covers u).choose_spec
  let hom : WingQuotient L D →* WingQuotient R E :=
    { toFun := F
      map_one' := uniqueR 1 (F 1) 1 (mem 1) Γ.one_mem
      map_mul' := fun u u' =>
        uniqueR (u*u') (F (u*u')) (F u * F u') (mem (u*u')) (Γ.mul_mem (mem u) (mem u')) }
  have oneToOne : Function.Injective hom := by
    intro u u' h
    change F u = F u' at h
    exact uniqueL u u' (F u') (h ▸ mem u) (mem u')
  have onto : Function.Surjective hom := by
    intro v
    obtain ⟨⟨⟨x,y⟩,h⟩,he⟩ := ontoR v
    change y = v at he
    exact ⟨x,uniqueR x _ v (mem x) (he ▸ h)⟩
  let θ := MulEquiv.ofBijective hom ⟨oneToOne,onto⟩
  refine ⟨kernel,ontoL,ontoR,θ,?_,?_⟩
  · intro u v
    exact ⟨fun h => uniqueR u v _ h (mem u),fun h => h.symm ▸ mem u⟩
  · intro x
    exact uniqueR (δ x).1 _ (δ x).2 (mem (δ x).1) ⟨x,Prod.eta _ |>.symm⟩

noncomputable def butterflyExercise14BodyToGraph {C L D R E K : Subgroup G}
    (incL : C ≤ L) (incR : C ≤ R) [(D.subgroupOf L).Normal] [(E.subgroupOf R).Normal]
    [(K.subgroupOf C).Normal]
    (prodL : (L : Set G) = (C : Set G) * D) (prodR : (R : Set G) = (C : Set G) * E)
    (interL : C ⊓ D = K) (interR : C ⊓ E = K) :
    C ⧸ K.subgroupOf C ≃* (bf14Delta C L D R E incL incR).range := by
  let δ := bf14Delta C L D R E incL incR
  have ker : δ.ker = K.subgroupOf C :=
    (butterflyExercise14Graph incL incR prodL prodR interL interR).1
  exact (QuotientGroup.congr _ _ (MulEquiv.refl C) (by rw [MulEquiv.toMonoidHom_refl,Subgroup.map_id,ker])).trans
    (QuotientGroup.quotientKerEquivRange δ)

end GraphProof

end

section

private def bf15Order (a a' b b' : ℕ) :=
  (Nat.gcd (Nat.lcm a' b) (Nat.lcm a b')) / (Nat.lcm a b)

theorem butterflyExercise15FiveRows :
    [(Nat.lcm 2 3, Nat.gcd (Nat.lcm 8 3) (Nat.lcm 2 12), bf15Order 2 8 3 12),
     (Nat.lcm 1 2, Nat.gcd (Nat.lcm 8 2) (Nat.lcm 1 16), bf15Order 1 8 2 16),
     (Nat.lcm 1 1, Nat.gcd (Nat.lcm 9 1) (Nat.lcm 1 27), bf15Order 1 9 1 27),
     (Nat.lcm 2 3, Nat.gcd (Nat.lcm 36 3) (Nat.lcm 2 54), bf15Order 2 36 3 54),
     (Nat.lcm 3 10, Nat.gcd (Nat.lcm 36 10) (Nat.lcm 3 40), bf15Order 3 36 10 40)] =
    [(6,12,2),(2,8,4),(1,9,9),(6,18,3),(30,60,2)] := by decide

theorem butterflyExercise15ExampleIntervals :
    (1 : ℕ).factorization 2 = 0 ∧ (8 : ℕ).factorization 2 = 3 ∧
    (2 : ℕ).factorization 2 = 1 ∧ (16 : ℕ).factorization 2 = 4 ∧
    (2 : ℕ).factorization 2 = 1 ∧ (36 : ℕ).factorization 2 = 2 ∧
    (3 : ℕ).factorization 2 = 0 ∧ (54 : ℕ).factorization 2 = 1 ∧
    (2 : ℕ).factorization 3 = 0 ∧ (36 : ℕ).factorization 3 = 2 ∧
    (3 : ℕ).factorization 3 = 1 ∧ (54 : ℕ).factorization 3 = 3 := by
  have val (n p k : ℕ) (hn : n ≠ 0) (hp : p.Prime)
      (yes : p^k ∣ n) (no : ¬ p^(k+1) ∣ n) : n.factorization p = k := by
    have low := (hp.pow_dvd_iff_le_factorization hn).mp yes
    have high : ¬ k + 1 ≤ n.factorization p := fun h =>
      no ((hp.pow_dvd_iff_le_factorization hn).mpr h)
    omega
  norm_num [val 8 2 3 (by decide) (by decide) (by decide) (by decide),
    val 16 2 4 (by decide) (by decide) (by decide) (by decide),
    val 2 2 1 (by decide) (by decide) (by decide) (by decide),
    val 36 2 2 (by decide) (by decide) (by decide) (by decide),
    val 3 2 0 (by decide) (by decide) (by decide) (by decide),
    val 54 2 1 (by decide) (by decide) (by decide) (by decide),
    val 2 3 0 (by decide) (by decide) (by decide) (by decide),
    val 36 3 2 (by decide) (by decide) (by decide) (by decide),
    val 3 3 1 (by decide) (by decide) (by decide) (by decide),
    val 54 3 3 (by decide) (by decide) (by decide) (by decide)]

private theorem bf15Overlap (a a' b b' : ℕ) (ha : a ≤ a') (hb : b ≤ b') :
    min (max a' b) (max a b') - max a b = max 0 (min a' b' - max a b) := by
  by_cases h : max a b ≤ min a' b'
  · have hb' : b ≤ a' := (le_max_right a b).trans (h.trans (min_le_left a' b'))
    have ha' : a ≤ b' := (le_max_left a b).trans (h.trans (min_le_right a' b'))
    rw [max_eq_left hb', max_eq_right ha', max_eq_right (Nat.zero_le _)]
  · push Not at h
    rcases lt_or_ge a' b with hgap | hgap
    · have hba := ha.trans hgap.le
      have hab' := hba.trans hb
      rw [max_eq_right hgap.le, max_eq_right hab', min_eq_left hb, max_eq_right hba,
        Nat.sub_self, Nat.sub_eq_zero_of_le ((min_le_left a' b').trans hgap.le), max_self]
    · have hgap' : b' < a := by
        by_contra! hgap'
        exact (not_le_of_gt h) (le_min (max_le ha hgap) (max_le hgap' hb))
      have hba := hb.trans hgap'.le
      have hb₁ := hba.trans ha
      rw [max_eq_left hb₁, max_eq_left hgap'.le, min_eq_right ha, max_eq_left hba,
        Nat.sub_self, Nat.sub_eq_zero_of_le ((min_le_right a' b').trans hgap'.le), max_self]

private theorem bf15DenominatorDvd {a a' b b' : ℕ} (da : a ∣ a') (db : b ∣ b') :
    Nat.lcm a b ∣ Nat.gcd (Nat.lcm a' b) (Nat.lcm a b') :=
  Nat.dvd_gcd (Nat.lcm_dvd (da.trans (Nat.dvd_lcm_left a' b)) (Nat.dvd_lcm_right a' b))
    (Nat.lcm_dvd (Nat.dvd_lcm_left a b') (db.trans (Nat.dvd_lcm_right a b')))

theorem butterflyExercise15Valuation {a a' b b' : ℕ} (ha : a ≠ 0) (ha' : a' ≠ 0)
    (hb : b ≠ 0) (hb' : b' ≠ 0) (da : a ∣ a') (db : b ∣ b') (p : ℕ) :
    (bf15Order a a' b b').factorization p =
      max 0 (min (a'.factorization p) (b'.factorization p) -
        max (a.factorization p) (b.factorization p)) := by
  unfold bf15Order
  rw [Nat.factorization_div (bf15DenominatorDvd da db)]
  change (Nat.gcd (Nat.lcm a' b) (Nat.lcm a b')).factorization p -
    (Nat.lcm a b).factorization p = _
  rw [Nat.factorization_gcd (Nat.lcm_ne_zero ha' hb) (Nat.lcm_ne_zero ha hb'),
    Nat.factorization_lcm ha' hb, Nat.factorization_lcm ha hb', Nat.factorization_lcm ha hb]
  change min (max (a'.factorization p) (b.factorization p))
    (max (a.factorization p) (b'.factorization p)) - max (a.factorization p) (b.factorization p) = _
  exact bf15Overlap _ _ _ _ ((Nat.factorization_le_iff_dvd ha ha').mpr da p)
    ((Nat.factorization_le_iff_dvd hb hb').mpr db p)

theorem butterflyExercise15TrivialIffIntervalsShareAtMostOnePoint {a a' b b' : ℕ}
    (ha : a ≠ 0) (ha' : a' ≠ 0) (hb : b ≠ 0) (hb' : b' ≠ 0)
    (da : a ∣ a') (db : b ∣ b') :
    bf15Order a a' b b' = 1 ↔ ∀ p : ℕ, p.Prime →
      (Set.Icc (a.factorization p) (a'.factorization p) ∩
        Set.Icc (b.factorization p) (b'.factorization p)).Subsingleton := by
  have posGcd := Nat.gcd_pos_of_pos_left (Nat.lcm a b') (Nat.lcm_pos (Nat.pos_of_ne_zero ha') (Nat.pos_of_ne_zero hb))
  have nz : bf15Order a a' b b' ≠ 0 := by
    exact (Nat.div_pos (Nat.le_of_dvd posGcd (bf15DenominatorDvd da db))
      (Nat.lcm_pos (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hb))).ne'
  have localRule (p : ℕ) :
      (bf15Order a a' b b').factorization p = 0 ↔
      (Set.Icc (a.factorization p) (a'.factorization p) ∩
        Set.Icc (b.factorization p) (b'.factorization p)).Subsingleton := by
    rw [butterflyExercise15Valuation ha ha' hb hb' da db p, zero_max, Nat.sub_eq_zero_iff_le]
    constructor
    · intro bound x hx y hy
      rcases hx with ⟨⟨hxa,hxa'⟩,⟨hxb,hxb'⟩⟩
      rcases hy with ⟨⟨hya,hya'⟩,⟨hyb,hyb'⟩⟩
      exact le_antisymm ((le_min hxa' hxb').trans (bound.trans (max_le hya hyb)))
        ((le_min hya' hyb').trans (bound.trans (max_le hxa hxb)))
    · intro only
      by_contra! h
      let x := max (a.factorization p) (b.factorization p)
      let y := min (a'.factorization p) (b'.factorization p)
      have hx : x ∈ Set.Icc (a.factorization p) (a'.factorization p) ∩
          Set.Icc (b.factorization p) (b'.factorization p) :=
        ⟨⟨le_max_left _ _, h.le.trans (min_le_left _ _)⟩, ⟨le_max_right _ _, h.le.trans (min_le_right _ _)⟩⟩
      have hy : y ∈ Set.Icc (a.factorization p) (a'.factorization p) ∩
          Set.Icc (b.factorization p) (b'.factorization p) :=
        ⟨⟨(le_max_left _ _).trans h.le, min_le_left _ _⟩, ⟨(le_max_right _ _).trans h.le, min_le_right _ _⟩⟩
      exact h.ne (only hx hy)
  constructor
  · intro one p _
    apply (localRule p).mp
    rw [one, Nat.factorization_one]
    rfl
  · intro intersections
    have zero : (bf15Order a a' b b').factorization = 0 := by
      ext p
      by_cases prime : p.Prime
      · exact (localRule p).mpr (intersections p prime)
      · exact Nat.factorization_eq_zero_of_not_prime _ prime
    exact ((Nat.factorization_eq_zero_iff' _).mp zero).resolve_left nz

end

section

section WeakButterfly

variable {G : Type*} [Group G]

private theorem bf16Reduction (A A₀ B B₀ : Subgroup G) (ha : A₀ ≤ A) (hb : B₀ ≤ B)
    (na : A ⊓ B ≤ normalizer A₀) (nb : A ⊓ B ≤ normalizer B₀) :
    let A' := A₀ ⊔ (A ⊓ B)
    let B' := B₀ ⊔ (A ⊓ B)
    A₀ ≤ A' ∧ B₀ ≤ B' ∧ (A₀.subgroupOf A').Normal ∧ (B₀.subgroupOf B').Normal ∧
    A' ⊓ B' = A ⊓ B ∧ A₀ ⊓ B' = A₀ ⊓ B ∧ A' ⊓ B₀ = A ⊓ B₀ := by
  intro A' B'
  have ca : A' ≤ A := sup_le ha inf_le_left
  have cb : B' ≤ B := sup_le hb inf_le_right
  have nba : (A₀.subgroupOf A').Normal := (normal_subgroupOf_iff_le_normalizer le_sup_left).mpr
    (sup_le le_normalizer na)
  have nbb : (B₀.subgroupOf B').Normal := (normal_subgroupOf_iff_le_normalizer le_sup_left).mpr
    (sup_le le_normalizer nb)
  refine ⟨le_sup_left,le_sup_left,nba,nbb,le_antisymm (inf_le_inf ca cb) ?_,?_,?_⟩
  · exact le_inf le_sup_right le_sup_right
  · apply le_antisymm (inf_le_inf_left A₀ cb)
    exact le_inf inf_le_left ((leftOverlapContained A A₀ B ha).trans le_sup_right)
  · apply le_antisymm (inf_le_inf_right B₀ ca)
    exact le_inf ((rightOverlapContained A B B₀ hb).trans le_sup_right) inf_le_right

theorem butterflyExercise16WeakLemma (A A₀ B B₀ : Subgroup G) (ha : A₀ ≤ A) (hb : B₀ ≤ B)
    (na : A ⊓ B ≤ normalizer A₀) (nb : A ⊓ B ≤ normalizer B₀) :
    let C := A ⊓ B
    let V := A ⊓ B₀
    let U := A₀ ⊓ B
    let norm := butterflyNormalityForTwoWings A A₀ B B₀ ha hb na nb
    let := norm.2.2.1
    let := norm.2.2.2.1
    let := norm.2.2.2.2
    Nonempty (WingQuotient (A₀ ⊔ C) (A₀ ⊔ V) ≃* WingQuotient C (U ⊔ V)) ∧
      Nonempty (WingQuotient C (U ⊔ V) ≃* WingQuotient (B₀ ⊔ C) (B₀ ⊔ U)) := by
  intro C V U norm
  let := norm.2.2.1
  let := norm.2.2.2.1
  let := norm.2.2.2.2
  let A' := A₀ ⊔ C
  let B' := B₀ ⊔ C
  obtain ⟨ha',hb',nA,nB,hC,hU,hV⟩ := bf16Reduction A A₀ B B₀ ha hb na nb
  obtain ⟨na',nb'⟩ := butterflyOverlapNormalizers A' A₀ B' B₀ ha' hb' nA nB
  have meets := butterflyBodyMeetsBothWings A' A₀ B' B₀ ha' hb' na' nb'
  change (A' ⊓ B') ⊓ (A₀ ⊔ (A' ⊓ B₀)) = (A₀ ⊓ B') ⊔ (A' ⊓ B₀) ∧
    (A' ⊓ B') ⊓ (B₀ ⊔ (A₀ ⊓ B')) = (A₀ ⊓ B') ⊔ (A' ⊓ B₀) at meets
  rw [hC,hU,hV] at meets
  have vi := rightOverlapContained A B B₀ hb
  have ui := leftOverlapContained A A₀ B ha
  have pL := wingProductByMoving A₀ C V na vi
  have pR := wingProductByMoving B₀ C U nb ui
  exact ⟨⟨(butterflyBodyToWingByDiamond C (A₀ ⊔ C) (A₀ ⊔ V) (U ⊔ V)
    le_sup_right (sup_le_sup_left vi _) pL meets.1).symm⟩,
    ⟨butterflyBodyToWingByDiamond C (B₀ ⊔ C) (B₀ ⊔ U) (U ⊔ V)
      le_sup_right (sup_le_sup_left ui _) pR meets.2⟩⟩

theorem butterflyExercise16DroppingContainmentFails (A : Subgroup G) (h : A ≠ ⊥) :
    let A₀ : Subgroup G := ⊥
    let B : Subgroup G := ⊥
    let B₀ := A
    let C := A ⊓ B
    let K := (A₀ ⊓ B) ⊔ (A ⊓ B₀)
    C ≤ normalizer A₀ ∧ C ≤ normalizer B₀ ∧ C = ⊥ ∧ K = A ∧ ¬K ≤ C := by
  dsimp only
  simp only [inf_bot_eq,inf_idem,bot_sup_eq]
  exact ⟨bot_le,bot_le,trivial,trivial,fun le => h (le_antisymm le bot_le)⟩

end WeakButterfly

end

section

section LateNamedSymmetricFour

private def bf16TransSet : Finset BFS4 := {1,bf14}
private def bf16RightSet : Finset BFS4 := {1,bf14,bf23,bfD14}
private def bf16Trans : Subgroup BFS4 :=
  bfFiniteSubgroup bf16TransSet (by decide) (by decide) (by decide)
private def bf16Right : Subgroup BFS4 :=
  bfFiniteSubgroup bf16RightSet (by decide) (by decide) (by decide)

private theorem bf16CentralHalf : bfZQ ⊓ bfQ = bfZQ := by
  apply inf_of_le_left
  exact (by decide : ∀ x : BFS4, x ∈ bfZQSet → x ∈ bfQSet)

private theorem bf16DisjointHalves : bfZQ ⊓ bf16Trans = ⊥ := by
  ext x
  change x ∈ bfZQSet ∧ x ∈ bf16TransSet ↔ x ∈ (⊥ : Subgroup BFS4)
  rw [Subgroup.mem_bot]
  exact (by decide : ∀ x : BFS4, x ∈ bfZQSet ∧ x ∈ bf16TransSet ↔ x = 1) x

private theorem bf16NotNormal : ¬ (bf16Trans.subgroupOf bfQ).Normal := by
  intro n
  let t : bfQ := ⟨bf14,by
    change bf14 ∈ bfQSet
    decide⟩
  let r : bfQ := ⟨bfQSquareRotation,by
    change bfQSquareRotation ∈ bfQSet
    decide⟩
  have ht : t ∈ bf16Trans.subgroupOf bfQ := by
    change bf14 ∈ bf16TransSet
    decide
  have eq : ((r * t * r⁻¹ : bfQ) : BFS4) = bf23 := by decide
  have conj := n.conj_mem t ht r
  change ((r * t * r⁻¹ : bfQ) : BFS4) ∈ bf16TransSet at conj
  rw [eq] at conj
  exact (by decide : bf23 ∉ bf16TransSet) conj

private theorem bf16CentralNormalizes : bfZQ ≤ normalizer bf16Trans := by
  apply Subgroup.le_normalizer_iff.mpr
  exact (by decide : ∀ x : BFS4, x ∈ bfZQSet →
    ∀ y : BFS4, y ∈ bf16TransSet → x*y*x⁻¹ ∈ bf16TransSet)

private theorem bf16RightNamedProduct : bf16Trans ⊔ bfZQ = bf16Right := by
  apply SetLike.coe_injective
  rw [joinAsNormalizedProduct bfZQ bf16Trans bf16CentralNormalizes]
  change ((bf16TransSet : Set BFS4) * (bfZQSet : Set BFS4)) = (bf16RightSet : Set BFS4)
  rw [← bfSetProductAsSet]
  exact congrArg (fun s : Finset BFS4 => (s : Set BFS4))
    (by decide : bfSetProduct bf16TransSet bfZQSet = bf16RightSet)

theorem butterflyExercise16S4WeakButNotNormal :
    let A := bfZQ
    let B := bfQ
    let A₀ : Subgroup BFS4 := ⊥
    let B₀ := bf16Trans
    A₀ ≤ A ∧ B₀ ≤ B ∧ A ⊓ B ≤ normalizer A₀ ∧ A ⊓ B ≤ normalizer B₀ ∧
    ¬ (B₀.subgroupOf B).Normal ∧
    BF11Config A A₀ B B₀ = (bfZQ,⊥,bfZQ,⊥,bf16Right,bf16Trans) ∧
    Nat.card (bfZQ ⧸ (⊥ : Subgroup bfZQ)) = 2 ∧
    Nat.card (bf16Right ⧸ bf16Trans.subgroupOf bf16Right) = 2 := by
  dsimp only
  have hb : bf16Trans ≤ bfQ := (by decide : ∀ x : BFS4, x ∈ bf16TransSet → x ∈ bfQSet)
  have he : BF11Config bfZQ ⊥ bfQ bf16Trans = (bfZQ,⊥,bfZQ,⊥,bf16Right,bf16Trans) := by
    simp [BF11Config,wingTop,wingBottom,bf16CentralHalf,bf16DisjointHalves,bf16RightNamedProduct]
  have twoZQ : Nat.card bfZQ = 2 := by
    change Nat.card bfZQSet = _
    rw [Nat.card_eq_fintype_card,Fintype.card_coe]
    decide
  have twoTrans : Nat.card bf16Trans = 2 := by
    change Nat.card bf16TransSet = _
    rw [Nat.card_eq_fintype_card,Fintype.card_coe]
    decide
  have fourRight : Nat.card bf16Right = 4 := by
    change Nat.card bf16RightSet = _
    rw [Nat.card_eq_fintype_card,Fintype.card_coe]
    decide
  refine ⟨bot_le,hb,?_,?_,bf16NotNormal,he,?_,?_⟩
  · rw [normalizer_eq_top]
    exact le_top
  · rw [bf16CentralHalf]
    exact bf16CentralNormalizes
  · rw [← Subgroup.index_eq_card, Subgroup.index_bot, twoZQ]
  · have leTR : bf16Trans ≤ bf16Right := bf16RightNamedProduct ▸ le_sup_left
    rw [bfRelativeCard _ _ leTR,fourRight,twoTrans]

theorem butterflyExercise16S4RightCoset :
    ({bfD14} : Set BFS4) * (bf16Trans : Set BFS4) = {bfD14,bf23} := by
  have left : (({bfD14} : Finset BFS4) : Set BFS4) = {bfD14} := by simp
  have right : (({bfD14,bf23} : Finset BFS4) : Set BFS4) = {bfD14,bf23} := by simp
  rw [← left,← right]
  change (({bfD14} : Finset BFS4) : Set BFS4) * (bf16TransSet : Set BFS4) = _
  rw [← bfSetProductAsSet]
  exact congrArg (fun s : Finset BFS4 => (s : Set BFS4)) (by decide :
    bfSetProduct {bfD14} bf16TransSet = {bfD14,bf23})

private theorem bf17FixDisjoint : bfV ⊓ bfFix4 = ⊥ := by
  ext x
  change x ∈ bfVSet ∧ x ∈ bfFix4Set ↔ x ∈ (⊥ : Subgroup BFS4)
  rw [Subgroup.mem_bot]
  exact (by decide : ∀ x : BFS4, x ∈ bfVSet ∧ x ∈ bfFix4Set ↔ x=1) x

private theorem bf17FixNotAbelian : ¬ IsMulCommutative bfFix4 := by
  intro h
  let x : bfFix4 := ⟨bf12,by
    change bf12 ∈ bfFix4Set
    decide⟩
  let y : bfFix4 := ⟨bf23,by
    change bf23 ∈ bfFix4Set
    decide⟩
  exact (by decide : bf12 * bf23 ≠ bf23 * bf12)
    (congrArg (fun z : bfFix4 => (z : BFS4)) (h.is_comm.comm x y))

theorem butterflyExercise17S4NonabelianWitness :
    BF11Config (⊤ : Subgroup BFS4) bfV bfFix4 ⊥ = (bfFix4,⊥,⊤,bfV,bfFix4,⊥) ∧
    bfV.Normal ∧ bfV ≠ ⊥ ∧ bfFix4 ≠ ⊤ ∧ ¬ IsMulCommutative bfFix4 := by
  have nV := bfVNormalInS4
  let : bfV.Normal := nV
  have nv : bfFix4 ≤ normalizer bfV := by rw [normalizer_eq_top]; exact le_top
  have union : bfV ⊔ bfFix4 = ⊤ := by
    apply SetLike.coe_injective
    rw [joinAsNormalizedProduct bfFix4 bfV nv,bfSignFullProduct]
    rfl
  have hv : bfV ≠ ⊥ := by
    intro eq
    exact (by decide : bfD14 ≠ 1) (Subgroup.mem_bot.mp (eq ▸ (by change bfD14 ∈ bfVSet; decide)))
  have hp : bfFix4 ≠ ⊤ := by
    intro eq
    have ne : bf14 ∉ bfFix4 := by
      change bf14 ∉ bfFix4Set
      decide
    exact ne (eq.symm ▸ Subgroup.mem_top bf14)
  exact ⟨by simp [BF11Config,wingTop,wingBottom,bf17FixDisjoint,union],
    nV,hv,hp,bf17FixNotAbelian⟩

end LateNamedSymmetricFour

end

section

section NoSecondBottom

private theorem bf17SmallGroup {Q : Type*} [Group Q] [Finite Q] (bound : Nat.card Q ≤ 5) :
    IsMulCommutative Q := by
  have pos := Nat.card_pos (α := Q)
  have prime (p : ℕ) (hp : p.Prime) (card : Nat.card Q = p) : IsMulCommutative Q := by
    let : Fact p.Prime := ⟨hp⟩
    exact (isCyclic_of_prime_card card).isMulCommutative
  rcases (show Nat.card Q = 1 ∨ Nat.card Q = 2 ∨ Nat.card Q = 3 ∨
      Nat.card Q = 4 ∨ Nat.card Q = 5 by omega) with one | two | three | four | five
  · have : Subsingleton Q := (Nat.card_eq_one_iff_unique.mp one).1
    exact ⟨⟨fun _ _ => Subsingleton.elim _ _⟩⟩
  · exact prime 2 (by decide) two
  · exact prime 3 (by decide) three
  · by_cases gen : ∃ x : Q, orderOf x = 4
    · obtain ⟨x,hx⟩ := gen
      have powers : zpowers x = ⊤ := (zpowers x).eq_top_of_card_eq (by rw [Nat.card_zpowers,hx,four])
      exact (isCyclic_iff_exists_zpowers_eq_top.mpr ⟨x,powers⟩).isMulCommutative
    · have sq (x : Q) : x^2 = 1 := by
        have d := orderOf_dvd_natCard x
        rw [four] at d
        have options : orderOf x = 1 ∨ orderOf x = 2 ∨ orderOf x = 4 := by
          have tested : ∀ i : Fin 5, i.val ∣ 4 → i.val = 1 ∨ i.val = 2 ∨ i.val = 4 := by decide
          exact tested ⟨orderOf x, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) d)⟩ d
        rcases options with one | two | four
        · exact orderOf_dvd_iff_pow_eq_one.mp (by rw [one]; decide)
        · exact orderOf_dvd_iff_pow_eq_one.mp (by rw [two])
        · exact (gen ⟨x,four⟩).elim
      have inv (x : Q) : x⁻¹ = x := ((mul_eq_one_iff_eq_inv).mp (by simpa only [pow_two] using sq x)).symm
      exact ⟨⟨fun x y => calc
        x*y = (x*y)⁻¹ := (inv (x*y)).symm
        _ = y⁻¹*x⁻¹ := mul_inv_rev _ _
        _ = y*x := by rw [inv x,inv y]⟩⟩
  · exact prime 5 (by decide) five

private theorem bf17KleinSize : Nat.card bfV = 4 := by
  change Nat.card bfVSet = _
  rw [Nat.card_eq_fintype_card,Fintype.card_coe]
  decide

private theorem bf17KleinContainedInAlt : bfV ≤ bfS4Alt :=
  (by decide : ∀ x : BFS4, x ∈ bfVSet → x.sign = 1)

private theorem bf17AltSize : Nat.card bfS4Alt = 12 :=
  alternatingGroup.card_of_card_eq_four (by simp)

private theorem bf17AmbientSize : Nat.card BFS4 = 24 := by
  rw [Nat.card_perm,Nat.card_fin]
  decide

private theorem bf17Normals (A : Subgroup BFS4) (h : A.Normal) :
    A = ⊥ ∨ A = bfV ∨ A = bfS4Alt ∨ A = ⊤ :=
  (Arche.Lessons.Cosets.NormalSubgroups.symmetricFourNormalSubgroupsByClassSizes A).mp h

private theorem bf17Card12 (A : Subgroup BFS4) (h : Nat.card A = 12) : A = bfS4Alt := by
  have idx : A.index = 2 := by
    have := A.index_mul_card
    rw [h,bf17AmbientSize] at this
    omega
  rcases bf17Normals A (normal_of_index_eq_two idx) with p | p | p | p
  · simp [p] at h
  · rw [p,bf17KleinSize] at h
    omega
  · exact p
  · rw [p,card_top,bf17AmbientSize] at h
    omega

private theorem bf17NoNormalOrder2InAlt (D : Subgroup bfS4Alt) (hn : D.Normal) :
    Nat.card D ≠ 2 := by
  intro card
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' (G := D) 2 (by rw [card])
  have power : (x : D)^2 = 1 := hx ▸ pow_orderOf_eq_one x
  have ne : (x : D) ≠ 1 := by
    intro eq
    simp [eq] at hx
  let c : bfS4Alt := ⟨bfCycle,by
    change bfCycle.sign = 1
    decide⟩
  let y : D := ⟨c * (x : bfS4Alt) * c⁻¹,hn.conj_mem x x.property c⟩
  have tx : ((x : bfS4Alt) : BFS4)^2 = 1 :=
    congrArg (fun z : D => ((z : bfS4Alt) : BFS4)) power
  have nx : ((x : bfS4Alt) : BFS4) ≠ 1 := fun e => ne (Subtype.ext (Subtype.ext e))
  have sx : ((x : bfS4Alt) : BFS4).sign = 1 := (x : bfS4Alt).property
  have other : y ≠ x := by
    intro e
    have ex := congrArg (fun z : D => ((z : bfS4Alt) : BFS4)) e
    exact (by decide : ∀ u : BFS4, u.sign = 1 → u*u = 1 → u ≠ 1 →
      bfCycle*u*bfCycle⁻¹ ≠ u) _ sx (by simpa only [pow_two] using tx) nx ex
  have yne : y ≠ 1 := by
    intro e
    have ey := congrArg (fun z : D => ((z : bfS4Alt) : BFS4)) e
    change bfCycle * ((x : bfS4Alt) : BFS4) * bfCycle⁻¹ = 1 at ey
    apply nx
    calc
      _ = bfCycle⁻¹ * (bfCycle * ((x : bfS4Alt) : BFS4) * bfCycle⁻¹) * bfCycle := by group
      _ = 1 := by rw [ey]; simp
  have three : Nat.card ({1,x,y} : Finset D) = 3 := by
    classical
    rw [Nat.card_eq_fintype_card,Fintype.card_coe]
    have hx' : (1 : D) ≠ x := ne.symm
    have hy' : (1 : D) ≠ y := yne.symm
    simp [hx',hy',other.symm]
  have bound : Nat.card ({1,x,y} : Finset D) ≤ Nat.card D :=
    Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  omega

private theorem bf17ProperCardOptions (H : Subgroup BFS4) (proper : H ≠ ⊤)
    (lower : 6 ≤ Nat.card H) : Nat.card H = 6 ∨ Nat.card H = 8 ∨ Nat.card H = 12 := by
  have d := H.card_subgroup_dvd_card
  rw [bf17AmbientSize] at d
  have top : Nat.card H ≠ 24 := fun e => proper (H.eq_top_of_card_eq (e.trans bf17AmbientSize.symm))
  have tested : ∀ i : Fin 25, i.val ∣ 24 → i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨
      i.val = 4 ∨ i.val = 6 ∨ i.val = 8 ∨ i.val = 12 ∨ i.val = 24 := by decide
  have opts : Nat.card H = 1 ∨ Nat.card H = 2 ∨ Nat.card H = 3 ∨ Nat.card H = 4 ∨
      Nat.card H = 6 ∨ Nat.card H = 8 ∨ Nat.card H = 12 ∨ Nat.card H = 24 :=
    tested ⟨Nat.card H,Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) d)⟩ d
  omega

private theorem bf17ProperOvergroupIsWhole (C A : Subgroup BFS4) (h : C < A)
    (bound : 6 ≤ Nat.card C) : A = ⊤ := by
  have inc : C ≤ A := h.le
  have size := C.relIndex_mul_card (K := A)
  rw [inf_of_le_left inc] at size
  have index : 2 ≤ C.relIndex A := by
    have ne : C.relIndex A ≠ 1 := fun eq => h.ne (Subgroup.relIndex_eq_one.mp eq |> le_antisymm inc)
    exact (Subgroup.one_lt_index_of_ne_top (H := C.subgroupOf A) (by
      intro top
      exact ne (Subgroup.index_eq_one.mpr top)))
  have two := Nat.mul_le_mul_right (Nat.card C) index
  rw [size] at two
  by_contra ht
  rcases bf17ProperCardOptions A ht (by omega) with six | eight | twelve
  · omega
  · omega
  · have ca : Nat.card C = 6 := by omega
    have aa := bf17Card12 A twelve
    subst A
    have ca' := Nat.card_congr (Subgroup.subgroupOfEquivOfLe inc).toEquiv
    exact Arche.Lessons.Cosets.Lagrange.a4HasNoSubgroupOfOrderSix (C.subgroupOf bfS4Alt) (ca'.trans ca)

set_option maxHeartbeats 600000 in
theorem butterflyExercise17NoBothNontrivial (A A₀ B B₀ : Subgroup BFS4)
    (ha : A₀ ≤ A) (hb : B₀ ≤ B) (na : (A₀.subgroupOf A).Normal) (nb : (B₀.subgroupOf B).Normal)
    (different : A ≠ B) (hA₀ : A₀ ≠ ⊥) (hB₀ : B₀ ≠ ⊥) :
    let C := A ⊓ B
    let K := (A₀ ⊓ B) ⊔ (A ⊓ B₀)
    let n := butterflyOverlapNormalizers A A₀ B B₀ ha hb na nb
    letI := (butterflyNormalityForTwoWings A A₀ B B₀ ha hb n.1 n.2).2.2.1
    IsMulCommutative (C ⧸ K.subgroupOf C) := by
  intro C K n
  let := (butterflyNormalityForTwoWings A A₀ B B₀ ha hb n.1 n.2).2.2.1
  by_contra noncommute
  have bound : 6 ≤ Nat.card (C ⧸ K.subgroupOf C) := by
    by_contra! h
    exact noncommute (bf17SmallGroup (by omega))
  have inc : K ≤ C := sup_le (leftOverlapContained A A₀ B ha) (rightOverlapContained A B B₀ hb)
  have factor : Nat.card (C ⧸ K.subgroupOf C) * Nat.card K = Nat.card C := by
    have count := K.relIndex_mul_card (K := C)
    rw [inf_of_le_left inc] at count
    exact count
  have kpos := Nat.card_pos (α := K)
  have cq : Nat.card (C ⧸ K.subgroupOf C) ≤ Nat.card C := by
    rw [← factor]
    exact Nat.le_mul_of_pos_right _ kpos
  have proper : C ≠ ⊤ := by
    intro top
    have aa : A = ⊤ := top_unique (top ▸ (inf_le_left : C ≤ A))
    have bb : B = ⊤ := top_unique (top ▸ (inf_le_right : C ≤ B))
    exact different (aa.trans bb.symm)
  have cbound := bound.trans cq
  have options := bf17ProperCardOptions C proper cbound
  have kbot : K = ⊥ := by
    by_contra hn
    have ktwo : 2 ≤ Nat.card K := by
      have strict := Subgroup.card_lt_of_lt (bot_lt_iff_ne_bot.mpr hn)
      rw [Subgroup.card_bot] at strict
      exact Nat.succ_le_of_lt strict
    have lower := Nat.mul_le_mul bound ktwo
    rw [factor] at lower
    have twelve : Nat.card C = 12 := by omega
    have two : Nat.card K = 2 := by
      have low := Nat.mul_le_mul_right (Nat.card K) bound
      rw [factor,twelve] at low
      omega
    have alt := bf17Card12 C twelve
    have hk : Nat.card (K.subgroupOf C) = 2 :=
      (Nat.card_congr (Subgroup.subgroupOfEquivOfLe inc).toEquiv).trans two
    exact bf17NoNormalOrder2InAlt (K.subgroupOf bfS4Alt) (alt ▸ (inferInstance : (K.subgroupOf C).Normal)) (alt ▸ hk)
  by_cases aTop : A = ⊤
  · have contained : B₀ ≤ K := by
      change B₀ ≤ (A₀ ⊓ B) ⊔ (A ⊓ B₀)
      rw [aTop,top_inf_eq]
      exact le_sup_right
    exact hB₀ (le_antisymm (kbot ▸ contained) bot_le)
  · have cA : C = A := le_antisymm inf_le_left (by
      by_contra hn
      exact aTop (bf17ProperOvergroupIsWhole C A (lt_of_le_of_ne inf_le_left (fun e => hn e.ge)) cbound))
    have cB : C < B := lt_of_le_of_ne inf_le_right (fun e => different (cA.symm.trans e))
    have bTop := bf17ProperOvergroupIsWhole C B cB cbound
    have contained : A₀ ≤ K := by
      change A₀ ≤ (A₀ ⊓ B) ⊔ (A ⊓ B₀)
      rw [bTop,inf_top_eq]
      exact le_sup_left
    exact hA₀ (le_antisymm (kbot ▸ contained) bot_le)

end NoSecondBottom

end

end Arche.Lessons.Homomorphisms.Butterfly
