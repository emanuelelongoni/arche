import Mathlib
import Arche.Lessons.Cosets.DedekindLaw
import Arche.Lessons.Cosets.Lagrange
import Arche.Lessons.Foundations.MixedSheet
import Arche.Lessons.Homomorphisms.Automorphisms
import Arche.Lessons.Homomorphisms.CharacteristicSubgroups
import Arche.Lessons.Homomorphisms.MapsFromCyclic
import Arche.Lessons.Homomorphisms.SimpleGroups
import Arche.Lessons.Products.ChineseRemainder
import Arche.Lessons.Products.InternalDirectProduct
import Arche.Lessons.Products.InternalSemidirectProducts
import Arche.Lessons.Products.SemidirectProducts
import Mathlib.Data.Dyadic.Basic

open scoped Pointwise MatrixGroups

namespace Arche.Lessons.Products.ComplementsAndSplitting

section

open Arche.Lessons.Products.InternalSemidirectProducts

section Sections

variable {G : Type*} [Group G] (N : Subgroup G) [N.Normal]

def complementCondition (H : Subgroup G) : Prop :=
  internalFactorises N H ∧ N ⊓ H = ⊥

def homomorphicQuotientSection (s : (G ⧸ N) →* G) : Prop :=
  (QuotientGroup.mk' N).comp s = MonoidHom.id _

theorem complementByTransversal (H : Subgroup G) :
    complementCondition N H ↔ Function.Bijective ((QuotientGroup.mk' N).comp H.subtype) := by
  let q := QuotientGroup.mk' N
  constructor
  · rintro ⟨prod,meet⟩
    constructor
    · intro a b eq
      change q (a : G) = q (b : G) at eq
      have same : q ((b : G)*(a : G)⁻¹) = 1 := by rw [map_mul,map_inv,eq,mul_inv_cancel]
      have both : (b : G)*(a : G)⁻¹ ∈ N ⊓ H :=
        ⟨(QuotientGroup.eq_one_iff _).mp same, H.mul_mem b.property (H.inv_mem a.property)⟩
      rw [meet, Subgroup.mem_bot] at both
      exact Subtype.ext (mul_inv_eq_one.mp both).symm
    · intro x
      obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective N x
      obtain ⟨n,h,rfl⟩ := prod g
      have qn : q (n : G) = 1 := (QuotientGroup.eq_one_iff _).mpr n.property
      refine ⟨h,?_⟩
      change q (h : G) = q ((n : G)*(h : G))
      rw [map_mul,qn,one_mul]
  · rintro ⟨injective,onto⟩
    constructor
    · intro g
      obtain ⟨h,eq⟩ := onto (q g)
      change q (h : G) = q g at eq
      have qn : q (g*(h : G)⁻¹) = 1 := by rw [map_mul,map_inv,eq,mul_inv_cancel]
      exact ⟨⟨g*(h : G)⁻¹,(QuotientGroup.eq_one_iff _).mp qn⟩,h,inv_mul_cancel_right g h⟩
    · apply bot_unique
      intro g hg
      let h : H := ⟨g,hg.2⟩
      have qh : q (h : G) = q ((1 : H) : G) :=
        ((QuotientGroup.eq_one_iff _).mpr hg.1).trans q.map_one.symm
      have he : h = 1 := injective qh
      exact Subgroup.mem_bot.mpr (congrArg Subtype.val he)

/-- Proof A inverts the quotient map restricted to the unique representative subgroup. -/
noncomputable def complementIsoByTransversal (H : Subgroup G) (comp : complementCondition N H) :
    H ≃* G ⧸ N :=
  MulEquiv.ofBijective ((QuotientGroup.mk' N).comp H.subtype) ((complementByTransversal N H).mp comp)

noncomputable def complementSectionByInversion (H : Subgroup G) (comp : complementCondition N H) :
    (G ⧸ N) →* G :=
  H.subtype.comp (complementIsoByTransversal N H comp).symm.toMonoidHom

theorem complementSectionByInversion_section (H : Subgroup G) (comp : complementCondition N H) :
    homomorphicQuotientSection N (complementSectionByInversion N H comp) := by
  ext x
  exact MulEquiv.apply_symm_apply (complementIsoByTransversal N H comp) x

theorem complementSectionByInversion_range (H : Subgroup G) (comp : complementCondition N H) :
    (complementSectionByInversion N H comp).range = H := by
  ext g
  constructor
  · rintro ⟨x,rfl⟩
    exact ((complementIsoByTransversal N H comp).symm x).property
  · intro hm
    let h : H := ⟨g,hm⟩
    exact ⟨complementIsoByTransversal N H comp h,
      congrArg Subtype.val ((complementIsoByTransversal N H comp).symm_apply_apply h)⟩

theorem complementSectionInjective (s : (G ⧸ N) →* G) (sec : homomorphicQuotientSection N s) :
    Function.Injective s := by
  intro x y he
  have eq := congrArg (QuotientGroup.mk' N) he
  exact (DFunLike.congr_fun sec x).symm.trans (eq.trans (DFunLike.congr_fun sec y))

theorem complementFromSectionByCosets (s : (G ⧸ N) →* G) (sec : homomorphicQuotientSection N s) :
    complementCondition N s.range := by
  apply (complementByTransversal N s.range).mpr
  constructor
  · rintro ⟨_,⟨x,rfl⟩⟩ ⟨_,⟨y,rfl⟩⟩ eq
    have same : x = y := (DFunLike.congr_fun sec x).symm.trans (eq.trans (DFunLike.congr_fun sec y))
    exact Subtype.ext (congrArg s same)
  · intro x
    exact ⟨⟨s x,⟨x,rfl⟩⟩,DFunLike.congr_fun sec x⟩

theorem complementSectionDeterminedByRange (H : Subgroup G) (comp : complementCondition N H)
    (s : (G ⧸ N) →* G) (sec : homomorphicQuotientSection N s) (image : s.range = H) :
    s = complementSectionByInversion N H comp := by
  apply DFunLike.ext
  intro x
  let sx : H := ⟨s x,image ▸ (show s x ∈ s.range from ⟨x,rfl⟩)⟩
  have equ : complementIsoByTransversal N H comp sx = x := DFunLike.congr_fun sec x
  exact congrArg Subtype.val (((complementIsoByTransversal N H comp).symm_apply_apply sx).symm.trans
    (congrArg (complementIsoByTransversal N H comp).symm equ))

/-- Proof B forms s ∘ π, then uses the idempotent splitting criterion. -/
theorem complementFromSectionByIdempotent (s : (G ⧸ N) →* G) (sec : homomorphicQuotientSection N s) :
    complementCondition N s.range := by
  let q := QuotientGroup.mk' N
  let r := s.comp q
  have atSec (x : G ⧸ N) : q (s x) = x := DFunLike.congr_fun sec x
  have idem : r.comp r = r := by
    ext g
    change s (q (s (q g))) = s (q g)
    rw [atSec]
  have ker : r.ker = N := by
    ext x
    change s (q x) = 1 ↔ x ∈ N
    constructor
    · intro hx
      have fixed := atSec (q x)
      rw [hx,map_one] at fixed
      exact (QuotientGroup.eq_one_iff _).mp fixed.symm
    · intro hx
      have qx : q x = 1 := (QuotientGroup.eq_one_iff _).mpr hx
      rw [qx,map_one]
  have image : r.range = s.range := by
    ext x
    constructor
    · rintro ⟨g,eq⟩
      exact ⟨q g,eq⟩
    · rintro ⟨y,eq⟩
      obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective N y
      exact ⟨g,eq⟩
  have split := (internalFactorsByRetraction r idem).2
  rw [ker,image] at split
  exact ⟨split.2,split.1⟩

noncomputable def complementSectionByIdempotent (H : Subgroup G)
    (comp : complementCondition N H) : (G ⧸ N) →* G := by
  let r := internalRetraction N H comp.1 comp.2
  have ker : r.ker = N := (internalRetraction_properties N H comp.1 comp.2).1
  exact QuotientGroup.lift N r (le_of_eq ker.symm)

theorem complementSectionByIdempotent_section (H : Subgroup G) (comp : complementCondition N H) :
    homomorphicQuotientSection N (complementSectionByIdempotent N H comp) := by
  let q := QuotientGroup.mk' N
  apply DFunLike.ext
  intro x
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective N x
  obtain ⟨n,h,rfl⟩ := comp.1 g
  change q (internalRetraction N H comp.1 comp.2 ((n : G)*(h : G))) = q ((n : G)*(h : G))
  rw [internalRetraction_onFactors, map_mul]
  have eq : q (n : G) = 1 := (QuotientGroup.eq_one_iff _).mpr n.property
  rw [eq,one_mul]

theorem complementSectionByIdempotent_range (H : Subgroup G) (comp : complementCondition N H) :
    (complementSectionByIdempotent N H comp).range = H := by
  let r := internalRetraction N H comp.1 comp.2
  have rRange : r.range = H := (internalRetraction_properties N H comp.1 comp.2).2.1
  refine Eq.trans ?_ rRange
  ext g
  constructor
  · rintro ⟨x,eq⟩
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective N x
    exact ⟨x,eq⟩
  · rintro ⟨x,eq⟩
    exact ⟨QuotientGroup.mk' N x,eq⟩

end Sections

end

section

open Arche.Lessons.Products.InternalSemidirectProducts

section Conjugacy

variable {G : Type*} [Group G] (N : Subgroup G) [N.Normal]

def subgroupConjugate (H : Subgroup G) (g : G) : Subgroup G :=
  H.map (MulAut.conj g).toMonoidHom

noncomputable def complementsIsoViaQuotient {H K : Subgroup G}
    (h : complementCondition N H) (k : complementCondition N K) : H ≃* K :=
  (complementIsoByTransversal N H h).trans (complementIsoByTransversal N K k).symm

theorem conjugateOfComplement {H : Subgroup G} (comp : complementCondition N H) (g : G) :
    complementCondition N (subgroupConjugate H g) := by
  let c := (MulAut.conj g).toMonoidHom
  have preserveN : N.map c = N := (Subgroup.normal_iff_map_conj_eq.mp ‹N.Normal›) g
  constructor
  · intro x
    obtain ⟨y,rfl⟩ := (MulAut.conj g).surjective x
    obtain ⟨n,h,rfl⟩ := comp.1 y
    have inN : c n ∈ N := (SetLike.ext_iff.mp preserveN (c n)).mp ⟨n,n.property,rfl⟩
    refine ⟨⟨c n,inN⟩,⟨c h,⟨h,h.property,rfl⟩⟩,?_⟩
    exact (c.map_mul _ _).symm
  · unfold subgroupConjugate
    change N ⊓ H.map c = ⊥
    nth_rw 1 [← preserveN]
    rw [← Subgroup.map_inf _ _ _ (MulAut.conj g).injective,comp.2,Subgroup.map_bot]

theorem subgroupConjugateByMember (H : Subgroup G) (h : H) :
    subgroupConjugate H h = H := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact H.mul_mem (H.mul_mem h.property hy) (H.inv_mem h.property)
  · intro hx
    refine ⟨(h : G)⁻¹*x*(h : G),H.mul_mem (H.mul_mem (H.inv_mem h.property) hx) h.property,?_⟩
    change (h : G)*((h : G)⁻¹*x*(h : G))*(h : G)⁻¹ = x
    group

theorem subgroupConjugateComposite (H : Subgroup G) (x y : G) :
    subgroupConjugate H (x*y) = subgroupConjugate (subgroupConjugate H y) x := by
  unfold subgroupConjugate
  rw [Subgroup.map_map]
  apply congrArg (H.map)
  ext z
  change (x*y)*z*(x*y)⁻¹ = x*(y*z*y⁻¹)*x⁻¹
  group

omit [N.Normal] in
theorem complementConjugateByNormalPart {H : Subgroup G} (comp : complementCondition N H)
    (g : G) : ∃ n : N, subgroupConjugate H g = subgroupConjugate H n := by
  obtain ⟨n,h,rfl⟩ := comp.1 g
  exact ⟨n,by rw [subgroupConjugateComposite,subgroupConjugateByMember]⟩

omit [N.Normal] in
theorem complementsConjugateIffByNormal {H K : Subgroup G} (comp : complementCondition N H) :
    (∃ g : G, subgroupConjugate H g = K) ↔ (∃ n : N, subgroupConjugate H n = K) := by
  constructor
  · rintro ⟨g,rfl⟩
    obtain ⟨n,eq⟩ := complementConjugateByNormalPart N comp g
    exact ⟨n,eq.symm⟩
  · exact fun ⟨n,eq⟩ => ⟨n,eq⟩

end Conjugacy

end

section

section Crossed

variable {N H : Type*} [Group N] [Group H] (φ : H →* MulAut N)

def isCrossed (d : H → N) : Prop := ∀ h k, d (h*k) = d h * φ h (d k)

theorem crossedAtOne {d : H → N} (cross : isCrossed φ d) : d 1 = 1 := by
  have eq := cross 1 1
  rw [one_mul, map_one] at eq
  change d 1 = d 1 * d 1 at eq
  exact (mul_left_cancel (show d 1 * 1 = d 1 * d 1 from (mul_one _).trans eq)).symm

theorem crossedAtInverse {d : H → N} (cross : isCrossed φ d) (h : H) :
    d h⁻¹ = φ h⁻¹ (d h)⁻¹ := by
  have eq := cross h⁻¹ h
  rw [inv_mul_cancel, crossedAtOne φ cross] at eq
  rw [map_inv]
  exact eq_inv_of_mul_eq_one_left eq.symm

def crossedPrincipal (n : N) (h : H) : N := n * (φ h n)⁻¹

theorem crossedPrincipal_isCrossed (n : N) : isCrossed φ (crossedPrincipal φ n) := by
  intro h k
  unfold crossedPrincipal
  rw [map_mul φ, MulAut.mul_apply, map_mul, map_inv]
  simp only [mul_assoc, inv_mul_cancel_left]

theorem crossedTrivialAction (trivial : ∀ h n, φ h n = n) (d : H → N) :
    isCrossed φ d ↔ ∀ h k, d (h*k) = d h*d k := by
  unfold isCrossed
  simp only [trivial]

local notation "S" => N ⋊[φ] H

def crossedGraphPoint (d : H → N) (h : H) : S := ⟨d h,h⟩

def crossedGraphSet (d : H → N) : Set S := Set.range (crossedGraphPoint φ d)

theorem crossedGraphPoint_multiply (d : H → N) (h k : H) :
    crossedGraphPoint φ d h * crossedGraphPoint φ d k =
      (⟨d h*φ h (d k),h*k⟩ : S) := rfl

theorem crossedGraphClosedUnderMul (d : H → N) :
    (∀ x ∈ crossedGraphSet φ d, ∀ y ∈ crossedGraphSet φ d, x*y ∈ crossedGraphSet φ d) ↔
      isCrossed φ d := by
  constructor
  · intro closure h k
    obtain ⟨l,e⟩ := closure _ ⟨h,rfl⟩ _ ⟨k,rfl⟩
    have right : l=h*k := congrArg SemidirectProduct.right e
    subst l
    exact congrArg SemidirectProduct.left e
  · intro cross
    rintro _ ⟨h,rfl⟩ _ ⟨k,rfl⟩
    refine ⟨h*k,?_⟩
    rw [crossedGraphPoint_multiply]
    exact SemidirectProduct.ext (cross h k) rfl

/-- Proof A checks multiplication, identity and inverses in the graph. -/
def crossedGraphSubgroup (d : H → N) (cross : isCrossed φ d) : Subgroup S where
  carrier := crossedGraphSet φ d
  one_mem' := ⟨1, SemidirectProduct.ext (crossedAtOne φ cross) rfl⟩
  mul_mem' := fun hx hy => (crossedGraphClosedUnderMul φ d).mpr cross _ hx _ hy
  inv_mem' := by
    rintro _ ⟨h,rfl⟩
    exact ⟨h⁻¹,SemidirectProduct.ext (crossedAtInverse φ cross h) rfl⟩

theorem crossedGraphProjectionBijective (d : H → N) (cross : isCrossed φ d) :
    Function.Bijective ((SemidirectProduct.rightHom : S →* H).comp
      (crossedGraphSubgroup φ d cross).subtype) := by
  constructor
  · rintro ⟨_,⟨h,rfl⟩⟩ ⟨_,⟨k,rfl⟩⟩ eq
    have same : h=k := eq
    subst k
    rfl
  · exact fun h => ⟨⟨crossedGraphPoint φ d h,⟨h,rfl⟩⟩,rfl⟩

private noncomputable def crossedChoiceFromComplement (K : Subgroup S)
    (bij : Function.Bijective ((SemidirectProduct.rightHom : S →* H).comp K.subtype)) : H → N :=
  fun h => ((MulEquiv.ofBijective _ bij).symm h : S).left

theorem crossedChoiceSet (K : Subgroup S)
    (bij : Function.Bijective ((SemidirectProduct.rightHom : S →* H).comp K.subtype)) :
    crossedGraphSet φ (crossedChoiceFromComplement φ K bij) = K := by
  let e := MulEquiv.ofBijective _ bij
  have eq (h : H) : crossedGraphPoint φ (crossedChoiceFromComplement φ K bij) h = (e.symm h : S) :=
    SemidirectProduct.ext rfl (e.apply_symm_apply h).symm
  ext x
  constructor
  · rintro ⟨h,rfl⟩
    rw [eq]
    exact (e.symm h).property
  · intro hk
    refine ⟨e ⟨x,hk⟩,?_⟩
    rw [eq,e.symm_apply_apply]

theorem crossedGraphSetInjective : Function.Injective (crossedGraphSet φ) := by
  intro d e equal
  funext h
  have member : crossedGraphPoint φ d h ∈ crossedGraphSet φ e := equal ▸ ⟨h,rfl⟩
  obtain ⟨k,hk⟩ := member
  have same : k=h := congrArg SemidirectProduct.right hk
  subst k
  exact (congrArg SemidirectProduct.left hk).symm

theorem crossedComplementUniqueGraph (K : Subgroup S)
    (bij : Function.Bijective ((SemidirectProduct.rightHom : S →* H).comp K.subtype)) :
    ∃! d : H → N, isCrossed φ d ∧ crossedGraphSet φ d = K := by
  let d := crossedChoiceFromComplement φ K bij
  have carrier : crossedGraphSet φ d = K := crossedChoiceSet φ K bij
  refine ⟨d,⟨(crossedGraphClosedUnderMul φ d).mp ?_,carrier⟩,?_⟩
  · rw [carrier]
    exact fun _ hx _ hy => K.mul_mem hx hy
  · exact fun f hf => crossedGraphSetInjective φ (hf.2.trans carrier.symm)

theorem crossedGraphConjugation (n : N) (d : H → N) (h : H) :
    SemidirectProduct.inl n * crossedGraphPoint φ d h * (SemidirectProduct.inl n)⁻¹ =
      crossedGraphPoint φ (fun k => n * d k * (φ k n)⁻¹) h := by
  rw [← map_inv]
  ext
  · change (n * φ 1 (d h)) * φ (1*h) n⁻¹ = n*d h*(φ h n)⁻¹
    rw [one_mul, map_one, map_inv]
    rfl
  · change 1*h*1 = h
    rw [one_mul,mul_one]

/-- Proof B measures the failure of multiplication in a section by a left-coordinate defect. -/
theorem crossedSectionDefect (d : H → N) (h k : H) :
    crossedGraphPoint φ d h * crossedGraphPoint φ d k * (crossedGraphPoint φ d (h*k))⁻¹ =
      SemidirectProduct.inl (d h * φ h (d k) * (d (h*k))⁻¹) := by
  apply (mul_inv_eq_iff_eq_mul).mpr
  rw [crossedGraphPoint_multiply]
  ext
  · change d h * φ h (d k) = (d h * φ h (d k) * (d (h*k))⁻¹) * φ 1 (d (h*k))
    rw [map_one]
    change _ = _ * d (h*k)
    rw [inv_mul_cancel_right]
  · change h*k = 1*(h*k)
    rw [one_mul]

theorem crossedSectionIsHomIff (d : H → N) :
    (∀ h k, crossedGraphPoint φ d (h*k) = crossedGraphPoint φ d h * crossedGraphPoint φ d k) ↔
      isCrossed φ d := by
  constructor
  · intro hom h k
    have defect := crossedSectionDefect φ d h k
    rw [← hom, mul_inv_cancel] at defect
    exact (mul_inv_eq_one.mp (congrArg SemidirectProduct.left defect).symm).symm
  · intro cross h k
    apply (mul_inv_eq_one.mp _).symm
    rw [crossedSectionDefect, cross, mul_inv_cancel, map_one]

def crossedSection (d : H → N) (cross : isCrossed φ d) : H →* S where
  toFun := crossedGraphPoint φ d
  map_one' := SemidirectProduct.ext (crossedAtOne φ cross) rfl
  map_mul' := (crossedSectionIsHomIff φ d).mpr cross

theorem crossedSectionRange (d : H → N) (cross : isCrossed φ d) :
    (crossedSection φ d cross).range = crossedGraphSubgroup φ d cross := rfl

theorem crossedSectionRightInverse (d : H → N) (cross : isCrossed φ d) :
    (SemidirectProduct.rightHom : S →* H).comp (crossedSection φ d cross) = MonoidHom.id H := rfl

theorem crossedSectionRecoversFunction (σ : H → S) (right : ∀ h, (σ h).right = h) :
    ∃! d : H → N, ∀ h, σ h = crossedGraphPoint φ d h := by
  refine ⟨fun h => (σ h).left, fun h => SemidirectProduct.ext rfl (right h), ?_⟩
  exact fun d eq => funext (fun h => (congrArg SemidirectProduct.left (eq h)).symm)

end Crossed

end

section

open Arche.Lessons.Products.SemidirectProducts

section ExternalComplements

variable {N H : Type*} [Group N] [Group H] (φ : H →* MulAut N)
local notation "S" => N ⋊[φ] H
local notation "ιN" => (SemidirectProduct.inl : N →* S)
local notation "π" => (SemidirectProduct.rightHom : S →* H)

theorem externalComplementIffUniqueProjection (K : Subgroup S) :
    complementCondition (ιN).range K ↔ Function.Bijective ((π).comp K.subtype) := by
  let : (ιN).range.Normal := semidirectBaseNormal φ
  have eq (x : S) : semidirectQuotientByBase φ (QuotientGroup.mk' (ιN).range x) = π x := rfl
  have eqMaps : (semidirectQuotientByBase φ).toMonoidHom.comp
      ((QuotientGroup.mk' (ιN).range).comp K.subtype) = (π).comp K.subtype :=
    DFunLike.ext _ _ (fun (x : K) => eq x)
  rw [complementByTransversal, ← eqMaps]
  exact ⟨fun h => (semidirectQuotientByBase φ).bijective.comp h,
    fun h => ⟨fun _ _ he => h.1 (congrArg (semidirectQuotientByBase φ) he), fun x => by
      obtain ⟨y,hy⟩ := h.2 ((semidirectQuotientByBase φ) x)
      exact ⟨y,(semidirectQuotientByBase φ).injective hy⟩⟩⟩

theorem crossedGraphIsComplement (d : H → N) (cross : isCrossed φ d) :
    complementCondition (ιN).range (crossedGraphSubgroup φ d cross) :=
  (externalComplementIffUniqueProjection φ _).mpr (crossedGraphProjectionBijective φ d cross)

theorem externalComplementUniqueCrossed (K : Subgroup S)
    (comp : complementCondition (ιN).range K) :
    ∃! d : H → N, isCrossed φ d ∧ crossedGraphSet φ d = K :=
  crossedComplementUniqueGraph φ K ((externalComplementIffUniqueProjection φ K).mp comp)

theorem crossedGraphConjugationSet (n : N) (d : H → N) (cross : isCrossed φ d) :
    (↑(subgroupConjugate (crossedGraphSubgroup φ d cross) (ιN n)) : Set S) =
      crossedGraphSet φ (fun h => n * d h * (φ h n)⁻¹) := by
  ext x
  constructor
  · rintro ⟨_,⟨h,rfl⟩,rfl⟩
    exact ⟨h,(crossedGraphConjugation φ n d h).symm⟩
  · rintro ⟨h,rfl⟩
    exact ⟨crossedGraphPoint φ d h,⟨h,rfl⟩,crossedGraphConjugation φ n d h⟩

theorem crossedConjugatingFunctionIsCrossed (n : N) (d : H → N) (cross : isCrossed φ d) :
    isCrossed φ (fun h => n*d h*(φ h n)⁻¹) := by
  apply (crossedGraphClosedUnderMul φ _).mp
  rw [← crossedGraphConjugationSet φ n d cross]
  exact fun _ hx _ hy => (subgroupConjugate (crossedGraphSubgroup φ d cross) (ιN n)).mul_mem hx hy

end ExternalComplements

end

section

open Arche.Lessons.Products.SemidirectProducts

section AbelianCrossed

variable {N H : Type*} [CommGroup N] [Group H] (φ : H →* MulAut N)

def crossedHomomorphisms : Subgroup (H → N) where
  carrier := {d | isCrossed φ d}
  one_mem' := by
    intro h k
    change (1 : N) = 1 * φ h 1
    rw [map_one,mul_one]
  mul_mem' := by
    intro d e hd he h k
    change d (h*k)*e (h*k) = (d h*e h)*φ h (d k*e k)
    rw [hd h k,he h k,map_mul]
    ac_rfl
  inv_mem' := by
    intro d hd h k
    change (d (h*k))⁻¹ = (d h)⁻¹ * φ h ((d k)⁻¹)
    rw [hd h k,map_inv,mul_inv_rev,mul_comm]

def crossedPrincipalHom : N →* crossedHomomorphisms φ where
  toFun n := ⟨crossedPrincipal φ n,crossedPrincipal_isCrossed φ n⟩
  map_one' := by
    apply Subtype.ext
    funext h
    change 1 * (φ h 1)⁻¹ = 1
    rw [map_one,inv_one,mul_one]
  map_mul' n m := by
    apply Subtype.ext
    funext h
    change n*m*(φ h (n*m))⁻¹ = (n*(φ h n)⁻¹) * (m*(φ h m)⁻¹)
    rw [map_mul,mul_inv_rev]
    ac_rfl

theorem crossedPrincipalKernelCentralizes (n : N) :
    n ∈ (crossedPrincipalHom φ).ker ↔
      ∀ h : H, Commute (SemidirectProduct.inr (φ := φ) h) (SemidirectProduct.inl n) := by
  change crossedPrincipalHom φ n = 1 ↔ _
  constructor
  · intro he h
    have heAt : n*(φ h n)⁻¹ = 1 := congrFun (congrArg Subtype.val he) h
    show (SemidirectProduct.inr h : N ⋊[φ] H)*(SemidirectProduct.inl n) =
        SemidirectProduct.inl n * SemidirectProduct.inr h
    ext
    · change 1 * φ h n = n * φ 1 1
      rw [one_mul, map_one (φ 1), mul_one]
      exact (mul_inv_eq_one.mp heAt).symm
    · simp
  · intro h
    apply Subtype.ext
    funext k
    have e := congrArg SemidirectProduct.left (h k).eq
    change 1 * φ k n = n * φ 1 1 at e
    rw [one_mul, map_one (φ 1), mul_one] at e
    change n * (φ k n)⁻¹ = 1
    rw [e,mul_inv_cancel]

theorem crossedConjugatingFunction (n : N) (d : crossedHomomorphisms φ) (h : H) :
    n*d.val h*(φ h n)⁻¹ = (crossedPrincipalHom φ n * d).val h := by
  change n*d.val h*(φ h n)⁻¹ = (n*(φ h n)⁻¹)*d.val h
  ac_rfl

theorem crossedPrincipalDifference (d e : crossedHomomorphisms φ) :
    e*d⁻¹ ∈ (crossedPrincipalHom φ).range ↔
      ∃ n : N, ∀ h : H, e.val h = n*d.val h*(φ h n)⁻¹ := by
  constructor
  · rintro ⟨n,eq⟩
    refine ⟨n,fun h => ?_⟩
    have equal : e = crossedPrincipalHom φ n * d := by rw [eq,inv_mul_cancel_right]
    rw [crossedConjugatingFunction, ← equal]
  · rintro ⟨n,equal⟩
    have eq : e = crossedPrincipalHom φ n * d := by
      apply Subtype.ext
      funext h
      rw [← crossedConjugatingFunction]
      exact equal h
    exact ⟨n,by rw [eq, mul_inv_cancel_right]⟩

noncomputable def crossedPrincipalRangeIso :
    N ⧸ (crossedPrincipalHom φ).ker ≃* (crossedPrincipalHom φ).range :=
  QuotientGroup.quotientKerEquivRange (crossedPrincipalHom φ)

theorem crossedPrincipalRangeCard :
    Nat.card (crossedPrincipalHom φ).range = (crossedPrincipalHom φ).ker.index :=
  (Nat.card_congr (crossedPrincipalRangeIso φ).toEquiv).symm

def crossedComplement (d : crossedHomomorphisms φ) : Subgroup (N ⋊[φ] H) :=
  crossedGraphSubgroup φ d.val d.property

theorem crossedComplementConjugacyIffPrincipal (d e : crossedHomomorphisms φ) :
    (∃ g : N ⋊[φ] H, subgroupConjugate (crossedComplement φ d) g = crossedComplement φ e) ↔
      e*d⁻¹ ∈ (crossedPrincipalHom φ).range := by
  let base : Subgroup (N ⋊[φ] H) := (SemidirectProduct.inl : N →* N ⋊[φ] H).range
  have comp : complementCondition base (crossedComplement φ d) := crossedGraphIsComplement φ _ _
  rw [complementsConjugateIffByNormal base comp, crossedPrincipalDifference]
  constructor
  · rintro ⟨⟨_,⟨n,rfl⟩⟩,eq⟩
    refine ⟨n,?_⟩
    have same := congrArg (fun K : Subgroup (N ⋊[φ] H) => (K : Set (N ⋊[φ] H))) eq
    have dCross : isCrossed φ d.val := d.property
    have same' : crossedGraphSet φ (fun h => n*d.val h*(φ h n)⁻¹) = crossedGraphSet φ e.val :=
      (crossedGraphConjugationSet φ n d.val dCross).symm.trans same
    have pointwise := crossedGraphSetInjective φ same'
    exact fun h => (congrFun pointwise h).symm
  · rintro ⟨n,eq⟩
    refine ⟨⟨SemidirectProduct.inl n,⟨n,rfl⟩⟩,?_⟩
    apply SetLike.coe_injective
    change (↑(subgroupConjugate (crossedGraphSubgroup φ d.val d.property)
      (SemidirectProduct.inl n)) : Set (N ⋊[φ] H)) = crossedGraphSet φ e.val
    have dCross : isCrossed φ d.val := d.property
    exact (crossedGraphConjugationSet φ n d.val dCross).trans
      (congrArg (crossedGraphSet φ) (funext eq).symm)

theorem crossedComplementsSameClassIffSameQuotient (d e : crossedHomomorphisms φ) :
    (∃ g : N ⋊[φ] H, subgroupConjugate (crossedComplement φ d) g = crossedComplement φ e) ↔
      QuotientGroup.mk' (crossedPrincipalHom φ).range e =
      QuotientGroup.mk' (crossedPrincipalHom φ).range d := by
  rw [crossedComplementConjugacyIffPrincipal]
  let R := (crossedPrincipalHom φ).range
  change e*d⁻¹ ∈ R ↔ (e : crossedHomomorphisms φ ⧸ R) = (d : crossedHomomorphisms φ ⧸ R)
  simpa only [div_eq_mul_inv] using (QuotientGroup.eq_iff_div_mem (N := R) (x := e) (y := d)).symm

noncomputable def crossedClassEquivPrincipal (d : crossedHomomorphisms φ) :
    (crossedPrincipalHom φ).range ≃
      {e : crossedHomomorphisms φ // ∃ g : N ⋊[φ] H,
        subgroupConjugate (crossedComplement φ d) g = crossedComplement φ e} where
  toFun p := ⟨p.val*d, (crossedComplementConjugacyIffPrincipal φ _ _).mpr (by
    rw [mul_inv_cancel_right]
    exact p.property)⟩
  invFun e := ⟨e.val*d⁻¹,(crossedComplementConjugacyIffPrincipal φ _ _).mp e.property⟩
  left_inv p := Subtype.ext (mul_inv_cancel_right p.val d)
  right_inv e := Subtype.ext (inv_mul_cancel_right e.val d)

theorem crossedComplementClassCard (d : crossedHomomorphisms φ) :
    Nat.card {e : crossedHomomorphisms φ // ∃ g : N ⋊[φ] H,
        subgroupConjugate (crossedComplement φ d) g = crossedComplement φ e} =
      (crossedPrincipalHom φ).ker.index :=
  (Nat.card_congr (crossedClassEquivPrincipal φ d)).symm.trans (crossedPrincipalRangeCard φ)

end AbelianCrossed

end

section

open scoped Pointwise
open Arche.Lessons.Products.InternalSemidirectProducts

section Retraction

variable {G : Type*} [Group G] (N : Subgroup G)

def retractionFixes (r : G →* N) : Prop := ∀ n : N, r n = n

/-- Proof A peels off the retracted element and checks that the remainder is in the kernel. -/
theorem normalComplementOfRetraction (r : G →* N) (fix : retractionFixes N r) :
    r.ker.Normal ∧ complementCondition N r.ker := by
  refine ⟨inferInstance,?_ ,?_⟩
  · intro g
    refine ⟨r g,⟨(r g : G)⁻¹*g,?_⟩,?_⟩
    · change r ((r g : G)⁻¹ * g) = 1
      rw [map_mul,map_inv,fix (r g),inv_mul_cancel]
    · change (r g : G)*((r g : G)⁻¹*g) = g
      rw [mul_inv_cancel_left]
  · apply bot_unique
    intro x hx
    have he : r x = (⟨x,hx.1⟩ : N) := fix ⟨x,hx.1⟩
    exact Subgroup.mem_bot.mpr (congrArg Subtype.val (he.symm.trans hx.2))

noncomputable def retractionOfNormalComplement [N.Normal] (K : Subgroup G) [K.Normal]
    (comp : complementCondition N K) : G →* N :=
  internalProjectionByFactorisation K N (internalSwappedFactorisation N K comp.1) ((inf_comm _ _).trans comp.2)

theorem retractionOfNormalComplement_onFactors [N.Normal] (K : Subgroup G) [K.Normal]
    (comp : complementCondition N K) (n : N) (k : K) :
    retractionOfNormalComplement N K comp ((n : G)*(k : G)) = n := by
  let k' : K := ⟨(n : G)*(k : G)*(n : G)⁻¹,‹K.Normal›.conj_mem _ k.property n⟩
  have eq : (k' : G)*(n : G) = (n : G)*(k : G) := inv_mul_cancel_right _ _
  rw [← eq]
  exact internalProjectionByFactorisation_apply K N _ _ k' n

theorem retractionOfNormalComplement_properties [N.Normal] (K : Subgroup G) [K.Normal]
    (comp : complementCondition N K) :
    retractionFixes N (retractionOfNormalComplement N K comp) ∧
      (retractionOfNormalComplement N K comp).ker = K := by
  constructor
  · intro n
    simpa only [Subgroup.coe_one,mul_one] using retractionOfNormalComplement_onFactors N K comp n 1
  · exact internalProjectionByFactorisation_kernel K N _ _

theorem retractionDeterminedByKernel (r s : G →* N) (rFix : retractionFixes N r)
    (sFix : retractionFixes N s) (same : r.ker = s.ker) : r = s := by
  apply DFunLike.ext
  intro g
  obtain ⟨n,k,rfl⟩ := (normalComplementOfRetraction N r rFix).2.1 g
  have sk : (k : G) ∈ s.ker := by rw [← same]; exact k.property
  have rk : r k = 1 := k.property
  rw [map_mul,map_mul,rFix n,sFix n,rk,show s k = 1 from sk]

/-- Proof B embeds via the retraction and quotient, with explicit preimage n r(x)⁻¹ x. -/
noncomputable def retractionIsoByTwoCoordinates [N.Normal] (r : G →* N) (fix : retractionFixes N r) :
    G ≃* N × (G ⧸ N) := by
  let q := QuotientGroup.mk' N
  let θ := r.prod q
  apply MulEquiv.ofBijective θ
  constructor
  · apply (MonoidHom.ker_eq_bot_iff θ).mp
    apply bot_unique
    intro g hg
    have eq : (r g, q g) = (1,1) := hg
    have inN : g ∈ N := (QuotientGroup.eq_one_iff _).mp (congrArg Prod.snd eq)
    have one : r g = 1 := congrArg Prod.fst eq
    exact Subgroup.mem_bot.mpr (congrArg Subtype.val ((fix ⟨g,inN⟩).symm.trans one))
  · rintro ⟨n,c⟩
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective N c
    let m : N := n*(r x)⁻¹
    refine ⟨(m : G)*x,Prod.ext ?_ ?_⟩
    · change r ((m : G)*x) = n
      rw [map_mul,fix m]
      exact inv_mul_cancel_right n (r x)
    · change q ((m : G)*x) = q x
      have qm : q (m : G) = 1 := (QuotientGroup.eq_one_iff _).mpr m.property
      rw [map_mul,qm,one_mul]

theorem retractionIsoPullbackFactors [N.Normal] (r : G →* N) (fix : retractionFixes N r) :
    let θ := (retractionIsoByTwoCoordinates N r fix).toMonoidHom
    (MonoidHom.fst N (G ⧸ N)).ker.comap θ = r.ker ∧
      (MonoidHom.snd N (G ⧸ N)).ker.comap θ = N := by
  dsimp only
  constructor
  · rfl
  · ext x
    exact QuotientGroup.eq_one_iff x

end Retraction

end

section

open Subgroup
open Arche.Lessons.Homomorphisms.MapsFromCyclic

section InfiniteCyclic

variable {G : Type*} [Group G] (N : Subgroup G) [N.Normal] (x : G)
local notation "q" => QuotientGroup.mk' N

/-- Proof A sends the infinite cyclic quotient generator to its chosen lift. -/
noncomputable def infiniteCyclicSection (gen : zpowers (q x) = ⊤)
    (infinite : ¬ IsOfFinOrder (q x)) : (G ⧸ N) →* G :=
  (mapsEx02InfiniteCyclicPowers (q x) infinite x).comp
    ((MulEquiv.subgroupCongr gen).symm.toMonoidHom.comp
      ((Subgroup.topEquiv : (⊤ : Subgroup (G ⧸ N)) ≃* G ⧸ N).symm.toMonoidHom))

theorem infiniteCyclicSection_onPowers (gen : zpowers (q x) = ⊤)
    (infinite : ¬ IsOfFinOrder (q x)) (k : ℤ) :
    infiniteCyclicSection N x gen infinite ((q x)^k) = x^k := by
  exact mapsEx02InfiniteCyclicFormula (q x) infinite x k

theorem infiniteCyclicSection_section (gen : zpowers (q x) = ⊤)
    (infinite : ¬ IsOfFinOrder (q x)) :
    homomorphicQuotientSection N (infiniteCyclicSection N x gen infinite) := by
  apply DFunLike.ext
  intro a
  have ha : a ∈ zpowers (q x) := gen.symm ▸ mem_top a
  obtain ⟨k,rfl⟩ := mem_zpowers_iff.mp ha
  change q (infiniteCyclicSection N x gen infinite ((q x)^k)) = (q x)^k
  rw [infiniteCyclicSection_onPowers,map_zpow]

theorem infiniteCyclicSection_image (gen : zpowers (q x) = ⊤)
    (infinite : ¬ IsOfFinOrder (q x)) : (infiniteCyclicSection N x gen infinite).range = zpowers x := by
  ext g
  constructor
  · rintro ⟨a,rfl⟩
    have ha : a ∈ zpowers (q x) := gen.symm ▸ mem_top a
    obtain ⟨k,rfl⟩ := mem_zpowers_iff.mp ha
    rw [infiniteCyclicSection_onPowers]
    exact zpow_mem_zpowers x k
  · rintro ⟨k,rfl⟩
    exact ⟨(q x)^k,infiniteCyclicSection_onPowers N x gen infinite k⟩

theorem infiniteCyclicComplementBySection (gen : zpowers (q x) = ⊤)
    (infinite : ¬ IsOfFinOrder (q x)) : complementCondition N (zpowers x) := by
  rw [← infiniteCyclicSection_image N x gen infinite]
  exact complementFromSectionByCosets N _ (infiniteCyclicSection_section N x gen infinite)

/-- Proof B reads the product and intersection conditions as equations in the quotient. -/
theorem infiniteCyclicComplementByExponents (gen : zpowers (q x) = ⊤)
    (infinite : ¬ IsOfFinOrder (q x)) : complementCondition N (zpowers x) := by
  constructor
  · intro g
    have hg : q g ∈ zpowers (q x) := gen.symm ▸ mem_top _
    obtain ⟨k,eq⟩ := mem_zpowers_iff.mp hg
    have kernel : q (g*(x^k)⁻¹) = 1 := by rw [map_mul,map_inv,map_zpow,eq,mul_inv_cancel]
    exact ⟨⟨g*(x^k)⁻¹,(QuotientGroup.eq_one_iff _).mp kernel⟩,
      ⟨x^k,zpow_mem_zpowers x k⟩,inv_mul_cancel_right g (x^k)⟩
  · apply bot_unique
    intro g hg
    obtain ⟨k,rfl⟩ := mem_zpowers_iff.mp hg.2
    have eq : q (x^k) = 1 := (QuotientGroup.eq_one_iff _).mpr hg.1
    rw [map_zpow, ← orderOf_dvd_iff_zpow_eq_one, orderOf_eq_zero_iff.mpr infinite,
        Nat.cast_zero, zero_dvd_iff] at eq
    exact mem_bot.mpr (by rw [eq,zpow_zero])

theorem infiniteCyclicLiftInfinite (infinite : ¬ IsOfFinOrder (q x)) : ¬ IsOfFinOrder x :=
  by
    intro finite
    have orderZero : orderOf (q x) = 0 := orderOf_eq_zero_iff.mpr infinite
    have divides := orderOf_map_dvd q x
    rw [orderZero,zero_dvd_iff] at divides
    exact (orderOf_eq_zero_iff.mp divides) finite

theorem everyComplementOfInfiniteCyclicQuotientGeneratedByLift
    (gen : zpowers (q x) = ⊤) (K : Subgroup G) (comp : complementCondition N K) :
    ∃ y : G, q y = q x ∧ K = zpowers y := by
  let e := complementIsoByTransversal N K comp
  let y := e.symm (q x)
  refine ⟨y,e.apply_symm_apply _,?_⟩
  apply le_antisymm _ (zpowers_le.mpr y.property)
  intro k hk
  let a : K := ⟨k,hk⟩
  have ha : e a ∈ zpowers (q x) := gen.symm ▸ mem_top _
  obtain ⟨i,eq⟩ := mem_zpowers_iff.mp ha
  have he : e (y^i) = e a := by rw [map_zpow,e.apply_symm_apply,eq]
  exact ⟨i, by simpa only [Subgroup.coe_zpow] using congrArg Subtype.val (e.injective he)⟩

theorem finiteCyclicQuotientCanAlsoSplit (n : ℕ) :
    ∃ sectionMap : Multiplicative (ZMod n) →*
        Multiplicative (ZMod n) × Multiplicative ℤ,
      (MonoidHom.fst _ _).comp sectionMap = MonoidHom.id _ :=
  ⟨(MonoidHom.id _).prod (1 : Multiplicative (ZMod n) →* Multiplicative ℤ),rfl⟩

end InfiniteCyclic

end

section

open scoped Pointwise
open Arche.Lessons.Products.InternalSemidirectProducts
open Arche.Lessons.Cosets.DedekindLaw
open Arche.Lessons.Homomorphisms.SecondIsomorphism

section Intermediate

variable {G : Type*} [Group G] (N H : Subgroup G) [N.Normal]

theorem complementRestrictContainingBase (comp : complementCondition N H)
    (K : Subgroup G) (inc : N ≤ K) :
    (N.subgroupOf K).Normal ∧ complementCondition (N.subgroupOf K) (H.subgroupOf K) := by
  have product := internalIntermediateProduct N H comp.1 inc
  refine ⟨inferInstance,?_,?_⟩
  · intro k
    have mem : (k : G) ∈ (N : Set G)*((↑(H ⊓ K) : Set G)) := product.symm ▸ k.property
    obtain ⟨n,hn,h,hh,eq⟩ := Set.mem_mul.mp mem
    exact ⟨⟨⟨n,inc hn⟩,hn⟩,⟨⟨h,hh.2⟩,hh.1⟩,Subtype.ext eq⟩
  · apply bot_unique
    intro x hx
    have both : (x : G) ∈ N ⊓ H := ⟨hx.1,hx.2⟩
    rw [comp.2,Subgroup.mem_bot] at both
    exact Subgroup.mem_bot.mpr (Subtype.ext both)

theorem complementRestrictContainingComplement (comp : complementCondition N H)
    (L : Subgroup G) (inc : H ≤ L) :
    (N.subgroupOf L).Normal ∧ complementCondition (N.subgroupOf L) (H.subgroupOf L) := by
  have product : (↑(N ⊓ L) : Set G)*(H : Set G) = L := by
    rw [(dedekindByChasingAnElement H N L inc).2,
      (internalFactorisesIffFullProduct N H).mp comp.1,Set.univ_inter]
  refine ⟨inferInstance,?_,?_⟩
  · intro x
    have mem : (x : G) ∈ (↑(N ⊓ L) : Set G)*(H : Set G) := product.symm ▸ x.property
    obtain ⟨n,hn,h,hh,eq⟩ := Set.mem_mul.mp mem
    exact ⟨⟨⟨n,hn.2⟩,hn.1⟩,⟨⟨h,inc hh⟩,hh⟩,Subtype.ext eq⟩
  · apply bot_unique
    intro x hx
    have both : (x : G) ∈ N ⊓ H := ⟨hx.1,hx.2⟩
    rw [comp.2,Subgroup.mem_bot] at both
    exact Subgroup.mem_bot.mpr (Subtype.ext both)

theorem complementPassesToQuotient (comp : complementCondition N H)
    (M : Subgroup G) [M.Normal] (inc : M ≤ N) :
    let q := QuotientGroup.mk' M
    (N.map q).Normal ∧ complementCondition (N.map q) ((H ⊔ M).map q) := by
  dsimp only
  let q := QuotientGroup.mk' M
  have qonto := QuotientGroup.mk'_surjective M
  have imageEquals : (H ⊔ M).map q = H.map q := by
    apply le_antisymm _ (Subgroup.map_mono le_sup_left)
    rintro _ ⟨g,hg,rfl⟩
    change g ∈ (↑(H ⊔ M) : Set G) at hg
    rw [normalProductByProjectionIsJoin] at hg
    obtain ⟨h,hh,m,hm,rfl⟩ := Set.mem_mul.mp hg
    have qm : q m = 1 := (QuotientGroup.eq_one_iff _).mpr hm
    exact ⟨h,hh,by rw [map_mul,qm,mul_one]⟩
  refine ⟨Subgroup.Normal.map ‹N.Normal› q qonto,?_,?_⟩
  · intro x
    obtain ⟨g,rfl⟩ := qonto x
    obtain ⟨n,h,rfl⟩ := comp.1 g
    exact ⟨⟨q n,⟨n,n.property,rfl⟩⟩,⟨q h,⟨h,Subgroup.mem_sup_left h.property,rfl⟩⟩,
      (q.map_mul _ _).symm⟩
  · change N.map q ⊓ (H ⊔ M).map q = ⊥
    rw [imageEquals]
    apply bot_unique
    rintro x ⟨⟨n,hn,en⟩,⟨h,hh,eh⟩⟩
    have same : q n = q h := en.trans eh.symm
    have nInto : n⁻¹*h ∈ M := by
      apply (QuotientGroup.eq_one_iff _).mp
      change q (n⁻¹*h) = 1
      rw [map_mul,map_inv,same,inv_mul_cancel]
    have hInto : h ∈ N := by
      have prod := N.mul_mem hn (inc nInto)
      rwa [mul_inv_cancel_left] at prod
    have both : h ∈ N ⊓ H := ⟨hInto,hh⟩
    rw [comp.2,Subgroup.mem_bot] at both
    rw [both,map_one] at eh
    exact Subgroup.mem_bot.mpr eh.symm

end Intermediate

end

section

section NamedOpeningAndSymmetric

open Subgroup Equiv Equiv.Perm
open Arche.Lessons.Products.InternalSemidirectProducts
open Arche.Lessons.Products.InternalDirectProduct
open Arche.Lessons.Homomorphisms.Automorphisms
open scoped Pointwise

private theorem complementsOrderTwoMembers {G : Type*} [Group G] {x : G} (order : orderOf x=2) (g : G) :
    g ∈ Subgroup.zpowers x ↔ g=1 ∨ g=x := by
  classical
  have finite : IsOfFinOrder x := orderOf_pos_iff.mp (by omega)
  rw [finite.mem_zpowers_iff_mem_range_orderOf,order]
  constructor
  · intro hm
    obtain ⟨i,hi,eq⟩ := Finset.mem_image.mp hm
    have bound := Finset.mem_range.mp hi
    interval_cases i
    · exact Or.inl (by simpa using eq.symm)
    · exact Or.inr (by simpa using eq.symm)
  · rintro (eq|eq)
    · exact Finset.mem_image.mpr ⟨0,by decide,by simpa using eq.symm⟩
    · exact Finset.mem_image.mpr ⟨1,by decide,by simpa using eq.symm⟩

private theorem complementsOrderTwoGenerator {G : Type*} [Group G] (H : Subgroup G) (size : Nat.card H=2) :
    ∃ x : G, orderOf x=2 ∧ H=Subgroup.zpowers x := by
  have : Finite H := Nat.finite_of_card_ne_zero (by omega)
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have dvd : 2∣Nat.card H := by rw [size]
  obtain ⟨x,ord⟩ := exists_prime_orderOf_dvd_card' (G:=H) 2 dvd
  have o : orderOf (x : G)=2 := (orderOf_injective _ H.subtype_injective x).trans ord
  have same : Subgroup.zpowers (x : G)=H := by
    apply Subgroup.eq_of_le_of_card_ge (zpowers_le.mpr x.property)
    rw [size,Nat.card_zpowers,o]
  exact ⟨x,o,same.symm⟩

abbrev ComplementsNamedC4 := InternalSemiNamedC 4

def complementsNamedC4Gen : ComplementsNamedC4 := Multiplicative.ofAdd 1

private instance complementsNamedC4Normal : internalSemiC4Mid.Normal := inferInstance

private theorem complementsNamedC4MidMembership (g : ComplementsNamedC4) :
    g∈internalSemiC4Mid ↔ g=1 ∨ g=complementsNamedC4Gen^2 := by
  change g∈Subgroup.zpowers (complementsNamedC4Gen^2) ↔ _
  apply complementsOrderTwoMembers
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact orderOf_eq_prime (by decide) (by decide)

theorem complementsNamedC4Cosets (g : ComplementsNamedC4) :
    (QuotientGroup.mk g : ComplementsNamedC4 ⧸ internalSemiC4Mid) = 1 ↔ g=1 ∨ g=complementsNamedC4Gen^2 :=
  (QuotientGroup.eq_one_iff g).trans (complementsNamedC4MidMembership g)

theorem complementsNamedC4OtherCoset (g : ComplementsNamedC4) :
    (QuotientGroup.mk g : ComplementsNamedC4 ⧸ internalSemiC4Mid) = QuotientGroup.mk complementsNamedC4Gen ↔
      g=complementsNamedC4Gen ∨ g=complementsNamedC4Gen^3 := by
  show QuotientGroup.mk' internalSemiC4Mid g = QuotientGroup.mk' internalSemiC4Mid complementsNamedC4Gen ↔ _
  rw [← div_eq_one,← map_div]
  change ((QuotientGroup.mk (g/complementsNamedC4Gen) : ComplementsNamedC4 ⧸ internalSemiC4Mid)=1) ↔ _
  rw [complementsNamedC4Cosets]
  exact (by decide : ∀ g : ComplementsNamedC4,
    g/complementsNamedC4Gen=1 ∨ g/complementsNamedC4Gen=complementsNamedC4Gen^2 ↔
      g=complementsNamedC4Gen ∨ g=complementsNamedC4Gen^3) g

theorem complementsNamedC4SquareAndOrder :
    complementsNamedC4Gen^2=(complementsNamedC4Gen^3)^2 ∧
    complementsNamedC4Gen^2≠1 ∧ complementsNamedC4Gen^2≠complementsNamedC4Gen ∧
    complementsNamedC4Gen^2≠complementsNamedC4Gen^3 ∧
    orderOf complementsNamedC4Gen=4 ∧ orderOf (complementsNamedC4Gen^3)=4 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact ⟨by decide,by decide,by decide,by decide,
    orderOf_eq_prime_pow (p:=2) (n:=1) (by decide) (by decide),
    orderOf_eq_prime_pow (p:=2) (n:=1) (by decide) (by decide)⟩

theorem complementsNamedC4DoesNotSplit : internalSemiC4Mid.index=2 ∧
    ¬ ∃ H, internalSemiC4Mid.IsComplement' H := internalSemiC4MidIndexAndNoComplement

variable {α : Type*} [Fintype α] [DecidableEq α]

theorem complementsNamedOddInvolutionComplements [Nontrivial α] (K : Subgroup (Equiv.Perm α)) :
    (alternatingGroup α).IsComplement' K ↔
      ∃ τ : Equiv.Perm α, orderOf τ=2 ∧ sign τ=-1 ∧ K=Subgroup.zpowers τ := by
  constructor
  · intro comp
    have size : Nat.card K=2 := comp.symm.index_eq_card.symm.trans alternatingGroup.index_eq_two
    obtain ⟨τ,ord,rfl⟩ := complementsOrderTwoGenerator K size
    have odd : sign τ≠1 := by
      intro even
      have hd := comp.disjoint
      rw [disjoint_iff_inf_le] at hd
      have τOne := Subgroup.mem_bot.mp
        (hd (show τ ∈ alternatingGroup α ⊓ Subgroup.zpowers τ from ⟨(mem_alternatingGroup).mpr even,mem_zpowers τ⟩))
      rw [τOne,orderOf_one] at ord
      omega
    exact ⟨τ,ord,(Int.units_eq_one_or _).resolve_left odd,rfl⟩
  · rintro ⟨τ,ord,odd,rfl⟩
    apply isComplement'_of_card_mul_and_disjoint
    · rw [Nat.card_zpowers,ord,mul_comm,two_mul_nat_card_alternatingGroup]
    · rw [disjoint_iff_inf_le]
      intro t ht
      rcases (complementsOrderTwoMembers ord t).mp ht.2 with eq|eq
      · exact Subgroup.mem_bot.mpr eq
      · have sign := mem_alternatingGroup.mp ht.1
        rw [eq,odd] at sign
        exact (by decide : (-1 : ℤˣ)≠1) sign |>.elim

omit [Fintype α] [DecidableEq α] in
theorem complementsNamedOddInvolutionUnique {σ τ : Equiv.Perm α} (hs : orderOf σ=2) (ht : orderOf τ=2)
    (same : Subgroup.zpowers σ=Subgroup.zpowers τ) : σ=τ := by
  have options := (complementsOrderTwoMembers ht σ).mp (same ▸ mem_zpowers σ)
  exact options.resolve_left (by intro h; rw [h,orderOf_one] at hs; omega)

theorem complementsNamedInvolutionsConjugacy {σ τ : Equiv.Perm α} (hs : orderOf σ=2) (ht : orderOf τ=2) :
    (∃ h : Equiv.Perm α, (Subgroup.zpowers σ).map (MulAut.conj h) = Subgroup.zpowers τ) ↔
      σ.cycleType=τ.cycleType := by
  rw [← Equiv.Perm.isConj_iff_cycleType_eq, isConj_iff]
  constructor
  · rintro ⟨h,hh⟩
    rw [MonoidHom.map_zpowers] at hh
    have ord : orderOf (MulAut.conj h σ)=2 := ((MulAut.conj h).orderOf_eq σ).trans hs
    exact ⟨h, complementsNamedOddInvolutionUnique ord ht hh⟩
  · rintro ⟨h,hh⟩
    refine ⟨h,?_⟩
    rw [MonoidHom.map_zpowers]
    exact congrArg zpowers hh


private theorem complementsNamedCycleCountSimplified (k : ℕ) (positive : 0<k) :
    (Multiset.replicate k (2:ℕ)).toFinset={2} := by
  ext j
  simp [positive.ne']

theorem complementsNamedInvolutionCycleData (σ : Equiv.Perm α) (h : orderOf σ=2) :
    ∃ k : ℕ, 0<k ∧ 2*k≤Fintype.card α ∧ σ.cycleType=Multiset.replicate k 2 ∧
      sign σ=(-1 : ℤˣ)^k := by
  have prime : (orderOf σ).Prime := h ▸ Nat.prime_two
  obtain ⟨k,cycles⟩ := cycleType_prime_order prime
  rw [h] at cycles
  have bound : 2*(k+1)≤Fintype.card α := by
    simpa [cycles,Nat.mul_comm,Nat.add_mul,Nat.add_comm] using sum_cycleType_le σ
  refine ⟨k+1,by omega,bound,cycles,?_⟩
  rw [sign_of_cycleType',cycles,Multiset.map_replicate,Multiset.prod_replicate]
  have negTwo : -((-1 : ℤˣ)^2)=-1 := by decide
  rw [negTwo]

theorem complementsNamedInvolutionCount (k : ℕ) (positive : 0<k) (bound : 2*k≤Fintype.card α) :
    (Finset.univ.filter fun p : Equiv.Perm α => p.cycleType=Multiset.replicate k 2).card =
      (Fintype.card α).factorial / (2^k * k.factorial * (Fintype.card α-2*k).factorial) := by
  have adm : (Multiset.replicate k 2).sum ≤ Fintype.card α ∧
      ∀ a ∈ Multiset.replicate k 2, 2≤a := by
    refine ⟨?_,?_⟩
    · simpa [Nat.mul_comm] using bound
    · intro a ha
      rw [(Multiset.mem_replicate.mp ha).2]
  rw [card_of_cycleType α,ite_eq_left adm,Multiset.sum_replicate,nsmul_eq_mul,Multiset.prod_replicate,
    complementsNamedCycleCountSimplified k positive,Finset.prod_singleton,Multiset.count_replicate_self]
  change (Fintype.card α).factorial / ((Fintype.card α-k*2).factorial * 2^k * k.factorial) = _
  rw [Nat.mul_comm k 2]
  ac_rfl

theorem complementsNamedInvolutionOddCycleTypes [Nontrivial α] (k : ℕ) (positive : 0<k)
    (bound : 2*k ≤ Fintype.card α) :
    (∃ σ : Equiv.Perm α, σ.cycleType=Multiset.replicate k 2 ∧ orderOf σ=2 ∧ sign σ=-1) ↔ Odd k := by
  have hK (σ : Equiv.Perm α) (cyc : σ.cycleType=Multiset.replicate k 2) :
      orderOf σ=2 ∧ sign σ=(-1 : ℤˣ)^k := by
    rw [← lcm_cycleType,sign_of_cycleType',cyc,Multiset.map_replicate,Multiset.prod_replicate]
    rcases Nat.exists_eq_succ_of_ne_zero positive.ne' with ⟨l,rfl⟩
    have ll : (Multiset.replicate (l+1) (2:ℕ)).lcm=2 := by
      apply Nat.dvd_antisymm
      · exact Multiset.lcm_dvd.mpr fun x hx => (Multiset.mem_replicate.mp hx).2 ▸ dvd_rfl
      · exact Multiset.dvd_lcm (Multiset.mem_replicate.mpr ⟨by omega,rfl⟩)
    exact ⟨ll,by rw [show -((-1 : ℤˣ)^2)=-1 from by decide]⟩
  constructor
  · rintro ⟨p,h,_,signP⟩
    exact (neg_one_pow_eq_neg_one_iff_odd (by decide : (-1 : ℤˣ)≠1)).mp ((hK p h).2.symm.trans signP)
  · intro odd
    obtain ⟨p,h⟩ := (exists_with_cycleType_iff (m:=Multiset.replicate k 2) α).mpr ⟨by
      simpa [Nat.mul_comm] using bound,
      fun x hx => ((Multiset.mem_replicate.mp hx).2 ▸ le_rfl)⟩
    exact ⟨p,h,(hK p h).1,(hK p h).2.trans (odd.neg_one_pow)⟩

end NamedOpeningAndSymmetric

end

section

section NamedFinitePermutations

open Subgroup Equiv Equiv.Perm
open Arche.Lessons.Homomorphisms.Automorphisms
open Arche.Lessons.Products.InternalSemidirectProducts
open scoped Pointwise

private theorem complementsNamedConditionOfMathlib {G : Type*} [Group G] {N H : Subgroup G} [N.Normal]
    (comp : N.IsComplement' H) : complementCondition N H := by
  refine ⟨?_,le_antisymm (disjoint_iff_inf_le.mp comp.disjoint) bot_le⟩
  intro x
  obtain ⟨⟨n,h⟩,eq⟩ := (isComplement_iff_bijective N H).mp comp |>.2 x
  exact ⟨n,h,eq⟩

theorem complementsNamedS3AllThree (H : Subgroup AutomorphismsS3) :
    (alternatingGroup (Fin 3)).IsComplement' H ↔
    H=zpowers automorphismsS3t12 ∨ H=zpowers automorphismsS3t13 ∨ H=zpowers automorphismsS3t23 := by
  rw [complementsNamedOddInvolutionComplements]
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  constructor
  · rintro ⟨τ,ord,sgn,rfl⟩
    have tt := (orderOf_eq_prime_iff.mp ord)
    rcases (by decide : ∀ τ : AutomorphismsS3, τ^2=1 → τ≠1 → sign τ=-1 →
      τ=automorphismsS3t12 ∨ τ=automorphismsS3t13 ∨ τ=automorphismsS3t23) τ tt.1 tt.2 sgn with h|h|h
    · exact Or.inl (congrArg zpowers h)
    · exact Or.inr (Or.inl (congrArg zpowers h))
    · exact Or.inr (Or.inr (congrArg zpowers h))
  · rintro (eq|eq|eq)
    · exact ⟨automorphismsS3t12,orderOf_eq_prime (by decide) (by decide),by decide,eq⟩
    · exact ⟨automorphismsS3t13,orderOf_eq_prime (by decide) (by decide),by decide,eq⟩
    · exact ⟨automorphismsS3t23,orderOf_eq_prime (by decide) (by decide),by decide,eq⟩

private theorem complementsNamedS3TranspositionCoset (g : AutomorphismsS3) :
    sign g=-1 ↔ g=automorphismsS3t12 ∨ g=automorphismsS3t13 ∨ g=automorphismsS3t23 :=
  (by decide : ∀ g : AutomorphismsS3, sign g=-1 ↔
    g=automorphismsS3t12 ∨ g=automorphismsS3t13 ∨ g=automorphismsS3t23) g

theorem complementsNamedS3OtherCoset (g : AutomorphismsS3) :
    (QuotientGroup.mk g : AutomorphismsS3 ⧸ alternatingGroup (Fin 3)) = QuotientGroup.mk automorphismsS3t12 ↔
      g=automorphismsS3t12 ∨ g=automorphismsS3t13 ∨ g=automorphismsS3t23 := by
  show QuotientGroup.mk' (alternatingGroup (Fin 3)) g =
    QuotientGroup.mk' (alternatingGroup (Fin 3)) automorphismsS3t12 ↔ _
  rw [← div_eq_one,← map_div]
  change (QuotientGroup.mk (g/automorphismsS3t12) : AutomorphismsS3 ⧸ alternatingGroup (Fin 3))=1 ↔ _
  rw [QuotientGroup.eq_one_iff,mem_alternatingGroup,map_div]
  have tOdd : sign automorphismsS3t12 = -1 := by decide
  rw [tOdd,div_eq_one]
  exact complementsNamedS3TranspositionCoset g

noncomputable def complementsNamedS3Section (t : AutomorphismsS3) (order : orderOf t=2) (odd : sign t=-1) :
    (AutomorphismsS3 ⧸ alternatingGroup (Fin 3)) →* AutomorphismsS3 :=
  complementSectionByInversion _ (zpowers t) (complementsNamedConditionOfMathlib
    ((complementsNamedOddInvolutionComplements _).mpr ⟨t,order,odd,rfl⟩))

theorem complementsNamedS3SectionValue (t : AutomorphismsS3) (order : orderOf t=2) (odd : sign t=-1) :
    complementsNamedS3Section t order odd (QuotientGroup.mk t)=t := by
  have comp : (alternatingGroup (Fin 3)).IsComplement' (zpowers t) :=
    (complementsNamedOddInvolutionComplements _).mpr ⟨t,order,odd,rfl⟩
  have image := complementSectionByInversion_range _ _ (complementsNamedConditionOfMathlib comp)
  have right := complementSectionByInversion_section _ _ (complementsNamedConditionOfMathlib comp)
  let q := QuotientGroup.mk' (alternatingGroup (Fin 3)) t
  have belongs : complementsNamedS3Section t order odd q ∈ zpowers t := by
    change complementSectionByInversion _ _ (complementsNamedConditionOfMathlib comp) q ∈ zpowers t
    apply image ▸ (show complementSectionByInversion _ _ (complementsNamedConditionOfMathlib comp) q ∈
      (complementSectionByInversion _ _ (complementsNamedConditionOfMathlib comp)).range from ⟨q,rfl⟩)
  rcases (complementsOrderTwoMembers order _).mp belongs with h|h
  · have sec := congrArg (fun f : (AutomorphismsS3 ⧸ alternatingGroup (Fin 3)) →* _ => f q) right
    change QuotientGroup.mk' (alternatingGroup (Fin 3)) (complementsNamedS3Section t order odd q)=q at sec
    rw [h,map_one] at sec
    have even := mem_alternatingGroup.mp ((QuotientGroup.eq_one_iff t).mp sec.symm)
    rw [odd] at even
    exact (by decide : (-1 : ℤˣ)≠1) even |>.elim
  · exact h

abbrev ComplementsNamedS4 := Equiv.Perm (Fin 4)

abbrev complementsNamedS4Point (i : Fin 4) : Subgroup ComplementsNamedS4 :=
  MulAction.stabilizer ComplementsNamedS4 i

private def complementsNamedS4VFinset : Finset ComplementsNamedS4 :=
  {1,Equiv.swap 0 1*Equiv.swap 2 3,Equiv.swap 0 2*Equiv.swap 1 3,Equiv.swap 0 3*Equiv.swap 1 2}

private instance complementsNamedS4VMem : DecidablePred (· ∈ InternalSemiS4Klein) :=
  fun p => inferInstanceAs (Decidable (p ∈ complementsNamedS4VFinset))
private instance complementsNamedS4PointMem (i : Fin 4) : DecidablePred (· ∈ complementsNamedS4Point i) :=
  fun p => inferInstanceAs (Decidable (p i=i))

theorem complementsNamedS4PointCard (i : Fin 4) : Nat.card (complementsNamedS4Point i)=6 :=
  Nat.card_eq_fintype_card.trans ((by decide : ∀ i : Fin 4, Fintype.card (complementsNamedS4Point i)=6) i)

theorem complementsNamedS4PointIsComplement (i : Fin 4) :
    InternalSemiS4Klein.IsComplement' (complementsNamedS4Point i) := by
  apply isComplement'_of_card_mul_and_disjoint
  · rw [internalSemiS4KleinSize,complementsNamedS4PointCard,Nat.card_eq_fintype_card]
    decide
  · rw [disjoint_iff_inf_le]
    intro g hg
    exact Subgroup.mem_bot.mpr ((by decide : ∀ (i : Fin 4) (g : ComplementsNamedS4),
      g∈InternalSemiS4Klein → g i=i → g=1) i g hg.1 hg.2)

private theorem complementsNamedS4NoOrderSix (g : ComplementsNamedS4) : orderOf g≠6 := by
  have opts : g^2=1 ∨ g^3=1 ∨ g^4=1 :=
    (by decide : ∀ g : ComplementsNamedS4, g^2=1 ∨ g^3=1 ∨ g^4=1) g
  intro ord
  rcases opts with h|h|h
  · have d : 6∣2 := ord ▸ orderOf_dvd_iff_pow_eq_one.mpr h
    exact (by decide : ¬ (6:ℕ)∣2) d
  · have d : 6∣3 := ord ▸ orderOf_dvd_iff_pow_eq_one.mpr h
    exact (by decide : ¬ (6:ℕ)∣3) d
  · have d : 6∣4 := ord ▸ orderOf_dvd_iff_pow_eq_one.mpr h
    exact (by decide : ¬ (6:ℕ)∣4) d

private theorem complementsNamedOrderSixNotCyclic (H : Subgroup ComplementsNamedS4) (size : Nat.card H=6) :
    ¬ IsCyclic H := by
  intro cyclic
  obtain ⟨h,hh⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp cyclic
  rw [size] at hh
  exact complementsNamedS4NoOrderSix h ((orderOf_injective _ H.subtype_injective h).trans hh)

private theorem complementsNamedS3InvolutionInverts (c t : AutomorphismsS3)
    (hc : orderOf c=3) (ht : orderOf t=2) : t*c*t⁻¹=c⁻¹ := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact (by decide : ∀ c t : AutomorphismsS3, c^3=1 ∧ c≠1 → t^2=1 ∧ t≠1 → t*c*t⁻¹=c⁻¹)
    c t (orderOf_eq_prime_iff.mp hc) (orderOf_eq_prime_iff.mp ht)

theorem complementsNamedS4AllPointStabilizers (H : Subgroup ComplementsNamedS4) :
    InternalSemiS4Klein.IsComplement' H ↔ ∃ i : Fin 4, H=complementsNamedS4Point i := by
  constructor
  · intro comp
    have size : Nat.card H=6 := by
      have eq := comp.card_mul_card
      rw [internalSemiS4KleinSize,Nat.card_eq_fintype_card (α:=ComplementsNamedS4)] at eq
      change 4*Nat.card H=24 at eq
      omega
    obtain ⟨e⟩ := (Arche.Lessons.Foundations.MixedSheet.exerciseGroupsOfOrderSix size).resolve_left
      (complementsNamedOrderSixNotCyclic H size)
    let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨c,co⟩ := exists_prime_orderOf_dvd_card' (G:=H) 3 (size ▸ (by decide : 3∣6))
    obtain ⟨t,tOrder⟩ := exists_prime_orderOf_dvd_card' (G:=H) 2 (size ▸ (by decide : 2∣6))
    have cc : orderOf (c : ComplementsNamedS4)=3 := (orderOf_injective _ H.subtype_injective c).trans co
    have tc : orderOf (t : ComplementsNamedS4)=2 := (orderOf_injective _ H.subtype_injective t).trans tOrder
    obtain ⟨i,ci,only⟩ := (by decide : ∀ c : ComplementsNamedS4, c^3=1 ∧ c≠1 → ∃ i : Fin 4, c i=i ∧ ∀ j : Fin 4, c j=j → j=i)
      (c : ComplementsNamedS4) (orderOf_eq_prime_iff.mp cc)
    have hConj : t*c*t⁻¹=c⁻¹ := by
      apply e.injective
      simp only [map_mul,map_inv]
      exact complementsNamedS3InvolutionInverts (e c) (e t) ((e.orderOf_eq c).trans co)
        ((e.orderOf_eq t).trans tOrder)
    have conj := congrArg Subtype.val hConj
    change (t : ComplementsNamedS4)*(c : ComplementsNamedS4)*(t : ComplementsNamedS4)⁻¹=(c : ComplementsNamedS4)⁻¹ at conj
    have commute : (t : ComplementsNamedS4)*(c : ComplementsNamedS4)=(c : ComplementsNamedS4)⁻¹*(t : ComplementsNamedS4) := by
      simpa only [mul_assoc,inv_mul_cancel,mul_one] using congrArg (·*(t : ComplementsNamedS4)) conj
    have fixed := congrArg (fun p : ComplementsNamedS4 => p i) commute
    simp only [Equiv.Perm.mul_apply,ci] at fixed
    have iFixed := congrArg (c : ComplementsNamedS4) fixed
    change (c : ComplementsNamedS4) ((t : ComplementsNamedS4) i) =
      (c : ComplementsNamedS4) ((c : ComplementsNamedS4).symm ((t : ComplementsNamedS4) i)) at iFixed
    rw [Equiv.apply_symm_apply] at iFixed
    have ti : (t : ComplementsNamedS4) i=i := only _ iFixed
    have factors : (zpowers c).IsComplement' (zpowers t) := by
      apply isComplement'_of_coprime <;> rw [Nat.card_zpowers,Nat.card_zpowers,co,tOrder]
      · rw [size]
      · decide
    refine ⟨i,Subgroup.eq_of_le_of_card_ge ?_ ?_⟩
    · intro x hx
      obtain ⟨⟨n,h⟩,eq⟩ := (Subgroup.isComplement_iff_bijective (zpowers c) (zpowers t)).mp factors |>.2 ⟨x,hx⟩
      let P := (complementsNamedS4Point i).comap H.subtype
      have cP : c∈P := ci
      have tP : t∈P := ti
      have xP : (⟨x,hx⟩ : H) ∈ P := eq ▸ P.mul_mem (zpowers_le.mpr cP n.property) (zpowers_le.mpr tP h.property)
      exact xP
    · rw [size,complementsNamedS4PointCard]
  · rintro ⟨i,rfl⟩
    exact complementsNamedS4PointIsComplement i

theorem complementsNamedS4KleinConjugatesPoint (i : Fin 4) :
    ∃! v : InternalSemiS4Klein, (v : ComplementsNamedS4) 3=i :=
  (by
    obtain ⟨v,hv,only⟩ := (by decide : ∀ i : Fin 4, ∃ v : InternalSemiS4Klein,
      (v : ComplementsNamedS4) 3=i ∧ ∀ w : InternalSemiS4Klein, (w : ComplementsNamedS4) 3=i → w=v) i
    exact ⟨v,hv,only⟩)

theorem complementsNamedS4PointConjugated (g : ComplementsNamedS4) (i : Fin 4) :
    (complementsNamedS4Point i).map (MulAut.conj g) = complementsNamedS4Point (g i) := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    change y i=i at hy
    change (g*y*g⁻¹) (g i)=g i
    simp only [Equiv.Perm.mul_apply]
    rw [show g⁻¹ (g i)=i from g.symm_apply_apply i,hy]
  · intro hx
    change x (g i)=g i at hx
    refine ⟨g⁻¹*x*g,?_,?_⟩
    · change (g⁻¹*x*g) i=i
      simp only [Equiv.Perm.mul_apply,hx]
      exact g.symm_apply_apply i
    · change g*(g⁻¹*x*g)*g⁻¹=x
      group

theorem complementsNamedS4AllConjugateByKlein (H : Subgroup ComplementsNamedS4)
    (comp : InternalSemiS4Klein.IsComplement' H) :
    ∃ v : InternalSemiS4Klein, (complementsNamedS4Point 3).map (MulAut.conj (v : ComplementsNamedS4))=H := by
  obtain ⟨i,rfl⟩ := (complementsNamedS4AllPointStabilizers H).mp comp
  obtain ⟨v,hv,_⟩ := complementsNamedS4KleinConjugatesPoint i
  rw [← hv]
  exact ⟨v,complementsNamedS4PointConjugated v 3⟩

end NamedFinitePermutations

end

section

section NamedDihedralComplements

open Subgroup
open Arche.Lessons.Products.SemidirectProducts

variable {R : Type*} [CommRing R]

private theorem complementsNamedParityCases (j : SemiNamedC 2) : j=1 ∨ j=semiNamedGen 2 :=
  (by decide : ∀ j : SemiNamedC 2, j=1 ∨ j=semiNamedGen 2) j

private theorem complementsNamedNegationAtGen (x : Multiplicative R) :
    (semiNamedReflection R (semiNamedGen 2) x).toAdd = -x.toAdd := by
  have valOne : (semiNamedGen 2).toAdd.val=1 := by decide
  change (semiNamedNegation R 2 _ _ x).toAdd = _
  rw [semiNamedNegation_apply,valOne,pow_one,neg_one_mul]

private def complementsNamedDihedralCocycle (a : R) (j : SemiNamedC 2) : Multiplicative R :=
  if j=semiNamedGen 2 then Multiplicative.ofAdd a else 1

@[simp] private theorem complementsNamedDihedralCocycleOne (a : R) : complementsNamedDihedralCocycle a 1=1 :=
  ite_eq_right (by decide)

@[simp] private theorem complementsNamedDihedralCocycleGen (a : R) :
    complementsNamedDihedralCocycle a (semiNamedGen 2)=Multiplicative.ofAdd a := ite_eq_left rfl

private theorem complementsNamedDihedralCocycleCrossed (a : R) :
    isCrossed (semiNamedReflection R) (complementsNamedDihedralCocycle a) := by
  intro j k
  rcases complementsNamedParityCases j with rfl|rfl <;> rcases complementsNamedParityCases k with rfl|rfl
  · simp
  · simp
  · simp
  · rw [show semiNamedGen 2*semiNamedGen 2=1 from by decide,complementsNamedDihedralCocycleOne,
      complementsNamedDihedralCocycleGen]
    apply Multiplicative.toAdd.injective
    change (0 : R)=a+(semiNamedReflection R (semiNamedGen 2) (Multiplicative.ofAdd a)).toAdd
    rw [complementsNamedNegationAtGen]
    exact (add_neg_cancel a).symm

def complementsNamedDihedralCross (a : R) : crossedHomomorphisms (semiNamedReflection R) :=
  ⟨complementsNamedDihedralCocycle a,complementsNamedDihedralCocycleCrossed a⟩

private theorem complementsNamedAllDihedralCocycles (d : SemiNamedC 2 → Multiplicative R)
    (cross : isCrossed (semiNamedReflection R) d) :
    d=complementsNamedDihedralCocycle (d (semiNamedGen 2)).toAdd := by
  funext j
  rcases complementsNamedParityCases j with rfl|rfl
  · rw [complementsNamedDihedralCocycleOne,crossedAtOne _ cross]
  · rw [complementsNamedDihedralCocycleGen]
    rfl

def complementsNamedDihedralCrossEquiv :
    crossedHomomorphisms (semiNamedReflection R) ≃* Multiplicative R where
  toFun d := d.val (semiNamedGen 2)
  invFun x := complementsNamedDihedralCross x.toAdd
  left_inv d := Subtype.ext (complementsNamedAllDihedralCocycles d.val d.property).symm
  right_inv x := complementsNamedDihedralCocycleGen x.toAdd
  map_mul' _ _ := rfl

abbrev ComplementsNamedReflection (a : R) := semiNamedDihedralPair R a 1
abbrev ComplementsNamedTranslation (a : R) := semiNamedDihedralPair R a 0

private theorem complementsNamedReflectionOrder (a : R) : orderOf (ComplementsNamedReflection a)=2 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  apply orderOf_eq_prime
  · rw [pow_two,semiNamedDihedralMul]
    have valOne : (1 : ZMod 2).val=1 := by decide
    rw [valOne,pow_one,neg_one_mul,add_neg_cancel]
    rfl
  · intro eq
    exact (by decide : (1 : ZMod 2)≠0) (congrArg (fun p : SemiNamedDihedral R => p.right.toAdd) eq)

theorem complementsNamedDihedralGraphIsReflection (a : R) :
    crossedComplement (semiNamedReflection R) (complementsNamedDihedralCross a) = zpowers (ComplementsNamedReflection a) := by
  ext p
  rw [complementsOrderTwoMembers (complementsNamedReflectionOrder a)]
  change p∈Set.range (crossedGraphPoint (semiNamedReflection R) (complementsNamedDihedralCocycle a)) ↔ _
  constructor
  · rintro ⟨j,rfl⟩
    rcases complementsNamedParityCases j with rfl|rfl
    · exact Or.inl (SemidirectProduct.ext (complementsNamedDihedralCocycleOne a) rfl)
    · exact Or.inr (SemidirectProduct.ext (complementsNamedDihedralCocycleGen a) rfl)
  · rintro (eq|eq)
    · exact ⟨1,eq.symm ▸ SemidirectProduct.ext (complementsNamedDihedralCocycleOne a) rfl⟩
    · exact ⟨semiNamedGen 2,eq.symm ▸ SemidirectProduct.ext (complementsNamedDihedralCocycleGen a) rfl⟩

theorem complementsNamedIsDihedralReflectionComplement (a : R) :
    complementCondition (SemidirectProduct.inl : Multiplicative R →* SemiNamedDihedral R).range
      (zpowers (ComplementsNamedReflection a)) := by
  rw [← complementsNamedDihedralGraphIsReflection]
  exact crossedGraphIsComplement _ _ _

theorem complementsNamedDihedralAllReflectionComplements (K : Subgroup (SemiNamedDihedral R)) :
    complementCondition (SemidirectProduct.inl : Multiplicative R →* SemiNamedDihedral R).range K ↔
      ∃ a : R, K=zpowers (ComplementsNamedReflection a) := by
  constructor
  · intro comp
    obtain ⟨d,hd,_⟩ := externalComplementUniqueCrossed (semiNamedReflection R) K comp
    refine ⟨(d (semiNamedGen 2)).toAdd,?_⟩
    rw [← complementsNamedDihedralGraphIsReflection]
    apply SetLike.coe_injective
    exact hd.2.symm.trans (congrArg (crossedGraphSet (semiNamedReflection R)) (complementsNamedAllDihedralCocycles d hd.1))
  · rintro ⟨a,rfl⟩
    exact complementsNamedIsDihedralReflectionComplement a

theorem complementsNamedDihedralReflectionsUnique (a b : R) :
    zpowers (ComplementsNamedReflection a) = zpowers (ComplementsNamedReflection b) ↔ a=b := by
  constructor
  · intro eq
    have h := (complementsOrderTwoMembers (complementsNamedReflectionOrder b) _).mp
      (eq ▸ mem_zpowers (ComplementsNamedReflection a))
    rcases h with h|h
    · exact (by decide : (1 : ZMod 2)≠0) (congrArg (fun p : SemiNamedDihedral R => p.right.toAdd) h) |>.elim
    · exact congrArg (fun p : SemiNamedDihedral R => p.left.toAdd) h
  · rintro rfl
    rfl

theorem complementsNamedDihedralPrincipalValue (n : Multiplicative R) :
    (crossedPrincipal (semiNamedReflection R) n (semiNamedGen 2)).toAdd = 2*n.toAdd := by
  change n.toAdd + -(semiNamedReflection R (semiNamedGen 2) n).toAdd=2*n.toAdd
  rw [complementsNamedNegationAtGen,neg_neg,two_mul]

theorem complementsNamedDihedralConjugacy (a b : R) :
    (∃ g : SemiNamedDihedral R, subgroupConjugate (zpowers (ComplementsNamedReflection a)) g =
      zpowers (ComplementsNamedReflection b)) ↔ ∃ m : R, b=a+2*m := by
  rw [← complementsNamedDihedralGraphIsReflection a,← complementsNamedDihedralGraphIsReflection b,
    crossedComplementConjugacyIffPrincipal, crossedPrincipalDifference]
  constructor
  · rintro ⟨n,h⟩
    refine ⟨n.toAdd,?_⟩
    have eq := congrArg (Multiplicative.toAdd : Multiplicative R → R) (h (semiNamedGen 2))
    change (complementsNamedDihedralCocycle b (semiNamedGen 2)).toAdd =
      n.toAdd+(complementsNamedDihedralCocycle a (semiNamedGen 2)).toAdd +
        -(semiNamedReflection R (semiNamedGen 2) n).toAdd at eq
    rw [complementsNamedDihedralCocycleGen,complementsNamedDihedralCocycleGen,
      complementsNamedNegationAtGen,neg_neg] at eq
    simpa [two_mul,add_assoc,add_comm,add_left_comm] using eq
  · rintro ⟨m,eq⟩
    refine ⟨Multiplicative.ofAdd m,fun j => ?_⟩
    rcases complementsNamedParityCases j with rfl|rfl
    · change complementsNamedDihedralCocycle b 1 = _*complementsNamedDihedralCocycle a 1*_
      simp
    · apply Multiplicative.toAdd.injective
      change (complementsNamedDihedralCocycle b (semiNamedGen 2)).toAdd =
        m+(complementsNamedDihedralCocycle a (semiNamedGen 2)).toAdd +
          -(semiNamedReflection R (semiNamedGen 2) (Multiplicative.ofAdd m)).toAdd
      rw [complementsNamedDihedralCocycleGen,complementsNamedDihedralCocycleGen,
        complementsNamedNegationAtGen,neg_neg]
      change b=m+a+m
      rw [eq]
      ring

theorem complementsNamedD4TwoClasses (a b : ZMod 4) :
    (∃ g : SemiNamedDihedral (ZMod 4), subgroupConjugate (zpowers (ComplementsNamedReflection a)) g =
      zpowers (ComplementsNamedReflection b)) ↔ a.val%2=b.val%2 := by
  rw [complementsNamedDihedralConjugacy]
  exact (by decide : ∀ a b : ZMod 4, (∃ m : ZMod 4, b=a+2*m) ↔ a.val%2=b.val%2) a b

theorem complementsNamedD4FixedAndPrincipal (j : ZMod 4) :
    ((semiNamedReflection (ZMod 4) (semiNamedGen 2) (Multiplicative.ofAdd j)).toAdd=j ↔ j=0 ∨ j=2) ∧
    ((∃ m : ZMod 4, j=2*m) ↔ j=0 ∨ j=2) := by
  rw [complementsNamedNegationAtGen]
  exact (by decide : ∀ j : ZMod 4, (-j=j ↔ j=0 ∨ j=2) ∧ ((∃ m : ZMod 4,j=2*m) ↔ j=0 ∨ j=2)) j

theorem complementsNamedInfiniteDihedralTwoClasses (a b : ℤ) :
    (∃ g : SemiNamedDihedral ℤ, subgroupConjugate (zpowers (ComplementsNamedReflection a)) g =
      zpowers (ComplementsNamedReflection b)) ↔ a%2=b%2 := by
  rw [complementsNamedDihedralConjugacy]
  constructor
  · rintro ⟨m,rfl⟩
    omega
  · intro parity
    refine ⟨(b-a)/2,?_⟩
    omega

theorem complementsNamedInfiniteDihedralFixedPoints (k : ℤ) :
    (∃ x : ℤ, -x+k=x) ↔ k%2=0 := by
  constructor
  · rintro ⟨x,h⟩
    omega
  · intro h
    exact ⟨k/2,by omega⟩

theorem complementsNamedInfiniteDihedralConjugationFormulas (m k : ℤ) :
    ComplementsNamedTranslation m*ComplementsNamedReflection k*(ComplementsNamedTranslation m)⁻¹ =
      ComplementsNamedReflection (k+2*m) ∧
    ComplementsNamedReflection m*ComplementsNamedReflection k*(ComplementsNamedReflection m)⁻¹ =
      ComplementsNamedReflection (2*m-k) := by
  have invT : (ComplementsNamedTranslation m)⁻¹=ComplementsNamedTranslation (-m) := by
    apply mul_eq_one_iff_inv_eq.mp
    rw [semiNamedDihedralMul]
    simp
    rfl
  have invR : (ComplementsNamedReflection m)⁻¹=ComplementsNamedReflection m := by
    apply mul_eq_one_iff_inv_eq.mp
    rw [← pow_two]
    apply orderOf_dvd_iff_pow_eq_one.mp
    rw [complementsNamedReflectionOrder]
  have valOne : (1 : ZMod 2).val=1 := by decide
  have addOne : (1 : ZMod 2)+1=0 := by decide
  constructor
  · rw [invT,semiNamedDihedralMul,semiNamedDihedralMul]
    simp only [ZMod.val_zero,pow_zero,one_mul,zero_add,valOne,pow_one,neg_one_mul,neg_neg,add_zero]
    congr 1
    ring
  · rw [invR,semiNamedDihedralMul,semiNamedDihedralMul]
    simp only [valOne,pow_one,neg_one_mul,addOne,ZMod.val_zero,pow_zero,one_mul,zero_add]
    congr 1
    ring

private theorem complementsNamedDihedralPrincipalRangeCriterion (d : crossedHomomorphisms (semiNamedReflection R)) :
    d ∈ (crossedPrincipalHom (semiNamedReflection R)).range ↔
      ∃ m : R, (d.val (semiNamedGen 2)).toAdd=2*m := by
  constructor
  · rintro ⟨m,rfl⟩
    exact ⟨m.toAdd,complementsNamedDihedralPrincipalValue m⟩
  · rintro ⟨m,h⟩
    refine ⟨Multiplicative.ofAdd m,complementsNamedDihedralCrossEquiv.injective ?_⟩
    apply Multiplicative.toAdd.injective
    exact (complementsNamedDihedralPrincipalValue (Multiplicative.ofAdd m)).trans h.symm

private theorem complementsNamedD4PrincipalKer (x : Multiplicative (ZMod 4)) :
    x∈(crossedPrincipalHom (semiNamedReflection (ZMod 4))).ker ↔ x.toAdd=0 ∨ x.toAdd=2 := by
  rw [MonoidHom.mem_ker]
  constructor
  · intro h
    have onGen := congrArg (fun d : crossedHomomorphisms (semiNamedReflection (ZMod 4)) =>
      (d.val (semiNamedGen 2)).toAdd) h
    change (crossedPrincipal (semiNamedReflection (ZMod 4)) x (semiNamedGen 2)).toAdd=0 at onGen
    rw [complementsNamedDihedralPrincipalValue] at onGen
    exact (by decide : ∀ a : ZMod 4, 2*a=0 → a=0 ∨ a=2) _ onGen
  · intro h
    apply complementsNamedDihedralCrossEquiv.injective
    apply Multiplicative.toAdd.injective
    change (crossedPrincipal (semiNamedReflection (ZMod 4)) x (semiNamedGen 2)).toAdd=0
    rw [complementsNamedDihedralPrincipalValue]
    exact (by decide : ∀ a : ZMod 4, a=0 ∨ a=2 → 2*a=0) _ h

theorem complementsNamedD4CrossedCount : Nat.card (crossedHomomorphisms (semiNamedReflection (ZMod 4)))=4 :=
  (Nat.card_congr complementsNamedDihedralCrossEquiv.toEquiv).trans (Nat.card_eq_fintype_card.trans (by decide))

theorem complementsNamedD4CrossedClassSize (d : crossedHomomorphisms (semiNamedReflection (ZMod 4))) :
    Nat.card {e : crossedHomomorphisms (semiNamedReflection (ZMod 4)) // ∃ g : SemiNamedDihedral (ZMod 4),
      subgroupConjugate (crossedComplement _ d) g=crossedComplement _ e}=2 := by
  rw [crossedComplementClassCard]
  let ker := (crossedPrincipalHom (semiNamedReflection (ZMod 4))).ker
  let e : ker ≃ {x : Multiplicative (ZMod 4) // x.toAdd=0 ∨ x.toAdd=2} :=
    Equiv.subtypeEquivRight complementsNamedD4PrincipalKer
  have card : Nat.card ker=2 := (Nat.card_congr e).trans (Nat.card_eq_fintype_card.trans (by decide))
  have ratio := ker.card_mul_index
  rw [card,Nat.card_eq_fintype_card] at ratio
  change 2*ker.index=4 at ratio
  change ker.index=2
  omega

private def complementsNamedInfiniteCrossedParity : crossedHomomorphisms (semiNamedReflection ℤ) →* SemiNamedC 2 :=
  (Int.castAddHom (ZMod 2)).toMultiplicative.comp complementsNamedDihedralCrossEquiv.toMonoidHom

private theorem complementsNamedInfiniteCrossedParityKer : complementsNamedInfiniteCrossedParity.ker =
    (crossedPrincipalHom (semiNamedReflection ℤ)).range := by
  ext d
  rw [MonoidHom.mem_ker,complementsNamedDihedralPrincipalRangeCriterion]
  constructor
  · intro e
    have e' : ((d.val (semiNamedGen 2)).toAdd : ZMod 2)=0 := congrArg Multiplicative.toAdd e
    have h := ZMod.intCast_eq_zero_iff_even.mp e'
    exact even_iff_two_dvd.mp h
  · intro h
    apply Multiplicative.toAdd.injective
    change ((d.val (semiNamedGen 2)).toAdd : ZMod 2)=0
    exact ZMod.intCast_eq_zero_iff_even.mpr (even_iff_two_dvd.mpr h)

noncomputable def complementsNamedInfinitePrincipalQuotient :
    (crossedHomomorphisms (semiNamedReflection ℤ) ⧸ (crossedPrincipalHom (semiNamedReflection ℤ)).range) ≃*
      SemiNamedC 2 := by
  rw [← complementsNamedInfiniteCrossedParityKer]
  apply QuotientGroup.quotientKerEquivOfSurjective
  intro a
  obtain ⟨m,hm⟩ := ZMod.intCast_surjective a.toAdd
  exact ⟨complementsNamedDihedralCross m,Multiplicative.toAdd.injective (by simpa [complementsNamedInfiniteCrossedParity,
    complementsNamedDihedralCrossEquiv,complementsNamedDihedralCross] using hm)⟩

end NamedDihedralComplements

end

section

section NamedLinearComplements

set_option maxRecDepth 18000
set_option maxHeartbeats 1500000

open Matrix Subgroup
open Arche.Lessons.Products.InternalSemidirectProducts
open scoped MatrixGroups Pointwise

abbrev ComplementsNamedGL := GL (Fin 2) (ZMod 3)
abbrev ComplementsNamedSL := InternalSemiEx20SL
abbrev ComplementsNamedGLSpecial : Subgroup ComplementsNamedGL := Matrix.GeneralLinearGroup.det.ker

private def complementsNamedGLInverse (A : Matrix (Fin 2) (Fin 2) (ZMod 3)) :=
  A.det • !![A 1 1,-A 0 1;-A 1 0,A 0 0]

private theorem complementsNamedGLInverseSpec (A : Matrix (Fin 2) (Fin 2) (ZMod 3)) (h : A.det≠0) :
    A*complementsNamedGLInverse A=1 ∧ complementsNamedGLInverse A*A=1 :=
  (by decide : ∀ A : Matrix (Fin 2) (Fin 2) (ZMod 3), A.det≠0 →
    A*complementsNamedGLInverse A=1 ∧ complementsNamedGLInverse A*A=1) A h

private def complementsNamedGLOfMatrix (A : Matrix (Fin 2) (Fin 2) (ZMod 3)) (h : A.det≠0) : ComplementsNamedGL :=
  ⟨A,complementsNamedGLInverse A,(complementsNamedGLInverseSpec A h).1,(complementsNamedGLInverseSpec A h).2⟩

private def complementsNamedGLMatrixEquiv :
    {A : Matrix (Fin 2) (Fin 2) (ZMod 3) // A.det≠0} ≃ ComplementsNamedGL where
  toFun A := complementsNamedGLOfMatrix A A.property
  invFun A := ⟨A.val,A.det_ne_zero⟩
  left_inv _ := rfl
  right_inv _ := Units.ext rfl

@[instance_reducible] private def complementsNamedGLFintype : Fintype ComplementsNamedGL :=
  Fintype.ofEquiv _ complementsNamedGLMatrixEquiv

local instance : Fintype ComplementsNamedGL := complementsNamedGLFintype

private theorem complementsNamedGLCard : Nat.card ComplementsNamedGL=48 :=
  Nat.card_eq_fintype_card.trans (by decide)

private theorem complementsNamedSLCard : Nat.card ComplementsNamedSL=24 :=
  Nat.card_eq_fintype_card.trans (by decide)

private def complementsNamedSLInclusion : ComplementsNamedSL →* ComplementsNamedGL := SpecialLinearGroup.toGL

private theorem complementsNamedSLInclusion_injective : Function.Injective complementsNamedSLInclusion := by
  intro a b eq
  exact Subtype.ext (congrArg (fun x : ComplementsNamedGL => x.val) eq)

private theorem complementsNamedGLSpecialCard : Nat.card ComplementsNamedGLSpecial=24 :=
  (Nat.card_congr SpecialLinearGroup.toGLKerEquiv.symm.toEquiv).trans complementsNamedSLCard

private def complementsNamedExactOrderTest {G : Type*} [Group G] (n : ℕ) (g : G) : Prop :=
  g^n=1 ∧ ∀ k : Fin n, 0<k.val → g^k.val≠1

private instance {G : Type*} [Group G] [DecidableEq G] (n : ℕ) (g : G) :
    Decidable (complementsNamedExactOrderTest n g) := inferInstanceAs
  (Decidable (g^n=1 ∧ ∀ k : Fin n, 0<k.val → g^k.val≠1))

private theorem complementsNamedExactOrderIff {G : Type*} [Group G] (n : ℕ) (hn : 0<n) (g : G) :
    orderOf g=n ↔ complementsNamedExactOrderTest n g := by
  rw [orderOf_eq_iff hn,complementsNamedExactOrderTest]
  exact ⟨fun h => ⟨h.1,fun k => h.2 k.val k.isLt⟩,
    fun h => ⟨h.1,fun k hk => h.2 ⟨k,hk⟩⟩⟩

theorem complementsNamedSLOrderSpectrum :
    (Finset.univ.filter fun A : ComplementsNamedSL => orderOf A=1).card=1 ∧
    (Finset.univ.filter fun A : ComplementsNamedSL => orderOf A=2).card=1 ∧
    (Finset.univ.filter fun A : ComplementsNamedSL => orderOf A=3).card=8 ∧
    (Finset.univ.filter fun A : ComplementsNamedSL => orderOf A=4).card=6 ∧
    (Finset.univ.filter fun A : ComplementsNamedSL => orderOf A=6).card=8 := by
  simp only [complementsNamedExactOrderIff 1 (by decide),complementsNamedExactOrderIff 2 (by decide),
    complementsNamedExactOrderIff 3 (by decide),complementsNamedExactOrderIff 4 (by decide),
    complementsNamedExactOrderIff 6 (by decide)]
  decide

def complementsNamedGLQuaternionHom : InternalSemiQ8 →* ComplementsNamedGL :=
  complementsNamedSLInclusion.comp internalSemiEx20QuaternionHom

abbrev ComplementsNamedGLQuaternion := complementsNamedGLQuaternionHom.range

private instance complementsNamedGLQuaternionMembership : DecidablePred (· ∈ ComplementsNamedGLQuaternion) :=
  fun A => inferInstanceAs (Decidable (∃ h : InternalSemiQ8, complementsNamedGLQuaternionHom h=A))

private theorem complementsNamedGLQuaternionCard : Nat.card ComplementsNamedGLQuaternion=8 :=
  Nat.card_eq_fintype_card.trans (by decide)

private theorem complementsNamedGLQuaternionByOrder (g : ComplementsNamedGL) :
    g∈ComplementsNamedGLQuaternion ↔ Matrix.GeneralLinearGroup.det g=1 ∧ g^4=1 :=
  (by decide : ∀ g : ComplementsNamedGL, g∈ComplementsNamedGLQuaternion ↔
    Matrix.GeneralLinearGroup.det g=1 ∧ g^4=1) g

instance complementsNamedGLQuaternionNormal : ComplementsNamedGLQuaternion.Normal where
  conj_mem g h a := by
    obtain ⟨det,pow⟩ := (complementsNamedGLQuaternionByOrder g).mp h
    apply (complementsNamedGLQuaternionByOrder _).mpr
    constructor
    · rw [map_mul,map_mul,map_inv,det,mul_one,mul_inv_cancel]
    · have h := map_pow (MulAut.conj a) g 4
      change a*g^4*a⁻¹=(a*g*a⁻¹)^4 at h
      rw [← h,pow,mul_one,mul_inv_cancel]

private def complementsNamedSLU : ComplementsNamedSL := ⟨!![1,1;0,1],by decide⟩
def complementsNamedGLU : ComplementsNamedGL := complementsNamedSLInclusion complementsNamedSLU

def complementsNamedGLV : ComplementsNamedGL :=
  complementsNamedGLOfMatrix !![1,0;0,-1] (by decide)

def complementsNamedGLZ : ComplementsNamedGL := complementsNamedSLInclusion internalSemiEx20Minus

private theorem complementsNamedGLZCentral (g : ComplementsNamedGL) : Commute complementsNamedGLZ g := by
  apply Units.ext
  change complementsNamedGLZ.val*g.val=g.val*complementsNamedGLZ.val
  have qq : complementsNamedGLZ.val=Matrix.diagonal (fun _ : Fin 2 => (-1 : ZMod 3)) := by decide
  rw [qq]
  ext i j
  simp [mul_comm]

private theorem complementsNamedGLUOrder : orderOf complementsNamedGLU=3 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact orderOf_eq_prime (by decide) (by decide)

private theorem complementsNamedGLZ_ne : complementsNamedGLZ≠1 := by decide

theorem complementsNamedGLInversion :
    Matrix.GeneralLinearGroup.det complementsNamedGLV=(-1 : (ZMod 3)ˣ) ∧
    Matrix.GeneralLinearGroup.det (complementsNamedGLZ*complementsNamedGLV)=(-1 : (ZMod 3)ˣ) ∧
    complementsNamedGLV^2=1 ∧ (complementsNamedGLZ*complementsNamedGLV)^2=1 ∧
    complementsNamedGLV*complementsNamedGLU*complementsNamedGLV⁻¹=complementsNamedGLU⁻¹ ∧
    (complementsNamedGLZ*complementsNamedGLV)*complementsNamedGLU*(complementsNamedGLZ*complementsNamedGLV)⁻¹ =
      complementsNamedGLU⁻¹ := by decide

theorem complementsNamedGLQuaternionCentralizesU (n : ComplementsNamedGLQuaternion) :
    Commute (n : ComplementsNamedGL) complementsNamedGLU ↔ (n : ComplementsNamedGL)=1 ∨ (n : ComplementsNamedGL)=complementsNamedGLZ :=
  (by decide : ∀ n : ComplementsNamedGLQuaternion, (n : ComplementsNamedGL)*complementsNamedGLU =
    complementsNamedGLU*(n : ComplementsNamedGL) ↔
    (n : ComplementsNamedGL)=1 ∨ (n : ComplementsNamedGL)=complementsNamedGLZ) n

private def complementsNamedGLPWords : Finset ComplementsNamedGL :=
  {1,complementsNamedGLU,complementsNamedGLU^2}

abbrev ComplementsNamedGLP := zpowers complementsNamedGLU

private theorem complementsNamedGLPMem (x : ComplementsNamedGL) :
    x∈ComplementsNamedGLP ↔ x∈complementsNamedGLPWords := by
  rw [mem_zpowers_iff_mem_range_orderOf,complementsNamedGLUOrder]
  exact (by decide : ∀ x : ComplementsNamedGL, x∈(Finset.range 3).image (complementsNamedGLU^·) ↔
    x∈complementsNamedGLPWords) x

private instance complementsNamedGLPDec : DecidablePred (· ∈ ComplementsNamedGLP) :=
  fun x => decidable_of_iff _ (complementsNamedGLPMem x).symm

private def complementsNamedGLHWords (v : ComplementsNamedGL) : Finset ComplementsNamedGL :=
  complementsNamedGLPWords ∪ {v,complementsNamedGLU*v,complementsNamedGLU^2*v}

private def complementsNamedFiniteCarrier {G : Type*} [Group G] [DecidableEq G] (S : Finset G)
    (one : 1∈S) (div : ∀ a ∈ S, ∀ b ∈ S, a/b ∈ S) : Subgroup G :=
  Subgroup.ofDiv (↑S : Set G) ⟨1,one⟩ (fun a ha b hb => by
    change a*b⁻¹∈S
    rw [← div_eq_mul_inv]
    exact div a ha b hb)

def complementsNamedGLH : Subgroup ComplementsNamedGL :=
  complementsNamedFiniteCarrier (complementsNamedGLHWords complementsNamedGLV) (by decide) (by decide)

def complementsNamedGLHPrime : Subgroup ComplementsNamedGL :=
  complementsNamedFiniteCarrier (complementsNamedGLHWords (complementsNamedGLZ*complementsNamedGLV)) (by decide) (by decide)

private instance complementsNamedGLHDec : DecidablePred (· ∈ complementsNamedGLH) :=
  fun x => inferInstanceAs (Decidable (x∈complementsNamedGLHWords complementsNamedGLV))
private instance complementsNamedGLHPrimeDec : DecidablePred (· ∈ complementsNamedGLHPrime) :=
  fun x => inferInstanceAs (Decidable (x∈complementsNamedGLHWords (complementsNamedGLZ*complementsNamedGLV)))

private theorem complementsNamedGLHCard : Nat.card complementsNamedGLH=6 := Nat.card_eq_fintype_card.trans (by decide)
private theorem complementsNamedGLHPrimeCard : Nat.card complementsNamedGLHPrime=6 := Nat.card_eq_fintype_card.trans (by decide)

theorem complementsNamedGLTwoComplements : ComplementsNamedGLQuaternion.IsComplement' complementsNamedGLH ∧
    ComplementsNamedGLQuaternion.IsComplement' complementsNamedGLHPrime := by
  constructor
  · apply isComplement'_of_card_mul_and_disjoint
    · rw [complementsNamedGLQuaternionCard,complementsNamedGLHCard,complementsNamedGLCard]
    · rw [disjoint_iff_inf_le]
      intro g h
      exact Subgroup.mem_bot.mpr ((by decide : ∀ A : ComplementsNamedGL,
        A∈ComplementsNamedGLQuaternion → A∈complementsNamedGLH → A=1) g h.1 h.2)
  · apply isComplement'_of_card_mul_and_disjoint
    · rw [complementsNamedGLQuaternionCard,complementsNamedGLHPrimeCard,complementsNamedGLCard]
    · rw [disjoint_iff_inf_le]
      intro g h
      exact Subgroup.mem_bot.mpr ((by decide : ∀ A : ComplementsNamedGL,
        A∈ComplementsNamedGLQuaternion → A∈complementsNamedGLHPrime → A=1) g h.1 h.2)

end NamedLinearComplements

end

section

section NamedLinearCatalog

set_option maxRecDepth 18000
set_option maxHeartbeats 1500000

open Matrix Subgroup Arche.Lessons.Products.InternalSemidirectProducts
open scoped Pointwise MatrixGroups

local instance : Fintype ComplementsNamedGL := complementsNamedGLFintype

private def complementsNamedGLQRepresentatives (i : Fin 4) : ComplementsNamedGL :=
  ![1,complementsNamedSLInclusion internalSemiEx20I,complementsNamedSLInclusion internalSemiEx20J,
    complementsNamedSLInclusion internalSemiEx20K] i

private theorem complementsNamedGLQRepresentativeMem (i : Fin 4) :
    complementsNamedGLQRepresentatives i ∈ ComplementsNamedGLQuaternion :=
  (by decide : ∀ i : Fin 4, complementsNamedGLQRepresentatives i ∈ ComplementsNamedGLQuaternion) i

private theorem complementsNamedGLQRepsUpToCentral (x : ComplementsNamedGLQuaternion) :
    ∃ i : Fin 4, (x : ComplementsNamedGL)=complementsNamedGLQRepresentatives i ∨
      (x : ComplementsNamedGL)=complementsNamedGLZ*complementsNamedGLQRepresentatives i :=
  (by decide : ∀ x : ComplementsNamedGLQuaternion, ∃ i : Fin 4,
    (x : ComplementsNamedGL)=complementsNamedGLQRepresentatives i ∨
    (x : ComplementsNamedGL)=complementsNamedGLZ*complementsNamedGLQRepresentatives i) x

private theorem complementsNamedGLPCard : Nat.card ComplementsNamedGLP=3 :=
  (Nat.card_zpowers _).trans complementsNamedGLUOrder

private theorem complementsNamedAllOrderThreeGL (a : ComplementsNamedGL) (order : orderOf a=3) :
    ∃ i : Fin 4, zpowers a = ComplementsNamedGLP.map (MulAut.conj (complementsNamedGLQRepresentatives i)).toMonoidHom := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have tests := (orderOf_eq_prime_iff.mp order)
  obtain ⟨i,h⟩ := (by decide : ∀ a : ComplementsNamedGL, a^3=1 → a≠1 → ∃ i : Fin 4,
    let x := complementsNamedGLQRepresentatives i*complementsNamedGLU*(complementsNamedGLQRepresentatives i)⁻¹
    a=x ∨ a=x^2) a tests.1 tests.2
  refine ⟨i,?_⟩
  rw [MonoidHom.map_zpowers]
  apply Subgroup.eq_of_le_of_card_ge
  · apply zpowers_le.mpr
    rcases h with eq|eq
    · exact eq ▸ mem_zpowers _
    · exact eq ▸ (zpowers _).pow_mem (mem_zpowers _) 2
  · rw [Nat.card_zpowers,Nat.card_zpowers,order]
    exact le_of_eq (((MulAut.conj (complementsNamedGLQRepresentatives i)).orderOf_eq complementsNamedGLU).trans complementsNamedGLUOrder)

private theorem complementsNamedGLDistinctOrderThreeLines (i j : Fin 4)
    (eq : ComplementsNamedGLP.map (MulAut.conj (complementsNamedGLQRepresentatives i)).toMonoidHom =
      ComplementsNamedGLP.map (MulAut.conj (complementsNamedGLQRepresentatives j)).toMonoidHom) : i=j := by
  have atI : (MulAut.conj (complementsNamedGLQRepresentatives i)) complementsNamedGLU ∈
      ComplementsNamedGLP.map (MulAut.conj (complementsNamedGLQRepresentatives i)).toMonoidHom :=
    ⟨complementsNamedGLU,mem_zpowers _,rfl⟩
  rw [eq] at atI
  obtain ⟨x,hx,hEq⟩ := atI
  change x∈ComplementsNamedGLP at hx
  rw [complementsNamedGLPMem] at hx
  exact (by decide : ∀ (i j : Fin 4) (x : ComplementsNamedGL), x∈complementsNamedGLPWords →
    (complementsNamedGLQRepresentatives j*x*(complementsNamedGLQRepresentatives j)⁻¹)=
      (complementsNamedGLQRepresentatives i*complementsNamedGLU*(complementsNamedGLQRepresentatives i)⁻¹) → i=j)
    i j x hx hEq

private theorem complementsNamedGLConjugationKeepsComplement (K : Subgroup ComplementsNamedGL)
    (comp : ComplementsNamedGLQuaternion.IsComplement' K) (g : ComplementsNamedGL) :
    ComplementsNamedGLQuaternion.IsComplement' (K.map (MulAut.conj g)) := by
  have qa : ComplementsNamedGLQuaternion.map (MulAut.conj g) = ComplementsNamedGLQuaternion :=
    Subgroup.Normal.map_conj_eq ComplementsNamedGLQuaternion g
  apply isComplement'_of_card_mul_and_disjoint
  · rw [Subgroup.card_map_of_injective (MulAut.conj g).injective]
    exact comp.card_mul_card
  · rw [← qa,disjoint_iff_inf_le]
    intro x h
    obtain ⟨q,hq,rfl⟩ := h.1
    obtain ⟨k,hk,eq⟩ := h.2
    have same : k=q := (MulAut.conj g).injective eq
    have qOne := Subgroup.mem_bot.mp ((disjoint_iff_inf_le.mp comp.disjoint) ⟨hq,same ▸ hk⟩)
    apply Subgroup.mem_bot.mpr
    rw [qOne,map_one]

private theorem complementsNamedGLOrderSix (K : Subgroup ComplementsNamedGL)
    (comp : ComplementsNamedGLQuaternion.IsComplement' K) : Nat.card K=6 := by
  have h := comp.card_mul_card
  rw [complementsNamedGLQuaternionCard,complementsNamedGLCard] at h
  omega

private theorem complementsNamedGLDetOneOrderThree {a : ComplementsNamedGL} (order : orderOf a=3) :
    a ∈ ComplementsNamedGLSpecial := by
  have p := pow_orderOf_eq_one a
  rw [order] at p
  have det := congrArg Matrix.GeneralLinearGroup.det p
  rw [map_pow,map_one] at det
  exact MonoidHom.mem_ker.mpr ((by decide : ∀ d : (ZMod 3)ˣ, d^3=1 → d=1) _ det)

private theorem complementsNamedGLDetIntersectionUpper (K : Subgroup ComplementsNamedGL)
    (comp : ComplementsNamedGLQuaternion.IsComplement' K) : Nat.card (K ⊓ ComplementsNamedGLSpecial : Subgroup _ )≤3 := by
  let L := K ⊓ ComplementsNamedGLSpecial
  have qSpecial : ComplementsNamedGLQuaternion ≤ ComplementsNamedGLSpecial :=
    fun _ h => (complementsNamedGLQuaternionByOrder _).mp h |>.1
  let mulPair : ComplementsNamedGLQuaternion × L → ComplementsNamedGLSpecial := fun p =>
    ⟨(p.1 : ComplementsNamedGL)*(p.2 : ComplementsNamedGL),
      ComplementsNamedGLSpecial.mul_mem (qSpecial p.1.property) p.2.property.2⟩
  have dl : Disjoint ComplementsNamedGLQuaternion L := comp.disjoint.mono_right inf_le_left
  have inj : Function.Injective mulPair := by
    intro a b eq
    exact (Subgroup.mul_injective_of_disjoint dl) (congrArg Subtype.val eq)
  have card := Nat.card_le_card_of_injective mulPair inj
  rw [Nat.card_prod,complementsNamedGLQuaternionCard,complementsNamedGLSpecialCard] at card
  change Nat.card L≤3
  omega

private theorem complementsNamedGLDetIntersection (K : Subgroup ComplementsNamedGL)
    (comp : ComplementsNamedGLQuaternion.IsComplement' K) :
    ∃ i : Fin 4, K ⊓ ComplementsNamedGLSpecial =
      ComplementsNamedGLP.map (MulAut.conj (complementsNamedGLQRepresentatives i)).toMonoidHom := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨x,ord⟩ := exists_prime_orderOf_dvd_card' (G:=K) 3
    (complementsNamedGLOrderSix K comp ▸ (by decide : 3∣6))
  have ord' : orderOf (x : ComplementsNamedGL)=3 := (orderOf_injective _ K.subtype_injective x).trans ord
  have xS := complementsNamedGLDetOneOrderThree ord'
  have eq : zpowers (x : ComplementsNamedGL) = K ⊓ ComplementsNamedGLSpecial := by
    apply Subgroup.eq_of_le_of_card_ge (zpowers_le.mpr (show (x : ComplementsNamedGL) ∈ K ⊓ ComplementsNamedGLSpecial from ⟨x.property,xS⟩))
    rw [Nat.card_zpowers,ord']
    exact complementsNamedGLDetIntersectionUpper K comp
  rw [← eq]
  exact complementsNamedAllOrderThreeGL x ord'

private def complementsNamedGLNormalizerWords (a : Fin 3 × Fin 2 × Fin 2) : ComplementsNamedGL :=
  complementsNamedGLU^a.1.val * complementsNamedGLV^a.2.1.val * complementsNamedGLZ^a.2.2.val

private theorem complementsNamedGLNormalizerCriterion (x : ComplementsNamedGL) :
    x∈Subgroup.normalizer (ComplementsNamedGLP : Set ComplementsNamedGL) ↔ ∃ k : Fin 3 × Fin 2 × Fin 2, x=complementsNamedGLNormalizerWords k := by
  rw [Subgroup.mem_normalizer_iff]
  exact (by decide : ∀ x : ComplementsNamedGL,
    (∀ y : ComplementsNamedGL, y∈ComplementsNamedGLP ↔ x*y*x⁻¹∈ComplementsNamedGLP) ↔
    ∃ k : Fin 3 × Fin 2 × Fin 2, x=complementsNamedGLNormalizerWords k) x

theorem complementsNamedGLNormalizerOrder : Nat.card (Subgroup.normalizer (ComplementsNamedGLP : Set ComplementsNamedGL))=12 := by
  let f : Fin 3 × Fin 2 × Fin 2 → Subgroup.normalizer (ComplementsNamedGLP : Set ComplementsNamedGL) :=
    fun k => ⟨complementsNamedGLNormalizerWords k,(complementsNamedGLNormalizerCriterion _).mpr ⟨k,rfl⟩⟩
  have injective : Function.Injective complementsNamedGLNormalizerWords := by decide
  have bij : Function.Bijective f := ⟨fun _ _ h => injective (congrArg Subtype.val h),fun x => by
    obtain ⟨k,h⟩ := (complementsNamedGLNormalizerCriterion _).mp x.property
    exact ⟨k,Subtype.ext h.symm⟩⟩
  exact (Nat.card_congr (Equiv.ofBijective f bij).symm).trans (Nat.card_eq_fintype_card.trans (by decide))

private theorem complementsNamedGLComplementWithP (K : Subgroup ComplementsNamedGL)
    (comp : ComplementsNamedGLQuaternion.IsComplement' K) (meet : K ⊓ ComplementsNamedGLSpecial=ComplementsNamedGLP) :
    K=complementsNamedGLH ∨ K=complementsNamedGLHPrime := by
  have size := complementsNamedGLOrderSix K comp
  have pK : ComplementsNamedGLP ≤ K := meet ▸ inf_le_left
  have KNorm : K ≤ Subgroup.normalizer (ComplementsNamedGLP : Set ComplementsNamedGL) := by
    intro x hx
    apply Subgroup.mem_normalizer_iff.mpr
    intro a
    have det (y : ComplementsNamedGL) :
        Matrix.GeneralLinearGroup.det (x*y*x⁻¹)=Matrix.GeneralLinearGroup.det y := by
      rw [map_mul,map_mul,map_inv,mul_comm (Matrix.GeneralLinearGroup.det x) (Matrix.GeneralLinearGroup.det y),
        mul_assoc,mul_inv_cancel,mul_one]
    constructor
    · intro aP
      have aM : a ∈ K ⊓ ComplementsNamedGLSpecial := meet ▸ aP
      have ker : x*a*x⁻¹ ∈ ComplementsNamedGLSpecial := by
        change Matrix.GeneralLinearGroup.det (x*a*x⁻¹)=1
        rw [det]
        exact aM.2
      exact meet ▸ (show x*a*x⁻¹ ∈ K ⊓ ComplementsNamedGLSpecial from
        ⟨K.mul_mem (K.mul_mem hx aM.1) (K.inv_mem hx),ker⟩)
    · intro aC
      have aM : x*a*x⁻¹ ∈ K ⊓ ComplementsNamedGLSpecial := meet ▸ aC
      have ker : a ∈ ComplementsNamedGLSpecial := by
        have t : Matrix.GeneralLinearGroup.det (x*a*x⁻¹)=1 := aM.2
        rwa [det] at t
      have k := K.mul_mem (K.mul_mem (K.inv_mem hx) aM.1) hx
      have eq : x⁻¹*(x*a*x⁻¹)*x=a := by group
      rw [eq] at k
      exact meet ▸ (show a∈K ⊓ ComplementsNamedGLSpecial from ⟨k,ker⟩)
  have outside : ∃ x : K, (x : ComplementsNamedGL) ∉ ComplementsNamedGLSpecial := by
    by_contra! h
    have incl : K≤ComplementsNamedGLSpecial := fun x hx => h ⟨x,hx⟩
    have ep : K=ComplementsNamedGLP := (inf_eq_left.mpr incl).symm.trans meet
    rw [ep,complementsNamedGLPCard] at size
    omega
  obtain ⟨x,xOut⟩ := outside
  obtain ⟨k,kEq⟩ := (complementsNamedGLNormalizerCriterion _).mp (KNorm x.property)
  have words := (by decide : ∀ k : Fin 3 × Fin 2 × Fin 2,
    Matrix.GeneralLinearGroup.det (complementsNamedGLNormalizerWords k)≠1 →
    (∃ i : Fin 3, complementsNamedGLNormalizerWords k=complementsNamedGLU^i.val*complementsNamedGLV) ∨
    (∃ i : Fin 3, complementsNamedGLNormalizerWords k=complementsNamedGLU^i.val*(complementsNamedGLZ*complementsNamedGLV))) k
    (kEq ▸ xOut)
  have contain (v : ComplementsNamedGL) (i : Fin 3) (eq : (x : ComplementsNamedGL)=complementsNamedGLU^i.val*v) :
      v∈K := by
    have hx := K.mul_mem (K.inv_mem (K.pow_mem (pK (mem_zpowers _)) i.val)) x.property
    rw [eq,inv_mul_cancel_left] at hx
    exact hx
  rcases words with ⟨i,eq⟩|⟨i,eq⟩
  · apply Or.inl
    apply (Subgroup.eq_of_le_of_card_ge ?_ ?_).symm
    · intro y hy
      change y∈complementsNamedGLHWords complementsNamedGLV at hy
      simp only [complementsNamedGLHWords,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at hy
      rcases hy with h|(rfl|rfl|rfl)
      · exact pK ((complementsNamedGLPMem _).mpr h)
      · exact contain _ i (kEq.trans eq)
      · exact K.mul_mem (pK (mem_zpowers _)) (contain _ i (kEq.trans eq))
      · exact K.mul_mem (K.pow_mem (pK (mem_zpowers _)) 2) (contain _ i (kEq.trans eq))
    · rw [complementsNamedGLHCard,size]
  · apply Or.inr
    apply (Subgroup.eq_of_le_of_card_ge ?_ ?_).symm
    · intro y hy
      change y∈complementsNamedGLHWords (complementsNamedGLZ*complementsNamedGLV) at hy
      simp only [complementsNamedGLHWords,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at hy
      rcases hy with h|(rfl|rfl|rfl)
      · exact pK ((complementsNamedGLPMem _).mpr h)
      · exact contain _ i (kEq.trans eq)
      · exact K.mul_mem (pK (mem_zpowers _)) (contain _ i (kEq.trans eq))
      · exact K.mul_mem (K.pow_mem (pK (mem_zpowers _)) 2) (contain _ i (kEq.trans eq))
    · rw [complementsNamedGLHPrimeCard,size]

private theorem complementsNamedGLSpecialStable (e : MulAut ComplementsNamedGL) (g : ComplementsNamedGL)
    (eq : e=MulAut.conj g) : ComplementsNamedGLSpecial.map e.toMonoidHom=ComplementsNamedGLSpecial := by
  subst e
  exact Subgroup.Normal.map_conj_eq ComplementsNamedGLSpecial g

private theorem complementsNamedMapUndo {G : Type*} [Group G] (K : Subgroup G) (e : MulAut G) :
    (K.map e.toMonoidHom).map e.symm.toMonoidHom=K := by
  rw [Subgroup.map_map]
  have hom : e.symm.toMonoidHom.comp e.toMonoidHom=MonoidHom.id _ :=
    MonoidHom.ext fun x => e.symm_apply_apply x
  rw [hom,Subgroup.map_id]

private theorem complementsNamedGLHDetOne : complementsNamedGLH ⊓ ComplementsNamedGLSpecial = ComplementsNamedGLP := by
  ext x
  exact (by decide : ∀ x : ComplementsNamedGL, x∈complementsNamedGLH ∧
    Matrix.GeneralLinearGroup.det x=1 ↔ x∈ComplementsNamedGLP) x

private theorem complementsNamedGLHPrimeDetOne : complementsNamedGLHPrime ⊓ ComplementsNamedGLSpecial = ComplementsNamedGLP := by
  ext x
  exact (by decide : ∀ x : ComplementsNamedGL, x∈complementsNamedGLHPrime ∧
    Matrix.GeneralLinearGroup.det x=1 ↔ x∈ComplementsNamedGLP) x

private abbrev complementsNamedGLFamily (b : Bool) : Subgroup ComplementsNamedGL :=
  if b then complementsNamedGLHPrime else complementsNamedGLH

private theorem complementsNamedGLFamilyIsComplement (b : Bool) :
    ComplementsNamedGLQuaternion.IsComplement' (complementsNamedGLFamily b) := by
  cases b
  · exact complementsNamedGLTwoComplements.1
  · exact complementsNamedGLTwoComplements.2

private theorem complementsNamedGLFamilyDetOne (b : Bool) :
    complementsNamedGLFamily b ⊓ ComplementsNamedGLSpecial = ComplementsNamedGLP := by
  cases b
  · exact complementsNamedGLHDetOne
  · exact complementsNamedGLHPrimeDetOne

private theorem complementsNamedGLFamilyDistinct : complementsNamedGLH ≠ complementsNamedGLHPrime := by
  intro eq
  have yes : complementsNamedGLV∈complementsNamedGLH := by decide
  exact (by decide : complementsNamedGLV∉complementsNamedGLHPrime) (eq ▸ yes)

private theorem complementsNamedGLFamilyInjective : Function.Injective complementsNamedGLFamily := by
  intro a b eq
  cases a <;> cases b
  · rfl
  · exact (complementsNamedGLFamilyDistinct eq).elim
  · exact (complementsNamedGLFamilyDistinct eq.symm).elim
  · rfl

private theorem complementsNamedGLAllComplements (K : Subgroup ComplementsNamedGL)
    (comp : ComplementsNamedGLQuaternion.IsComplement' K) : ∃ i : Fin 4, ∃ b : Bool,
    K=(complementsNamedGLFamily b).map (MulAut.conj (complementsNamedGLQRepresentatives i)).toMonoidHom := by
  obtain ⟨i,hi⟩ := complementsNamedGLDetIntersection K comp
  let r := complementsNamedGLQRepresentatives i
  let e := MulAut.conj r
  let L := K.map e.symm.toMonoidHom
  have ci : e.symm=MulAut.conj r⁻¹ := by
    change (MulAut.conj r)⁻¹=MulAut.conj r⁻¹
    exact (map_inv MulAut.conj r).symm
  have compL : ComplementsNamedGLQuaternion.IsComplement' L := by
    change ComplementsNamedGLQuaternion.IsComplement' (K.map e.symm.toMonoidHom)
    rw [ci]
    exact complementsNamedGLConjugationKeepsComplement K comp r⁻¹
  have interL : L ⊓ ComplementsNamedGLSpecial=ComplementsNamedGLP := by
    change K.map e.symm.toMonoidHom ⊓ ComplementsNamedGLSpecial=ComplementsNamedGLP
    nth_rewrite 1 [← complementsNamedGLSpecialStable e.symm r⁻¹ ci]
    rw [← Subgroup.map_inf _ _ _ e.symm.injective,hi]
    exact complementsNamedMapUndo ComplementsNamedGLP e
  rcases complementsNamedGLComplementWithP L compL interL with eq|eq
  · exact ⟨i,false,(complementsNamedMapUndo K e.symm).symm.trans
      (congrArg (fun T : Subgroup ComplementsNamedGL => T.map e.toMonoidHom) eq)⟩
  · exact ⟨i,true,(complementsNamedMapUndo K e.symm).symm.trans
      (congrArg (fun T : Subgroup ComplementsNamedGL => T.map e.toMonoidHom) eq)⟩

private def complementsNamedGLLabels (ib : Fin 4 × Bool) : {K : Subgroup ComplementsNamedGL //
    ComplementsNamedGLQuaternion.IsComplement' K} :=
  ⟨(complementsNamedGLFamily ib.2).map (MulAut.conj (complementsNamedGLQRepresentatives ib.1)).toMonoidHom,
    complementsNamedGLConjugationKeepsComplement _ (complementsNamedGLFamilyIsComplement _) _⟩

private theorem complementsNamedGLLabelsBijective : Function.Bijective complementsNamedGLLabels := by
  constructor
  · rintro ⟨i,a⟩ ⟨j,b⟩ same
    have eq := congrArg Subtype.val same
    change (complementsNamedGLFamily a).map (MulAut.conj (complementsNamedGLQRepresentatives i)).toMonoidHom =
      (complementsNamedGLFamily b).map (MulAut.conj (complementsNamedGLQRepresentatives j)).toMonoidHom at eq
    have ei : (complementsNamedGLFamily a).map (MulAut.conj (complementsNamedGLQRepresentatives i)).toMonoidHom ⊓
        ComplementsNamedGLSpecial = ComplementsNamedGLP.map (MulAut.conj (complementsNamedGLQRepresentatives i)).toMonoidHom := by
      nth_rewrite 1 [← complementsNamedGLSpecialStable _ _ rfl]
      rw [← Subgroup.map_inf _ _ _ (MulAut.conj _).injective,complementsNamedGLFamilyDetOne]
    have ej : (complementsNamedGLFamily b).map (MulAut.conj (complementsNamedGLQRepresentatives j)).toMonoidHom ⊓
        ComplementsNamedGLSpecial = ComplementsNamedGLP.map (MulAut.conj (complementsNamedGLQRepresentatives j)).toMonoidHom := by
      nth_rewrite 1 [← complementsNamedGLSpecialStable _ _ rfl]
      rw [← Subgroup.map_inf _ _ _ (MulAut.conj _).injective,complementsNamedGLFamilyDetOne]
    have ij := complementsNamedGLDistinctOrderThreeLines i j
      (ei.symm.trans ((congrArg (· ⊓ ComplementsNamedGLSpecial) eq).trans ej))
    subst j
    have inv := congrArg (fun L : Subgroup ComplementsNamedGL =>
      L.map (MulAut.conj (complementsNamedGLQRepresentatives i)).symm.toMonoidHom) eq
    rw [complementsNamedMapUndo,complementsNamedMapUndo] at inv
    exact Prod.ext rfl (complementsNamedGLFamilyInjective inv)
  · intro K
    obtain ⟨i,b,eq⟩ := complementsNamedGLAllComplements K K.property
    exact ⟨(i,b),Subtype.ext eq.symm⟩

theorem complementsNamedGLEightComplements : Nat.card
    {K : Subgroup ComplementsNamedGL // ComplementsNamedGLQuaternion.IsComplement' K} = 8 :=
  (Nat.card_congr (Equiv.ofBijective complementsNamedGLLabels complementsNamedGLLabelsBijective).symm).trans
    (Nat.card_eq_fintype_card.trans (by decide))

private theorem complementsNamedGLDeterminantGraph (x : complementsNamedGLH) :
    ((if Matrix.GeneralLinearGroup.det (x : ComplementsNamedGL)=1 then 1 else complementsNamedGLZ) *
      (x : ComplementsNamedGL)) ∈ complementsNamedGLHPrime :=
  (by decide : ∀ x : complementsNamedGLH,
    ((if Matrix.GeneralLinearGroup.det (x : ComplementsNamedGL)=1 then 1 else complementsNamedGLZ) *
      (x : ComplementsNamedGL)) ∈ complementsNamedGLHPrime) x

private theorem complementsNamedGLNonprincipal : ¬ ∃ n : ComplementsNamedGLQuaternion,
    ∀ x : complementsNamedGLH, (n : ComplementsNamedGL)*(x : ComplementsNamedGL)*(n : ComplementsNamedGL)⁻¹*
      (x : ComplementsNamedGL)⁻¹ = if Matrix.GeneralLinearGroup.det (x : ComplementsNamedGL)=1 then 1 else complementsNamedGLZ := by
  rintro ⟨n,h⟩
  let u : complementsNamedGLH := ⟨complementsNamedGLU,by decide⟩
  let v : complementsNamedGLH := ⟨complementsNamedGLV,by decide⟩
  have hu := h u
  change (n : ComplementsNamedGL)*complementsNamedGLU*(n : ComplementsNamedGL)⁻¹*complementsNamedGLU⁻¹ = _ at hu
  have detU : Matrix.GeneralLinearGroup.det (u : ComplementsNamedGL)=1 := by decide
  rw [ite_eq_left detU] at hu
  have comm : Commute (n : ComplementsNamedGL) complementsNamedGLU := by
    change (n : ComplementsNamedGL)*complementsNamedGLU = complementsNamedGLU*(n : ComplementsNamedGL)
    calc
      _ = ((n : ComplementsNamedGL)*complementsNamedGLU*(n : ComplementsNamedGL)⁻¹*complementsNamedGLU⁻¹)*
          complementsNamedGLU*(n : ComplementsNamedGL) := by group
      _ = _ := by rw [hu,one_mul]
  have vn := h v
  have detV : Matrix.GeneralLinearGroup.det (v : ComplementsNamedGL)≠1 := by decide
  rw [ite_eq_right detV] at vn
  have fixed : Commute (n : ComplementsNamedGL) (v : ComplementsNamedGL) := by
    rcases (complementsNamedGLQuaternionCentralizesU n).mp comm with eq|eq
    · rw [eq]; exact Commute.one_left _
    · rw [eq]; exact complementsNamedGLZCentral _
  have one : (n : ComplementsNamedGL)*(v : ComplementsNamedGL)*(n : ComplementsNamedGL)⁻¹*(v : ComplementsNamedGL)⁻¹=1 := by
    rw [fixed.eq,mul_assoc (v : ComplementsNamedGL) (n : ComplementsNamedGL),mul_inv_cancel,mul_one,mul_inv_cancel]
  exact complementsNamedGLZ_ne (vn.symm.trans one)

theorem complementsNamedGLHAndHPrimeNotConjugate :
    ¬ ∃ g : ComplementsNamedGL, subgroupConjugate complementsNamedGLH g=complementsNamedGLHPrime := by
  intro conj
  obtain ⟨n,eq⟩ := (complementsConjugateIffByNormal _
    (complementsNamedConditionOfMathlib complementsNamedGLTwoComplements.1)).mp conj
  apply complementsNamedGLNonprincipal
  refine ⟨n,?_⟩
  intro x
  let d := if Matrix.GeneralLinearGroup.det (x : ComplementsNamedGL)=1 then 1 else complementsNamedGLZ
  have hPrime : d*(x : ComplementsNamedGL)∈complementsNamedGLHPrime := complementsNamedGLDeterminantGraph x
  have nPrime : (n : ComplementsNamedGL)*(x : ComplementsNamedGL)*(n : ComplementsNamedGL)⁻¹ ∈ complementsNamedGLHPrime :=
    eq ▸ ⟨x,x.property,rfl⟩
  have dQ : d∈ComplementsNamedGLQuaternion := by
    dsimp [d]
    split_ifs
    · exact ComplementsNamedGLQuaternion.one_mem
    · decide
  have nQ : (n : ComplementsNamedGL)*(x : ComplementsNamedGL)*(n : ComplementsNamedGL)⁻¹*(x : ComplementsNamedGL)⁻¹ ∈
      ComplementsNamedGLQuaternion := by
    have a := complementsNamedGLQuaternionNormal.conj_mem (n : ComplementsNamedGL)⁻¹
      (ComplementsNamedGLQuaternion.inv_mem n.property) (x : ComplementsNamedGL)
    have mem := ComplementsNamedGLQuaternion.mul_mem n.property a
    simpa only [mul_assoc] using mem
  have vQ : ((n : ComplementsNamedGL)*(x : ComplementsNamedGL)*(n : ComplementsNamedGL)⁻¹)*(d*(x : ComplementsNamedGL))⁻¹ ∈
    ComplementsNamedGLQuaternion := by
    rw [_root_.mul_inv_rev,← mul_assoc]
    exact ComplementsNamedGLQuaternion.mul_mem nQ (ComplementsNamedGLQuaternion.inv_mem dQ)
  have vH := complementsNamedGLHPrime.mul_mem nPrime (complementsNamedGLHPrime.inv_mem hPrime)
  have cone := Subgroup.mem_bot.mp ((disjoint_iff_inf_le.mp complementsNamedGLTwoComplements.2.disjoint) ⟨vQ,vH⟩)
  have same := mul_inv_eq_one.mp cone
  change (n : ComplementsNamedGL)*(x : ComplementsNamedGL)*(n : ComplementsNamedGL)⁻¹ = d*(x : ComplementsNamedGL) at same
  simpa only [mul_assoc,mul_inv_cancel,mul_one] using congrArg (·*(x : ComplementsNamedGL)⁻¹) same

theorem complementsNamedGLCentralizerOfEach (b : Bool) (n : ComplementsNamedGLQuaternion) :
    (∀ x : complementsNamedGLFamily b, Commute (n : ComplementsNamedGL) (x : ComplementsNamedGL)) ↔
    (n : ComplementsNamedGL)=1 ∨ (n : ComplementsNamedGL)=complementsNamedGLZ := by
  have uMem : complementsNamedGLU∈complementsNamedGLFamily b := by
    cases b
    · change complementsNamedGLU∈complementsNamedGLH
      decide
    · change complementsNamedGLU∈complementsNamedGLHPrime
      decide
  constructor
  · intro hn
    exact (complementsNamedGLQuaternionCentralizesU n).mp (hn ⟨_,uMem⟩)
  · rintro (eq|eq) x
    · rw [eq]; exact Commute.one_left _
    · rw [eq]; exact complementsNamedGLZCentral _

theorem complementsNamedGLConjugacyClassSize (b : Bool) :
    Nat.card {K : Subgroup ComplementsNamedGL // ∃ g : ComplementsNamedGL,
      subgroupConjugate (complementsNamedGLFamily b) g = K} = 4 := by
  let f : Fin 4 → {K : Subgroup ComplementsNamedGL // ∃ g : ComplementsNamedGL,
      subgroupConjugate (complementsNamedGLFamily b) g=K} := fun i =>
    ⟨subgroupConjugate (complementsNamedGLFamily b) (complementsNamedGLQRepresentatives i),⟨_,rfl⟩⟩
  have bij : Function.Bijective f := by
    constructor
    · intro i j eq
      have projected : (f i).val=(f j).val := congrArg (fun x => x.val) eq
      have h : complementsNamedGLLabels (i,b)=complementsNamedGLLabels (j,b) :=
        Subtype.ext projected
      exact congrArg Prod.fst (complementsNamedGLLabelsBijective.1 h)
    · intro K
      have comp := complementsNamedConditionOfMathlib (complementsNamedGLFamilyIsComplement b)
      obtain ⟨n,eq⟩ := (complementsConjugateIffByNormal _ comp).mp K.property
      obtain ⟨i,h|h⟩ := complementsNamedGLQRepsUpToCentral n
      · rw [h] at eq
        exact ⟨i,Subtype.ext eq⟩
      · have centralAut : MulAut.conj complementsNamedGLZ=1 := by
          apply MulEquiv.ext
          intro x
          change complementsNamedGLZ*x*complementsNamedGLZ⁻¹=x
          rw [(complementsNamedGLZCentral x).eq,mul_assoc,mul_inv_cancel,mul_one]
        have fixes (L : Subgroup ComplementsNamedGL) : subgroupConjugate L complementsNamedGLZ=L := by
          unfold subgroupConjugate
          rw [centralAut]
          exact Subgroup.map_id L
        rw [h,subgroupConjugateComposite,fixes] at eq
        exact ⟨i,Subtype.ext eq⟩
  exact (Nat.card_congr (Equiv.ofBijective f bij).symm).trans (Nat.card_fin 4)

def complementsNamedSLP : Subgroup ComplementsNamedSL := zpowers complementsNamedSLU

private theorem complementsNamedSLUOrder : orderOf complementsNamedSLU=3 :=
  (orderOf_injective _ complementsNamedSLInclusion_injective complementsNamedSLU).symm.trans complementsNamedGLUOrder

private def complementsNamedSLQRepresentatives (i : Fin 4) : ComplementsNamedSL :=
  ![1,internalSemiEx20I,internalSemiEx20J,internalSemiEx20K] i

private theorem complementsNamedSLQRepresentativeMem (i : Fin 4) :
    complementsNamedSLQRepresentatives i ∈ InternalSemiEx20Q := by
  let : DecidablePred (· ∈ InternalSemiEx20Q) := fun A =>
    inferInstanceAs (Decidable (∃ h : InternalSemiQ8, internalSemiEx20QuaternionHom h=A))
  exact (by decide : ∀ i : Fin 4, complementsNamedSLQRepresentatives i ∈ InternalSemiEx20Q) i

private theorem complementsNamedSLQCard : Nat.card InternalSemiEx20Q=8 :=
  (Nat.card_congr internalSemiEx20QuaternionIso.symm.toEquiv).trans (Nat.card_eq_fintype_card.trans (by decide))

private theorem complementsNamedSLPComplement : InternalSemiEx20Q.IsComplement' complementsNamedSLP := by
  have p : Nat.card complementsNamedSLP=3 := (Nat.card_zpowers _).trans complementsNamedSLUOrder
  apply isComplement'_of_coprime
  · rw [complementsNamedSLQCard,p,complementsNamedSLCard]
  · rw [complementsNamedSLQCard,p]
    decide

private theorem complementsNamedSLAllComplements (K : Subgroup ComplementsNamedSL)
    (comp : InternalSemiEx20Q.IsComplement' K) : ∃ i : Fin 4,
    K=subgroupConjugate complementsNamedSLP (complementsNamedSLQRepresentatives i) := by
  have mc := comp.card_mul_card
  rw [complementsNamedSLQCard,complementsNamedSLCard] at mc
  change 8*Nat.card K=24 at mc
  have size : Nat.card K=3 := by omega
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have dvd : 3∣Nat.card K := by rw [size]
  obtain ⟨a,ord⟩ := exists_prime_orderOf_dvd_card' (G:=K) 3 dvd
  have oA : orderOf (a : ComplementsNamedSL)=3 := (orderOf_injective _ K.subtype_injective a).trans ord
  have eq : zpowers (a : ComplementsNamedSL)=K := by
    apply Subgroup.eq_of_le_of_card_ge (zpowers_le.mpr a.property)
    rw [Nat.card_zpowers,oA,size]
  have tests := (orderOf_eq_prime_iff.mp oA)
  obtain ⟨i,h⟩ := (by decide : ∀ a : ComplementsNamedSL, a^3=1 → a≠1 → ∃ i : Fin 4,
    let x := complementsNamedSLQRepresentatives i*complementsNamedSLU*(complementsNamedSLQRepresentatives i)⁻¹
    a=x ∨ a=x^2) a tests.1 tests.2
  refine ⟨i,?_⟩
  rw [← eq,subgroupConjugate,complementsNamedSLP,MonoidHom.map_zpowers]
  apply Subgroup.eq_of_le_of_card_ge
  · apply zpowers_le.mpr
    rcases h with eq|eq
    · exact eq ▸ mem_zpowers _
    · exact eq ▸ (zpowers _).pow_mem (mem_zpowers _) 2
  · rw [Nat.card_zpowers,Nat.card_zpowers,oA]
    exact le_of_eq (((MulAut.conj (complementsNamedSLQRepresentatives i)).orderOf_eq complementsNamedSLU).trans complementsNamedSLUOrder)

theorem complementsNamedSLAllComplementsConjugateByQ (K : Subgroup ComplementsNamedSL)
    (comp : InternalSemiEx20Q.IsComplement' K) : ∃ n : InternalSemiEx20Q,
      subgroupConjugate complementsNamedSLP (n : ComplementsNamedSL)=K := by
  obtain ⟨i,rfl⟩ := complementsNamedSLAllComplements K comp
  exact ⟨⟨_,complementsNamedSLQRepresentativeMem i⟩,rfl⟩

private theorem complementsNamedSLConjugatesDiffer (i j : Fin 4) (eq :
    subgroupConjugate complementsNamedSLP (complementsNamedSLQRepresentatives i) =
      subgroupConjugate complementsNamedSLP (complementsNamedSLQRepresentatives j)) : i=j := by
  have map := congrArg (fun K : Subgroup ComplementsNamedSL => K.map complementsNamedSLInclusion) eq
  unfold subgroupConjugate at map
  rw [Subgroup.map_map,Subgroup.map_map] at map
  have comm (k : Fin 4) :
      complementsNamedSLInclusion.comp (MulAut.conj (complementsNamedSLQRepresentatives k)).toMonoidHom =
        (MulAut.conj (complementsNamedGLQRepresentatives k)).toMonoidHom.comp complementsNamedSLInclusion := by
    apply MonoidHom.ext
    intro x
    change complementsNamedSLInclusion (complementsNamedSLQRepresentatives k*x*(complementsNamedSLQRepresentatives k)⁻¹) =
      complementsNamedGLQRepresentatives k * complementsNamedSLInclusion x * (complementsNamedGLQRepresentatives k)⁻¹
    have re : complementsNamedSLInclusion (complementsNamedSLQRepresentatives k)=complementsNamedGLQRepresentatives k :=
      (by decide : ∀ k : Fin 4, complementsNamedSLInclusion (complementsNamedSLQRepresentatives k)=complementsNamedGLQRepresentatives k) k
    rw [map_mul,map_mul,map_inv,re]
  rw [comm i,comm j,← Subgroup.map_map,← Subgroup.map_map,complementsNamedSLP,MonoidHom.map_zpowers] at map
  exact complementsNamedGLDistinctOrderThreeLines i j map

theorem complementsNamedSLFourComplements : Nat.card
    {K : Subgroup ComplementsNamedSL // InternalSemiEx20Q.IsComplement' K} = 4 := by
  let f : Fin 4 → {K : Subgroup ComplementsNamedSL // InternalSemiEx20Q.IsComplement' K} := fun i =>
    ⟨subgroupConjugate complementsNamedSLP (complementsNamedSLQRepresentatives i),
      (isComplement'_of_disjoint_and_mul_eq_univ
        (disjoint_iff_inf_le.mpr (le_of_eq (conjugateOfComplement _
          (complementsNamedConditionOfMathlib complementsNamedSLPComplement) (complementsNamedSLQRepresentatives i)).2))
        ((internalFactorisesIffFullProduct _ _).mp (conjugateOfComplement _
          (complementsNamedConditionOfMathlib complementsNamedSLPComplement) (complementsNamedSLQRepresentatives i)).1))⟩
  have bij : Function.Bijective f :=
    ⟨fun i j eq => complementsNamedSLConjugatesDiffer i j (congrArg Subtype.val eq),fun K => by
      obtain ⟨i,h⟩ := complementsNamedSLAllComplements K K.property
      exact ⟨i,Subtype.ext h.symm⟩⟩
  exact (Nat.card_congr (Equiv.ofBijective f bij).symm).trans (Nat.card_fin 4)

end NamedLinearCatalog

end

section

section NamedNonSplittingAndFalse

open Subgroup Equiv.Perm
open Arche.Lessons.Products.InternalSemidirectProducts
open Arche.Lessons.Homomorphisms.Automorphisms
open Arche.Lessons.Homomorphisms.SimpleGroups
open scoped Pointwise

theorem complementsNamedIntegersNoComplement (n : ℤ) (large : 2≤n) :
    ¬ ∃ H : AddSubgroup ℤ, IsCompl (AddSubgroup.zmultiples n) H := by
  rintro ⟨H,comp⟩
  obtain ⟨m,rfl⟩ := (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq H).mp inferInstance
  by_cases zero : m=0
  · subst m
    have top := comp.sup_eq_top
    have zeroGroup : AddSubgroup.zmultiples (0 : ℤ)=⊥ := by
      ext x
      simp
    rw [zeroGroup,sup_bot_eq] at top
    have oneMem : (1 : ℤ) ∈ AddSubgroup.zmultiples n := top.symm ▸ AddSubgroup.mem_top 1
    have dvd : n∣1 := by
      obtain ⟨k,hk⟩ := oneMem
      exact ⟨k,by simpa [mul_comm] using hk.symm⟩
    have eq := Int.eq_one_of_dvd_one (by omega : 0≤n) dvd
    omega
  · have inBoth : n*m ∈ AddSubgroup.zmultiples n ⊓ AddSubgroup.zmultiples m := by
      refine ⟨?_,?_⟩
      · exact ⟨m,mul_comm m n⟩
      · exact ⟨n,rfl⟩
    have id := AddSubgroup.mem_bot.mp ((disjoint_iff_inf_le.mp comp.disjoint) inBoth)
    exact (mul_ne_zero (by omega : n≠0) zero) id

private def complementsNamedV4Line (a : AutomorphismsV4) : Subgroup AutomorphismsV4 := zpowers a

private theorem complementsNamedV4EveryNonidentityOrder (x : AutomorphismsV4) (hx : x≠1) : orderOf x=2 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact orderOf_eq_prime ((by decide : ∀ x : AutomorphismsV4, x^2=1) x) hx

private theorem complementsNamedV4DistinctLineComplement (x y : AutomorphismsV4)
    (hx : x≠1) (hy : y≠1) (distinct : x≠y) :
    (complementsNamedV4Line x).IsComplement' (complementsNamedV4Line y) := by
  have ox := complementsNamedV4EveryNonidentityOrder x hx
  have oy := complementsNamedV4EveryNonidentityOrder y hy
  apply isComplement'_of_card_mul_and_disjoint
  · rw [complementsNamedV4Line,complementsNamedV4Line,Nat.card_zpowers,Nat.card_zpowers,ox,oy,Nat.card_eq_fintype_card]
    decide
  · rw [disjoint_iff_inf_le]
    intro g hg
    rcases (complementsOrderTwoMembers ox _).mp hg.1 with h|h
    · exact Subgroup.mem_bot.mpr h
    · have choice := (complementsOrderTwoMembers oy _).mp (h ▸ hg.2)
      exact (choice.elim hx distinct).elim

theorem complementsNamedV4TwoNonconjugate :
    (complementsNamedV4Line automorphismsV4a).IsComplement' (complementsNamedV4Line automorphismsV4b) ∧
    (complementsNamedV4Line automorphismsV4a).IsComplement' (complementsNamedV4Line automorphismsV4c) ∧
    ¬ ∃ g : AutomorphismsV4, subgroupConjugate (complementsNamedV4Line automorphismsV4b) g =
      complementsNamedV4Line automorphismsV4c := by
  refine ⟨complementsNamedV4DistinctLineComplement _ _ (by decide) (by decide) (by decide),
    complementsNamedV4DistinctLineComplement _ _ (by decide) (by decide) (by decide),?_⟩
  rintro ⟨g,hg⟩
  have id : MulAut.conj g = 1 := by
    apply MulEquiv.ext
    intro x
    change g*x*g⁻¹=x
    rw [mul_comm g x,mul_assoc,mul_inv_cancel,mul_one]
  change (complementsNamedV4Line automorphismsV4b).map (MulAut.conj g).toMonoidHom = _ at hg
  rw [id] at hg
  change (complementsNamedV4Line automorphismsV4b).map (MonoidHom.id _) = _ at hg
  rw [Subgroup.map_id] at hg
  have hB : automorphismsV4b∈complementsNamedV4Line automorphismsV4b := mem_zpowers _
  rw [hg] at hB
  have order := complementsNamedV4EveryNonidentityOrder automorphismsV4c (by decide)
  have h := (complementsOrderTwoMembers order _).mp hB
  exact (by decide : ¬ (automorphismsV4b=1 ∨ automorphismsV4b=automorphismsV4c)) h

theorem complementsNamedNoSmallerTwoComplements {G : Type*} [Group G] [Finite G] (small : Nat.card G<4)
    (N H K : Subgroup G) (h : N.IsComplement' H) (k : N.IsComplement' K) : H=K := by
  rcases internalSemiNoSmallerProperSubgroup small N with rfl|rfl
  · exact (isComplement'_bot_left.mp h).trans (isComplement'_bot_left.mp k).symm
  · exact (isComplement'_top_left.mp h).trans (isComplement'_top_left.mp k).symm

private def complementsNamedD4CentreFinset : Finset AutomorphismsD4 := {1,automorphismsD4r^2}
private def complementsNamedD4OrderFourFinset (i : Fin 3) : Finset AutomorphismsD4 :=
  ![{1,automorphismsD4r,automorphismsD4r^2,automorphismsD4r^3},
    {1,automorphismsD4r^2,automorphismsD4s,automorphismsD4r^2*automorphismsD4s},
    {1,automorphismsD4r^2,automorphismsD4r*automorphismsD4s,automorphismsD4r^3*automorphismsD4s}] i

private instance complementsNamedD4CentreDec : DecidablePred (· ∈ simpleExamplesD4Centre) :=
  fun x => inferInstanceAs (Decidable (x∈complementsNamedD4CentreFinset))
private instance complementsNamedD4OrderFourDec (i : Fin 3) : DecidablePred (· ∈ simpleExamplesD4Maxim i) :=
  fun x => inferInstanceAs (Decidable (x∈complementsNamedD4OrderFourFinset i))

private theorem complementsNamedD4CentreCard : Nat.card simpleExamplesD4Centre=2 :=
  Nat.card_eq_fintype_card.trans (by decide)

private theorem complementsNamedD4Card : Nat.card AutomorphismsD4=8 := Nat.card_eq_fintype_card.trans (by decide)

theorem complementsNamedD4CentreNoComplement : ¬∃ H, simpleExamplesD4Centre.IsComplement' H := by
  rintro ⟨H,comp⟩
  have h := comp.card_mul_card
  rw [complementsNamedD4CentreCard,complementsNamedD4Card] at h
  have card : Nat.card H=4 := by omega
  have index := H.card_mul_index
  rw [complementsNamedD4Card,card] at index
  have normal := normal_of_index_eq_two (by omega : H.index=2)
  have catalog := (simpleExamplesD4NormalLattice H).1.mp normal
  have member : automorphismsD4r^2 ∈ H := by
    rcases catalog with h|h|⟨i,rfl⟩|h
    · rw [h,Subgroup.card_bot] at card
      omega
    · rw [h,complementsNamedD4CentreCard] at card
      omega
    · exact (by decide : ∀ i : Fin 3, automorphismsD4r^2∈simpleExamplesD4Maxim i) i
    · rw [h,Subgroup.card_top,complementsNamedD4Card] at card
      omega
  have mem := (disjoint_iff_inf_le.mp comp.disjoint)
    (show automorphismsD4r^2 ∈ simpleExamplesD4Centre ⊓ H from ⟨by change automorphismsD4r^2 ∈ complementsNamedD4CentreFinset; decide,member⟩)
  exact (by decide : automorphismsD4r^2≠1) (Subgroup.mem_bot.mp mem)

theorem complementsNamedNoSmallerProperNestedCounterexample {G : Type*} [Group G] [Finite G]
    (size : Nat.card G<8) (N M : Subgroup G) (proper : N≠⊤) (inside : M≤N)
    (Nsplit : ∃ H, N.IsComplement' H) : ∃ K, M.IsComplement' K := by
  by_cases eq : M=N
  · exact eq ▸ Nsplit
  by_cases trivial : M=⊥
  · exact ⟨⊤,trivial ▸ Subgroup.isComplement'_bot_top⟩
  have sizeN : 4≤Nat.card N := by
    by_contra! h
    have options := internalSemiNoSmallerProperSubgroup h (M.subgroupOf N)
    have equiv := Subgroup.subgroupOfEquivOfLe inside
    rcases options with zero|top
    · have card := Nat.card_congr equiv.toEquiv
      rw [zero,Subgroup.card_bot] at card
      exact trivial (Subgroup.card_eq_one.mp card.symm)
    · have inc : N≤M := fun x hx =>
        show (⟨x,hx⟩ : N) ∈ M.subgroupOf N from top.symm ▸ Subgroup.mem_top _
      exact eq (le_antisymm inside inc)
  obtain ⟨H,comp⟩ := Nsplit
  have hTwo : 2≤Nat.card H := by
    have pos : 0 < Nat.card H := Nat.card_pos
    by_contra! h
    have one : Nat.card H=1 := by omega
    have bot' := Subgroup.card_eq_one.mp one
    exact proper (Subgroup.isComplement'_bot_right.mp (bot' ▸ comp))
  have ratio := comp.card_mul_card
  have bound := Nat.mul_le_mul sizeN hTwo
  omega

theorem complementsNamedUniqueInvolutionCentral {G : Type*} [Group G] {z : G}
    (order : orderOf z=2) (unique : ∀ x : G, orderOf x=2 → x=z) : z∈Subgroup.center G := by
  apply Subgroup.mem_center_iff.mpr
  intro g
  have eq := unique (MulAut.conj g z) (((MulAut.conj g).orderOf_eq z).trans order)
  change g*z*g⁻¹=z at eq
  simpa only [mul_assoc,inv_mul_cancel,mul_one] using congrArg (·*g) eq

theorem complementsNamedCentreObstruction {G : Type*} [Group G] [Finite G] {z : G}
    (order : orderOf z=2) (unique : ∀ x : G, orderOf x=2 → x=z)
    (even : 2∣(Subgroup.center G).index) : ¬∃ H, (Subgroup.center G).IsComplement' H := by
  rintro ⟨H,comp⟩
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have dvd : 2∣Nat.card H := comp.symm.index_eq_card ▸ even
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' (G:=H) 2 dvd
  have eq : (x : G)=z := unique _ ((orderOf_injective _ H.subtype_injective x).trans hx)
  have inBoth : z∈Subgroup.center G ⊓ H :=
    ⟨complementsNamedUniqueInvolutionCentral order unique,eq ▸ x.property⟩
  have zOne := Subgroup.mem_bot.mp ((disjoint_iff_inf_le.mp comp.disjoint) inBoth)
  rw [zOne,orderOf_one] at order
  omega

theorem complementsNamedQ8CentreNoComplement : ¬∃ H, (Subgroup.center InternalSemiQ8).IsComplement' H := by
  have card : Nat.card (Subgroup.center InternalSemiQ8)=2 := by
    have eq : Subgroup.center InternalSemiQ8 = simpleExamplesQuaternionCentre := by
      ext g
      rw [Subgroup.mem_center_iff]
      exact (by decide : ∀ g : InternalSemiQ8, (∀ h : InternalSemiQ8,h*g=g*h) ↔
        g∈({1,internalSemiQ8MinusOne} : Finset _)) g
    rw [eq]
    let : DecidablePred (· ∈ simpleExamplesQuaternionCentre) := fun g =>
      inferInstanceAs (Decidable (g∈({1,internalSemiQ8MinusOne} : Finset _)))
    exact Nat.card_eq_fintype_card.trans (by decide)
  have idx := (Subgroup.center InternalSemiQ8).card_mul_index
  rw [card,Nat.card_eq_fintype_card] at idx
  change 2*(Subgroup.center InternalSemiQ8).index=8 at idx
  apply complementsNamedCentreObstruction ((internalSemiQ8UniqueInvolution internalSemiQ8MinusOne).mpr rfl)
    (fun x => (internalSemiQ8UniqueInvolution x).mp)
  omega

private def complementsNamedS3Tau : AutomorphismsS3 := automorphismsS3t12

private def complementsNamedS3SignLift : ℤˣ →* AutomorphismsS3 where
  toFun x := if x=1 then 1 else complementsNamedS3Tau
  map_one' := by decide
  map_mul' x y := by
    rcases Int.units_eq_one_or x with rfl|rfl <;> rcases Int.units_eq_one_or y with rfl|rfl <;> decide

def complementsNamedS3Retraction : AutomorphismsS3 →* zpowers complementsNamedS3Tau :=
  (complementsNamedS3SignLift.comp Equiv.Perm.sign).codRestrict _ (fun σ => by
    change (if sign σ=1 then 1 else complementsNamedS3Tau)∈zpowers complementsNamedS3Tau
    split_ifs
    · exact (zpowers _).one_mem
    · exact mem_zpowers _)

theorem complementsNamedS3RetractionHasNonNormalImage :
    (∀ x : zpowers complementsNamedS3Tau, complementsNamedS3Retraction x=x) ∧
    complementsNamedS3Retraction.ker=alternatingGroup (Fin 3) ∧
    ¬ (zpowers complementsNamedS3Tau).Normal := by
  have order : orderOf complementsNamedS3Tau=2 := by
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact orderOf_eq_prime (by decide) (by decide)
  refine ⟨?_,?_,?_⟩
  · intro x
    apply Subtype.ext
    rcases (complementsOrderTwoMembers order _).mp x.property with eq|eq
    · rw [show (complementsNamedS3Retraction (x : AutomorphismsS3) : AutomorphismsS3)=
        complementsNamedS3SignLift (sign (x : AutomorphismsS3)) from rfl,eq,map_one,map_one]
    · change complementsNamedS3SignLift (sign (x : AutomorphismsS3))=(x : AutomorphismsS3)
      rw [eq]
      decide
  · ext σ
    rw [MonoidHom.mem_ker,Equiv.Perm.mem_alternatingGroup]
    constructor
    · intro h
      have eq := congrArg Subtype.val h
      change (if sign σ=1 then 1 else complementsNamedS3Tau)=(1 : AutomorphismsS3) at eq
      split_ifs at eq with hEven
      · exact hEven
      · exact (by decide : complementsNamedS3Tau≠1) eq |>.elim
    · intro h
      apply Subtype.ext
      change (if sign σ=1 then 1 else complementsNamedS3Tau)=(1 : AutomorphismsS3)
      rw [ite_eq_left h]
  · exact internalSemiTranspositionNotNormal (by decide : (0 : Fin 3)≠1) (c:=2) (by decide) (by decide)

noncomputable def complementsNamedIntegerQuotient (n : ℕ) : (ℤ ⧸ AddSubgroup.zmultiples (n : ℤ)) ≃+ ZMod n :=
  Int.quotientZMultiplesNatEquivZMod n

theorem complementsNamedS3NoNormalComplement (K : Subgroup AutomorphismsS3)
    (comp : (alternatingGroup (Fin 3)).IsComplement' K) : ¬ K.Normal := by
  rcases (complementsNamedS3AllThree K).mp comp with eq|eq|eq
  · rw [eq]
    exact internalSemiTranspositionNotNormal (by decide : (0 : Fin 3)≠1) (c:=2) (by decide) (by decide)
  · rw [eq]
    exact internalSemiTranspositionNotNormal (by decide : (0 : Fin 3)≠2) (c:=1) (by decide) (by decide)
  · rw [eq]
    exact internalSemiTranspositionNotNormal (by decide : (1 : Fin 3)≠2) (c:=0) (by decide) (by decide)

abbrev ComplementsNamedC4C2 := InternalSemiNamedC 4 × InternalSemiNamedC 2

private def complementsNamedC4C2Gen : ComplementsNamedC4C2 := (complementsNamedC4Gen,1)

abbrev ComplementsNamedC4C2Middle := Subgroup.zpowers (complementsNamedC4C2Gen^2)

private theorem complementsNamedC4C2MidOrder : orderOf (complementsNamedC4C2Gen^2)=2 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact orderOf_eq_prime (by decide) (by decide)

theorem complementsNamedC4C2MidNoComplement : ¬∃ K, ComplementsNamedC4C2Middle.IsComplement' K := by
  rintro ⟨K,comp⟩
  obtain ⟨⟨a,b⟩,eq⟩ := (Subgroup.isComplement_iff_bijective ComplementsNamedC4C2Middle K).mp comp |>.2 complementsNamedC4C2Gen
  have aSquare : (a : ComplementsNamedC4C2)^2=1 := by
    rcases (complementsOrderTwoMembers complementsNamedC4C2MidOrder _).mp a.property with h|h
    · simp [h]
    · rw [h]
      apply orderOf_dvd_iff_pow_eq_one.mp
      rw [complementsNamedC4C2MidOrder]
  have bSquare := congrArg (·^2) eq
  change ((a : ComplementsNamedC4C2)*(b : ComplementsNamedC4C2))^2=complementsNamedC4C2Gen^2 at bSquare
  rw [mul_pow,aSquare,one_mul] at bSquare
  have meet : complementsNamedC4C2Gen^2 ∈ ComplementsNamedC4C2Middle ⊓ K :=
    ⟨mem_zpowers _,bSquare ▸ K.pow_mem b.property 2⟩
  have n := Subgroup.mem_bot.mp ((disjoint_iff_inf_le.mp comp.disjoint) meet)
  exact (by decide : complementsNamedC4C2Gen^2≠1) n

end NamedNonSplittingAndFalse

end

section

section ComplementsExercisesCommonElements

theorem complementsEx10RationalSubgroupsShareNumeratorProduct (A B : AddSubgroup ℚ)
    (aProper : A≠⊥) (bProper : B≠⊥) : ∃ z : ℚ, z≠0 ∧ z∈A ∧ z∈B := by
  obtain ⟨x,hx,xzero⟩ : ∃ x : ℚ, x∈A ∧ x≠0 := by
    by_contra! h
    apply aProper
    exact (AddSubgroup.eq_bot_iff_forall _).mpr h
  obtain ⟨y,hy,yzero⟩ : ∃ y : ℚ, y∈B ∧ y≠0 := by
    by_contra! h
    apply bProper
    exact (AddSubgroup.eq_bot_iff_forall _).mpr h
  let a := x.num
  let b := x.den
  let c := y.num
  let d := y.den
  have ha : a≠0 := Rat.num_ne_zero.mpr xzero
  have hb : (b : ℚ)≠0 := by exact_mod_cast x.den_ne_zero
  have hc : c≠0 := Rat.num_ne_zero.mpr yzero
  have hd : (d : ℚ)≠0 := by exact_mod_cast y.den_ne_zero
  have reprX : x=(a : ℚ)/(b : ℚ) := x.num_div_den.symm
  have reprY : y=(c : ℚ)/(d : ℚ) := y.num_div_den.symm
  refine ⟨((a*c : ℤ) : ℚ),by exact_mod_cast mul_ne_zero ha hc,?_,?_⟩
  · have mulX : ((b : ℤ)*c) • x=((a*c : ℤ) : ℚ) := by
      rw [zsmul_eq_mul,Int.cast_mul,Int.cast_mul,Int.cast_natCast,reprX]
      field_simp
    exact mulX ▸ A.zsmul_mem hx ((b : ℤ)*c)
  · have mulY : (a*(d : ℤ)) • y=((a*c : ℤ) : ℚ) := by
      rw [zsmul_eq_mul,Int.cast_mul,Int.cast_mul,Int.cast_natCast,reprY]
      field_simp
    exact mulY ▸ B.zsmul_mem hy (a*(d : ℤ))

theorem complementsEx10RationalOnlyExtremes (A : AddSubgroup ℚ) :
    (∃ B, A.IsComplement' B) ↔ A=⊥ ∨ A=⊤ := by
  constructor
  · rintro ⟨B,h⟩
    by_cases zero : A=⊥
    · exact Or.inl zero
    · by_cases bz : B=⊥
      · exact Or.inr (by rwa [bz,AddSubgroup.isComplement'_bot_right] at h)
      · obtain ⟨z,nonzero,hA,hB⟩ := complementsEx10RationalSubgroupsShareNumeratorProduct A B zero bz
        have eq : ((⟨z,hA⟩,0) : A × B) = (0,⟨z,hB⟩) :=
          h.1 (by change z+0=0+z; rw [add_zero,zero_add])
        exact (nonzero (congrArg (fun p : A × B => (p.1 : ℚ)) eq)).elim
  · rintro (rfl|rfl)
    · exact ⟨⊤,AddSubgroup.isComplement'_bot_top⟩
    · exact ⟨⊥,AddSubgroup.isComplement'_top_bot⟩

theorem complementsEx10PrimePowerCyclicOnlyExtremes {G : Type*} [Group G] [Finite G] [IsCyclic G]
    (p k : ℕ) (prime : Nat.Prime p) (cardG : Nat.card G=p^k) (A : Subgroup G) :
    (∃ B, A.IsComplement' B) ↔ A=⊥ ∨ A=⊤ := by
  let : Fact p.Prime := ⟨prime⟩
  have inside (C : Subgroup G) (nonzero : C≠⊥) :
      ∃ P : Subgroup G, Nat.card P=p ∧ P≤C := by
    have d := C.card_subgroup_dvd_card
    rw [cardG] at d
    obtain ⟨j,_,size⟩ := (Nat.dvd_prime_pow prime).mp d
    have jpos : 0<j := by
      by_contra! h
      rw [Nat.eq_zero_of_le_zero h,pow_zero] at size
      exact nonzero (Subgroup.card_eq_one.mp size)
    have dvd : p∣Nat.card C := by rw [size]; exact dvd_pow_self p jpos.ne'
    obtain ⟨x,order⟩ := exists_prime_orderOf_dvd_card' p dvd
    refine ⟨Subgroup.zpowers (x : G),?_,Subgroup.zpowers_le.mpr x.property⟩
    rw [Nat.card_zpowers]
    exact (orderOf_injective C.subtype Subtype.val_injective x).trans order
  constructor
  · rintro ⟨B,comp⟩
    by_cases a : A=⊥
    · exact Or.inl a
    by_cases b : B=⊥
    · exact Or.inr (by rwa [b,Subgroup.isComplement'_bot_right] at comp)
    obtain ⟨P,hP,pA⟩ := inside A a
    obtain ⟨Q,hQ,qB⟩ := inside B b
    have same := (IsCyclic.subgroup_eq_iff_card_eq (H:=P) (K:=Q)).mpr (hP.trans hQ.symm)
    have below : P≤A⊓B := le_inf pA (same.symm ▸ qB)
    rw [disjoint_iff.mp comp.disjoint] at below
    rw [le_bot_iff.mp below,Subgroup.card_bot] at hP
    exact (prime.ne_one hP.symm).elim
  · rintro (rfl|rfl)
    · exact ⟨⊤,Subgroup.isComplement'_bot_top⟩
    · exact ⟨⊥,Subgroup.isComplement'_top_bot⟩

end ComplementsExercisesCommonElements

end

section

section ComplementsExercisePairingSections

open Arche.Lessons.Homomorphisms.SimpleGroups

private abbrev CsExS4 := Equiv.Perm (Fin 4)
private abbrev CsExS3 := Equiv.Perm (Fin 3)

private def csEx04Pairing (i : Fin 3) : CsExS4 :=
  ![Equiv.swap 0 3*Equiv.swap 1 2,Equiv.swap 0 2*Equiv.swap 1 3,
    Equiv.swap 2 3*Equiv.swap 0 1] i

private def csEx04Label (x : CsExS4) : Fin 3 :=
  if x=csEx04Pairing 0 then 0 else if x=csEx04Pairing 1 then 1 else 2

private theorem csEx04PairingInjective : Function.Injective csEx04Pairing :=
  (by decide : ∀ i j, csEx04Pairing i=csEx04Pairing j → i=j)

private theorem csEx04LabelReconstruct (g : CsExS4) (i : Fin 3) :
    csEx04Pairing (csEx04Label (g*csEx04Pairing i*g⁻¹)) = g*csEx04Pairing i*g⁻¹ :=
  (by decide : ∀ g i, csEx04Pairing (csEx04Label (g*csEx04Pairing i*g⁻¹)) = g*csEx04Pairing i*g⁻¹) g i

private def csEx04PairingPermutation (g : CsExS4) : CsExS3 where
  toFun i := csEx04Label (g*csEx04Pairing i*g⁻¹)
  invFun i := csEx04Label (g⁻¹*csEx04Pairing i*g)
  left_inv i := by
    change csEx04Label (g⁻¹*csEx04Pairing (csEx04Label (g*csEx04Pairing i*g⁻¹))*g)=i
    rw [csEx04LabelReconstruct]
    have eq : g⁻¹*(g*csEx04Pairing i*g⁻¹)*g=csEx04Pairing i := by group
    rw [eq]
    exact (by decide : ∀ i, csEx04Label (csEx04Pairing i)=i) i
  right_inv i := by
    change csEx04Label (g*csEx04Pairing (csEx04Label (g⁻¹*csEx04Pairing i*g))*g⁻¹)=i
    have e := csEx04LabelReconstruct g⁻¹ i
    rw [inv_inv] at e
    rw [e]
    have eq : g*(g⁻¹*csEx04Pairing i*g)*g⁻¹=csEx04Pairing i := by group
    rw [eq]
    exact (by decide : ∀ i, csEx04Label (csEx04Pairing i)=i) i

def complementsEx04PairingsAction : CsExS4 →* CsExS3 where
  toFun := csEx04PairingPermutation
  map_one' := by decide
  map_mul' x y := by
    apply Equiv.ext
    intro i
    apply csEx04PairingInjective
    change csEx04Pairing (csEx04Label ((x*y)*csEx04Pairing i*(x*y)⁻¹)) =
      csEx04Pairing (csEx04Label (x*csEx04Pairing (csEx04Label (y*csEx04Pairing i*y⁻¹))*x⁻¹))
    rw [csEx04LabelReconstruct,csEx04LabelReconstruct,csEx04LabelReconstruct,mul_inv_rev]
    simp only [mul_assoc]

def complementsEx04SectionFixingFour : CsExS3 →* CsExS4 where
  toFun s := s.viaFintypeEmbedding Fin.castSuccEmb
  map_one' := by decide
  map_mul' := by
    change ∀ x y : CsExS3, (x*y).viaFintypeEmbedding Fin.castSuccEmb =
      x.viaFintypeEmbedding Fin.castSuccEmb * y.viaFintypeEmbedding Fin.castSuccEmb
    decide

theorem complementsEx04SectionFixingFourIsSection :
    complementsEx04PairingsAction.comp complementsEx04SectionFixingFour = MonoidHom.id _ ∧
    (∀ s : CsExS3, complementsEx04SectionFixingFour s 3=3) ∧
    complementsEx04SectionFixingFour (Equiv.swap 0 2)=Equiv.swap 0 2 := by
  refine ⟨MonoidHom.ext ?_,by decide,by decide⟩
  exact (by decide : ∀ s : CsExS3,
    complementsEx04PairingsAction (complementsEx04SectionFixingFour s)=s)

theorem complementsEx04SectionExtendsLabels (s : CsExS3) (i : Fin 3) :
    complementsEx04SectionFixingFour s i.castSucc=(s i).castSucc :=
  Equiv.Perm.viaFintypeEmbedding_apply_image _ _ _

theorem complementsEx04TranspositionCheck :
    complementsEx04PairingsAction (Equiv.swap (0 : Fin 4) 2) = Equiv.swap 0 2 ∧
    complementsEx04PairingsAction (Equiv.swap (1 : Fin 4) 3) = Equiv.swap 0 2 := by decide

private def csEx04KleinSet : Finset CsExS4 :=
  {1,csEx04Pairing 2,csEx04Pairing 1,csEx04Pairing 0}

theorem complementsEx04PairingsKernel :
    complementsEx04PairingsAction.ker=simpleExamplesS4Klein := by
  ext g
  rw [MonoidHom.mem_ker]
  change complementsEx04PairingsAction g=1 ↔ g∈(
    {1,Equiv.swap 0 1*Equiv.swap 2 3,Equiv.swap 0 2*Equiv.swap 1 3,Equiv.swap 0 3*Equiv.swap 1 2} :
    Finset CsExS4)
  revert g
  decide

private def csEx04ConjugateBy (i : Fin 4) : CsExS4 :=
  ![csEx04Pairing 0,csEx04Pairing 1,csEx04Pairing 2,1] i

def complementsEx04OtherSections (i : Fin 4) : CsExS3 →* CsExS4 :=
  (MulAut.conj (csEx04ConjugateBy i)).toMonoidHom.comp complementsEx04SectionFixingFour

theorem complementsEx04FourSectionsAndImageTranspositions :
    (∀ i, complementsEx04PairingsAction.comp (complementsEx04OtherSections i)=MonoidHom.id _) ∧
    (∀ i s, complementsEx04OtherSections i s i=i) ∧
    (∀ i : Fin 4, complementsEx04OtherSections i (Equiv.swap 0 2)=
      if i=1 ∨ i=3 then Equiv.swap 0 2 else Equiv.swap 1 3) := by
  refine ⟨fun i => MonoidHom.ext ?_,?_,?_⟩
  · exact (by decide : ∀ i : Fin 4, ∀ s : CsExS3,
      complementsEx04PairingsAction (complementsEx04OtherSections i s)=s) i
  · decide
  · decide

end ComplementsExercisePairingSections

section ComplementsExerciseSectionsCount

open Arche.Lessons.Homomorphisms.SimpleGroups
open scoped Pointwise

private theorem csExComplementConditionIff {G : Type*} [Group G] (N H : Subgroup G) [N.Normal] :
    complementCondition N H ↔ N.IsComplement' H := by
  constructor
  · rintro ⟨prod,meet⟩
    apply Subgroup.isComplement'_of_disjoint_and_mul_eq_univ (disjoint_iff.mpr meet)
    apply Set.eq_univ_of_forall
    intro g
    obtain ⟨n,h,e⟩ := prod g
    exact ⟨n,n.property,h,h.property,e⟩
  · intro comp
    refine ⟨fun g => ?_,disjoint_iff.mp comp.disjoint⟩
    obtain ⟨⟨n,h⟩,eq⟩ := comp.2 g
    exact ⟨n,h,eq⟩

private noncomputable def csExCanonicalSectionComplementEquiv {G : Type*} [Group G]
    (N : Subgroup G) [N.Normal] :
    {s : (G ⧸ N) →* G // homomorphicQuotientSection N s} ≃ {H : Subgroup G // N.IsComplement' H} where
  toFun s := ⟨s.val.range,(csExComplementConditionIff _ _).mp (complementFromSectionByCosets N _ s.property)⟩
  invFun H :=
    let comp := (csExComplementConditionIff _ _).mpr H.property
    ⟨complementSectionByInversion N H.val comp,complementSectionByInversion_section N H.val comp⟩
  left_inv s := Subtype.ext ((complementSectionDeterminedByRange N s.val.range
    (complementFromSectionByCosets N _ s.property) _ s.property rfl).symm)
  right_inv H := Subtype.ext (complementSectionByInversion_range N H.val
    ((csExComplementConditionIff _ _).mpr H.property))

private noncomputable def csEx04SectionEquivComplement :
    {s : CsExS3 →* CsExS4 // complementsEx04PairingsAction.comp s=MonoidHom.id _} ≃
      {H : Subgroup CsExS4 // complementsEx04PairingsAction.ker.IsComplement' H} := by
  let π := complementsEx04PairingsAction
  have surj : Function.Surjective π :=
    fun s => ⟨complementsEx04SectionFixingFour s,DFunLike.congr_fun complementsEx04SectionFixingFourIsSection.1 s⟩
  let e := QuotientGroup.quotientKerEquivOfSurjective π surj
  let transfer :
      {s : CsExS3 →* CsExS4 // π.comp s=MonoidHom.id _} ≃
        {s : (CsExS4 ⧸ π.ker) →* CsExS4 // homomorphicQuotientSection π.ker s} :=
    { toFun := fun s => ⟨s.val.comp e.toMonoidHom,MonoidHom.ext fun x => e.injective (by
        change π (s.val (e x)) = e x
        exact DFunLike.congr_fun s.property (e x))⟩
      invFun := fun s => ⟨s.val.comp e.symm.toMonoidHom,MonoidHom.ext fun y => by
        have h := congrArg e (DFunLike.congr_fun s.property (e.symm y))
        change π (s.val (e.symm y)) = e (e.symm y) at h
        exact h.trans (e.apply_symm_apply y)⟩
      left_inv := fun s => Subtype.ext (MonoidHom.ext fun y => congrArg s.val (e.apply_symm_apply y))
      right_inv := fun s => Subtype.ext (MonoidHom.ext fun x => congrArg s.val (e.symm_apply_apply x)) }
  exact transfer.trans (csExCanonicalSectionComplementEquiv _)

theorem complementsEx04SectionCountFromPointStabilizers
    (h : Nat.card {H : Subgroup CsExS4 // simpleExamplesS4Klein.IsComplement' H}=4) :
    Nat.card {s : CsExS3 →* CsExS4 // complementsEx04PairingsAction.comp s=MonoidHom.id _}=4 := by
  rw [Nat.card_congr csEx04SectionEquivComplement,complementsEx04PairingsKernel,h]

end ComplementsExerciseSectionsCount

theorem complementsEx04ExactlyFourSections :
    Nat.card {s : CsExS3 →* CsExS4 // complementsEx04PairingsAction.comp s=MonoidHom.id _}=4 :=
  complementsEx04SectionCountFromPointStabilizers
    Arche.Lessons.Products.InternalSemidirectProducts.internalSemidirectEx05S4ComplementCounts.1

end

section

section ComplementsExercisesFiniteTables

set_option maxRecDepth 65000
set_option maxHeartbeats 2200000

open scoped Pointwise

private def csExClosedByDivision {G : Type*} [Group G] [DecidableEq G] (S : Finset G) : Prop :=
  1∈S ∧ ∀ x∈S, ∀ y∈S, x*y⁻¹∈S

private instance {G : Type*} [Group G] [DecidableEq G] (S : Finset G) :
    Decidable (csExClosedByDivision S) :=
  inferInstanceAs (Decidable (1∈S ∧ ∀ x∈S, ∀ y∈S, x*y⁻¹∈S))

private def csExConjugationClosed {G : Type*} [Group G] [Fintype G] [DecidableEq G] (S : Finset G) : Prop :=
  ∀ x∈S, ∀ g, g*x*g⁻¹∈S

private instance {G : Type*} [Group G] [Fintype G] [DecidableEq G] (S : Finset G) :
    Decidable (csExConjugationClosed S) := inferInstanceAs (Decidable (∀ x∈S, ∀ g, g*x*g⁻¹∈S))

private noncomputable def csExCarrier {G : Type*} [Group G] [Finite G] (H : Subgroup G) : Finset G :=
  (Set.toFinite (H : Set G)).toFinset

private theorem csExCarrier_coe {G : Type*} [Group G] [Finite G] (H : Subgroup G) :
    (csExCarrier H : Set G) = H := (Set.toFinite (H : Set G)).coe_toFinset

private theorem csExCarrier_mem {G : Type*} [Group G] [Finite G] (H : Subgroup G) (x : G) :
    x∈csExCarrier H ↔ x∈H := Finset.mem_coe.symm.trans (Set.ext_iff.mp (csExCarrier_coe H) x)

private theorem csExCarrier_closed {G : Type*} [Group G] [Finite G] [DecidableEq G] (H : Subgroup G) :
    csExClosedByDivision (csExCarrier H) :=
  ⟨(csExCarrier_mem H 1).mpr H.one_mem,fun _x hx _y hy => (csExCarrier_mem H _).mpr
    (H.mul_mem ((csExCarrier_mem H _).mp hx) (H.inv_mem ((csExCarrier_mem H _).mp hy)))⟩

private theorem csExCarrier_card {G : Type*} [Group G] [Finite G] (H : Subgroup G) :
    (csExCarrier H).card=Nat.card H :=
  (Set.ncard_coe_finset _).symm.trans (congrArg Set.ncard (csExCarrier_coe H))

private theorem csExCarrier_normal {G : Type*} [Group G] [Fintype G] [DecidableEq G] (H : Subgroup G) :
    H.Normal ↔ csExConjugationClosed (csExCarrier H) := by
  constructor
  · intro hn x hx g
    exact (csExCarrier_mem H _).mpr (hn.conj_mem _ ((csExCarrier_mem H _).mp hx) _)
  · intro h
    exact ⟨fun x hx g => (csExCarrier_mem H _).mp (h x ((csExCarrier_mem H _).mpr hx) g)⟩

private def csExSubgroupOfFinset {G : Type*} [Group G] [DecidableEq G] (S : Finset G)
    (closed : csExClosedByDivision S) : Subgroup G :=
  Subgroup.ofDiv S ⟨1,closed.1⟩ closed.2

private theorem csExCarrier_ofFinset {G : Type*} [Group G] [Finite G] [DecidableEq G] (S : Finset G)
    (closed : csExClosedByDivision S) : csExCarrier (csExSubgroupOfFinset S closed) = S := by
  apply Finset.coe_injective
  rw [csExCarrier_coe]
  rfl

private theorem csExComplementByCarrier {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (N H : Subgroup G) :
    N.IsComplement' H ↔
      (csExCarrier N).card*(csExCarrier H).card=Fintype.card G ∧
        csExCarrier N ∩ csExCarrier H={1} := by
  rw [Subgroup.isComplement'_iff_card_mul_and_disjoint,csExCarrier_card,csExCarrier_card,Nat.card_eq_fintype_card (α:=G)]
  refine and_congr_right (fun _ => ?_)
  rw [disjoint_iff]
  constructor
  · intro eq
    apply Finset.coe_injective
    rw [Finset.coe_inter,csExCarrier_coe,csExCarrier_coe,Finset.coe_singleton,← Subgroup.coe_inf,eq]
    rfl
  · intro eq
    apply SetLike.coe_injective
    change (↑(N ⊓ H) : Set G) = {1}
    rw [Subgroup.coe_inf,← csExCarrier_coe N,← csExCarrier_coe H,← Finset.coe_inter,eq,Finset.coe_singleton]

private def csExConjugateCarrier {G : Type*} [Group G] [DecidableEq G] (g : G) (S : Finset G) :=
  S.image (fun x => g*x*g⁻¹)

private theorem csExCarrier_conjugate {G : Type*} [Group G] [Finite G] [DecidableEq G]
    (g : G) (H : Subgroup G) : csExCarrier (subgroupConjugate H g)=csExConjugateCarrier g (csExCarrier H) := by
  apply Finset.coe_injective
  rw [csExCarrier_coe,csExConjugateCarrier,Finset.coe_image,csExCarrier_coe]
  rfl

private theorem csExNamedConjugacyClasses {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {_C : Finset (Finset G)} (H K : Subgroup G) :
    (∃ g : G, subgroupConjugate H g=K) ↔ ∃ g : G, csExConjugateCarrier g (csExCarrier H)=csExCarrier K := by
  constructor
  · rintro ⟨g,eq⟩
    exact ⟨g,(csExCarrier_conjugate g H).symm.trans (congrArg csExCarrier eq)⟩
  · rintro ⟨g,eq⟩
    refine ⟨g,SetLike.coe_injective ?_⟩
    have same := (csExCarrier_conjugate g H).trans eq
    simpa only [csExCarrier_coe] using congrArg (fun S : Finset G => (S : Set G)) same

private abbrev CsExD6 := DihedralGroup 6
private def csExD6r (i : ZMod 6) : CsExD6 := DihedralGroup.r i
private def csExD6s (i : ZMod 6) : CsExD6 := DihedralGroup.sr (-i)
private def csExD6z : Finset CsExD6 := {1,csExD6r 3}
private def csExD6K3 : Finset CsExD6 := {1,csExD6r 2,csExD6r 4}
private def csExD6R : Finset CsExD6 := {1,csExD6r 1,csExD6r 2,csExD6r 3,csExD6r 4,csExD6r 5}
private def csExD6Even : Finset CsExD6 := {1,csExD6r 2,csExD6r 4,csExD6s 0,csExD6s 2,csExD6s 4}
private def csExD6Odd : Finset CsExD6 := {1,csExD6r 2,csExD6r 4,csExD6s 1,csExD6s 3,csExD6s 5}
private def csExD6Normal (i : Fin 5) : Finset CsExD6 :=
  ![csExD6z,csExD6K3,csExD6R,csExD6Even,csExD6Odd] i
private def csExD6Reflection (i : ZMod 6) : Finset CsExD6 := {1,csExD6s i}
private def csExD6Klein (i : ZMod 6) : Finset CsExD6 := {1,csExD6r 3,csExD6s i,csExD6s (i+3)}
private def csExD6Lists (i : Fin 5) : Finset (Finset CsExD6) :=
  ![{csExD6Even,csExD6Odd},{csExD6Klein 0,csExD6Klein 1,csExD6Klein 2},
    Finset.univ.image csExD6Reflection,
    {csExD6z,csExD6Reflection 1,csExD6Reflection 3,csExD6Reflection 5},
    {csExD6z,csExD6Reflection 0,csExD6Reflection 2,csExD6Reflection 4}] i

private def csExD6Class (i : Fin 6) : Finset CsExD6 :=
  ![{1},{csExD6r 3},{csExD6r 1,csExD6r 5},{csExD6r 2,csExD6r 4},
    {csExD6s 0,csExD6s 2,csExD6s 4},{csExD6s 1,csExD6s 3,csExD6s 5}] i

theorem complementsEx02DihedralConjugacyTable :
    (∀ i : Fin 6, ∀ x∈csExD6Class i, ∀ y : CsExD6,
      (∃ g : CsExD6, g*x*g⁻¹=y) ↔ y∈csExD6Class i) ∧
    (∀ x : CsExD6, ∃ i, x∈csExD6Class i) := by decide

private def csExClassUnion {G : Type*} [DecidableEq G] {n : ℕ} (C : Fin n → Finset G)
    (m : Fin n → Bool) : Finset G :=
  (Finset.univ.filter (fun i => m i=true)).biUnion C

private theorem csExNormalUnion {G : Type*} [Group G] [Fintype G] [DecidableEq G] {n : ℕ}
    (classes : Fin n → Finset G)
    (table : ∀ i, ∀ x∈classes i, ∀ y : G, (∃ g, g*x*g⁻¹=y) ↔ y∈classes i)
    (partition : ∀ x, ∃ i, x∈classes i)
    (H : Subgroup G) (h : H.Normal) :
    ∃ m : Fin n → Bool, csExCarrier H = csExClassUnion classes m := by
  let m (i : Fin n) : Bool := decide (((classes i).filter (·∈csExCarrier H)).Nonempty)
  refine ⟨m,Finset.ext fun x => ?_⟩
  constructor
  · intro xH
    obtain ⟨i,hi⟩ := partition x
    apply Finset.mem_biUnion.mpr
    refine ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,hi⟩
    have ne : ((classes i).filter (·∈csExCarrier H)).Nonempty :=
      ⟨x,Finset.mem_filter.mpr ⟨hi,xH⟩⟩
    exact decide_eq_true ne
  · intro xU
    obtain ⟨i,im,ix⟩ := Finset.mem_biUnion.mp xU
    have im' := (Finset.mem_filter.mp im).2
    have ne : ((classes i).filter (·∈csExCarrier H)).Nonempty := by
      exact of_decide_eq_true im'
    obtain ⟨y,hy⟩ := ne
    obtain ⟨g,e⟩ := (table i y (Finset.mem_filter.mp hy).1 x).mpr ix
    exact (csExCarrier_mem H _).mpr (e ▸ h.conj_mem y
      ((csExCarrier_mem H _).mp (Finset.mem_filter.mp hy).2) g)

set_option maxHeartbeats 1500000 in
theorem complementsEx02DihedralNormalCatalogue (N : Subgroup CsExD6)
    (normal : N.Normal) (nOne : N≠⊥) (nAll : N≠⊤) :
    ∃ i : Fin 5, csExCarrier N=csExD6Normal i := by
  obtain ⟨m,repr⟩ := csExNormalUnion csExD6Class
    complementsEx02DihedralConjugacyTable.1 complementsEx02DihedralConjugacyTable.2 N normal
  have div : (csExClassUnion csExD6Class m).card∣12 := by
    rw [← repr,csExCarrier_card]
    exact (show Nat.card CsExD6=12 from DihedralGroup.nat_card) ▸ N.card_subgroup_dvd_card
  have low : 1<(csExClassUnion csExD6Class m).card := by
    rw [← repr,csExCarrier_card]
    exact lt_of_le_of_ne (Nat.succ_le_iff.mpr Nat.card_pos) (fun e => nOne (Subgroup.card_eq_one.mp e.symm))
  have high : (csExClassUnion csExD6Class m).card<12 := by
    rw [← repr,csExCarrier_card,← show Nat.card CsExD6=12 from DihedralGroup.nat_card]
    simpa only [Subgroup.card_top] using Subgroup.card_lt_of_lt (lt_top_iff_ne_top.mpr nAll)
  have closed := csExCarrier_closed N
  rw [repr] at closed
  obtain ⟨i,e⟩ := (by decide : ∀ m : Fin 6 → Bool,
    (csExClassUnion csExD6Class m).card∣12 → 1<(csExClassUnion csExD6Class m).card →
    (csExClassUnion csExD6Class m).card<12 → csExClosedByDivision (csExClassUnion csExD6Class m) →
    ∃ i, csExClassUnion csExD6Class m=csExD6Normal i) m div low high closed
  exact ⟨i,repr.trans e⟩

private def csExD6ClassLists (i : Fin 5) : Finset (Finset (Finset CsExD6)) :=
  ![{{csExD6Even},{csExD6Odd}},
    {{csExD6Klein 0,csExD6Klein 1,csExD6Klein 2}},
    {{csExD6Reflection 0,csExD6Reflection 2,csExD6Reflection 4},
      {csExD6Reflection 1,csExD6Reflection 3,csExD6Reflection 5}},
    {{csExD6z},{csExD6Reflection 1,csExD6Reflection 3,csExD6Reflection 5}},
    {{csExD6z},{csExD6Reflection 0,csExD6Reflection 2,csExD6Reflection 4}}] i

private theorem csExOrderTwoCarrier {G : Type*} [Group G] [Finite G] [DecidableEq G]
    (H : Subgroup G) (size : Nat.card H=2) : ∃ x : G, x≠1 ∧ x^2=1 ∧ csExCarrier H={1,x} := by
  obtain ⟨x,nonone,unique⟩ := (Nat.card_eq_two_iff' (1 : H)).mp size
  have sq : (x : G)^2=1 := by
    have kill : x^Nat.card H=1 := pow_card_eq_one'
    rw [size] at kill
    exact congrArg Subtype.val kill
  refine ⟨x,fun h => nonone (Subtype.ext h),sq,?_⟩
  ext y
  rw [csExCarrier_mem,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · intro yh
    by_cases h : y=1
    · exact Or.inl h
    · exact Or.inr (congrArg Subtype.val (unique ⟨y,yh⟩ (fun e => h (congrArg Subtype.val e))))
  · rintro (rfl|rfl)
    · exact H.one_mem
    · exact x.property

private theorem csExD6OrderFour (H : Subgroup CsExD6) (size : Nat.card H=4) :
    ∃ i : ZMod 6, csExCarrier H=csExD6Klein i := by
  let S := csExCarrier H
  have card : S.card=4 := (csExCarrier_card H).trans size
  have allSq (x : CsExD6) (hx : x∈H) : x^2=1 := by
    have root : x^4=1 := by
      have h : (⟨x,hx⟩ : H)^Nat.card H=1 := pow_card_eq_one'
      rw [size] at h
      exact congrArg Subtype.val h
    exact (by decide : ∀ x : CsExD6, x^4=1 → x^2=1) x root
  have reflection : ∃ i : ZMod 6, csExD6s i∈H := by
    by_contra! no
    have le : S⊆csExD6z := by
      intro x hx
      have hxH := (csExCarrier_mem H _).mp hx
      cases x with
      | r k => exact (by decide : ∀ k : ZMod 6, (DihedralGroup.r k : CsExD6)^2=1 →
          (DihedralGroup.r k : CsExD6)∈csExD6z) k (allSq _ hxH)
      | sr k => exact (no (-k) (by change DihedralGroup.sr (- -k)∈H; rwa [neg_neg])).elim
    have upper := Finset.card_le_card le
    rw [card,show csExD6z.card=2 by decide] at upper
    omega
  obtain ⟨i,hi⟩ := reflection
  have other : ∃ j : ZMod 6, j≠i ∧ csExD6s j∈H := by
    by_contra! no
    have le : S⊆insert (csExD6s i) csExD6z := by
      intro x hx
      have hxH := (csExCarrier_mem H _).mp hx
      cases x with
      | r k =>
        apply Finset.mem_insert_of_mem
        exact (by decide : ∀ k : ZMod 6, (DihedralGroup.r k : CsExD6)^2=1 →
          (DihedralGroup.r k : CsExD6)∈csExD6z) k (allSq _ hxH)
      | sr k =>
        have same : -k=i := by
          by_contra contra
          exact no (-k) contra (by change DihedralGroup.sr (- -k)∈H; rwa [neg_neg])
        rw [show (DihedralGroup.sr k : CsExD6)=csExD6s i by unfold csExD6s; rw [← same,neg_neg]]
        exact Finset.mem_insert_self _ _
    have upper := Finset.card_le_card le
    have bound : ∀ i : ZMod 6, (insert (csExD6s i) csExD6z).card=3 := by decide
    rw [card,bound] at upper
    omega
  obtain ⟨j,ne,hj⟩ := other
  have multiple : (csExD6s i*csExD6s j)^2=1 := allSq _ (H.mul_mem hi hj)
  have parity := (by decide : ∀ i j : ZMod 6, j≠i → (csExD6s i*csExD6s j)^2=1 →
    j=i+3 ∧ csExD6s i*csExD6s j=csExD6r 3) i j ne multiple
  have hz : csExD6r 3∈H := parity.2 ▸ H.mul_mem hi hj
  have small : csExD6Klein i⊆S := by
    intro x hx
    apply (csExCarrier_mem H _).mpr
    simp only [csExD6Klein,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · exact H.one_mem
    · exact hz
    · exact hi
    · rwa [← parity.1]
  refine ⟨i,(Finset.eq_of_subset_of_card_le small ?_).symm⟩
  rw [card,(by decide : ∀ i : ZMod 6, (csExD6Klein i).card=4)]

private def csExD6Candidates : Finset (Finset CsExD6) :=
  Finset.univ.image csExD6Normal ∪ Finset.univ.image csExD6Klein ∪ Finset.univ.image csExD6Reflection

private theorem csExD6CarrierCandidate (H : Subgroup CsExD6) (sz : Nat.card H≠1) (proper : Nat.card H≠12) :
    csExCarrier H∈csExD6Candidates := by
  have dvd := H.card_subgroup_dvd_card
  rw [show Nat.card CsExD6=12 from DihedralGroup.nat_card] at dvd
  have pos : 0<Nat.card H := Nat.card_pos
  have hi := Nat.le_of_dvd (by decide : 0<12) dvd
  have options : Nat.card H=2 ∨ Nat.card H=3 ∨ Nat.card H=4 ∨ Nat.card H=6 := by
    exact (by decide : ∀ i : Fin 13, i.val∣12 → i.val≠1 → i.val≠12 →
      i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=6) ⟨Nat.card H,by omega⟩ dvd sz proper
  rcases options with two|three|four|six
  · obtain ⟨x,ne,hx,eq⟩ := csExOrderTwoCarrier H two
    rw [eq]
    exact (by decide : ∀ x : CsExD6, x≠1 → x^2=1 → ({1,x} : Finset CsExD6)∈csExD6Candidates) x ne hx
  · have le : csExCarrier H⊆csExD6K3 := by
      intro x hx
      have root : x^3=1 := by
        let y : H := ⟨x,(csExCarrier_mem H _).mp hx⟩
        have kill : y^Nat.card H=1 := pow_card_eq_one'
        rw [three] at kill
        exact congrArg Subtype.val kill
      exact (by decide : ∀ x : CsExD6, x^3=1 → x∈csExD6K3) x root
    have eq := Finset.eq_of_subset_of_card_le le (by rw [csExCarrier_card,three]; decide)
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
      (Or.inl (Finset.mem_image.mpr ⟨1,Finset.mem_univ _,eq.symm⟩))))
  · obtain ⟨i,e⟩ := csExD6OrderFour H four
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
      (Or.inr (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,e.symm⟩))))
  · have normal : H.Normal := by
      apply Subgroup.normal_of_index_eq_two
      have eq := H.index_mul_card
      rw [six,show Nat.card CsExD6=12 from DihedralGroup.nat_card] at eq
      omega
    have nOne : H≠⊥ := by intro e; rw [e,Subgroup.card_bot] at six; omega
    have nAll : H≠⊤ := by intro e; rw [e,Subgroup.card_top,DihedralGroup.nat_card] at six; omega
    obtain ⟨i,e⟩ := complementsEx02DihedralNormalCatalogue H normal nOne nAll
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
      (Or.inl (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,e.symm⟩))))

theorem complementsEx02DihedralExactComplementLists (i : Fin 5) (N H : Subgroup CsExD6)
    (repr : csExCarrier N=csExD6Normal i) :
    N.IsComplement' H ↔ csExCarrier H∈csExD6Lists i := by
  rw [csExComplementByCarrier,repr]
  change ((csExD6Normal i).card * (csExCarrier H).card=12 ∧ _) ↔ _
  constructor
  · intro h
    have bound : ∀ i : Fin 5, 1 < (csExD6Normal i).card ∧ (csExD6Normal i).card < 12 := by decide
    obtain ⟨lo,hi⟩ := bound i
    have n1 : Nat.card H≠1 := by intro h1; rw [csExCarrier_card,h1,mul_one] at h; omega
    have n12 : Nat.card H≠12 := by intro h12; rw [csExCarrier_card,h12] at h; omega
    exact ((by decide : ∀ i : Fin 5, ∀ S : csExD6Candidates,
      ((csExD6Normal i).card * S.val.card=12 ∧ csExD6Normal i ∩ S.val={1} ↔ S.val∈csExD6Lists i)) i
      ⟨_,csExD6CarrierCandidate H n1 n12⟩).mp h
  · intro h
    exact (by decide : ∀ i : Fin 5, ∀ S : csExD6Lists i,
      (csExD6Normal i).card * S.val.card=12 ∧ csExD6Normal i∩S.val={1}) i ⟨_,h⟩

theorem complementsEx02DihedralExactConjugacyClasses (i : Fin 5) (H K : Subgroup CsExD6)
    (hH : csExCarrier H∈csExD6Lists i) (hK : csExCarrier K∈csExD6Lists i) :
    (∃ g : CsExD6, subgroupConjugate H g=K) ↔
      ∃ U∈csExD6ClassLists i, csExCarrier H∈U ∧ csExCarrier K∈U := by
  rw [csExNamedConjugacyClasses (_C:=csExD6Lists i)]
  have check : ∀ i : Fin 5, ∀ A B : csExD6Lists i,
      (∃ g : CsExD6, csExConjugateCarrier g A.val=B.val) ↔
        ∃ U : csExD6ClassLists i, A.val∈U.val ∧ B.val∈U.val := by decide
  exact (check i ⟨_,hH⟩ ⟨_,hK⟩).trans
    ⟨fun ⟨U,h⟩ => ⟨U.val,U.property,h⟩,fun ⟨U,hU,h⟩ => ⟨⟨U,hU⟩,h⟩⟩

end ComplementsExercisesFiniteTables

section ComplementsExercisesQuaternionDicyclicTables

set_option maxRecDepth 65000
set_option maxHeartbeats 2200000

open QuaternionGroup

private abbrev CsExDic := QuaternionGroup 3
private def csExDicA (i : ZMod 6) : CsExDic := a i
private def csExDicB (i : ZMod 6) : CsExDic := xa (-i)
private def csExDicCentre : Finset CsExDic := {1,csExDicA 3}
private def csExDicThree : Finset CsExDic := {1,csExDicA 2,csExDicA 4}
private def csExDicSix : Finset CsExDic := {1,csExDicA 1,csExDicA 2,csExDicA 3,csExDicA 4,csExDicA 5}

private def csExDicFour (i : ZMod 6) : Finset CsExDic := {1,csExDicA 3,csExDicB i,csExDicB (i+3)}
private def csExDicNormal (i : Fin 3) : Finset CsExDic := ![csExDicCentre,csExDicThree,csExDicSix] i
private def csExDicLists (i : Fin 3) : Finset (Finset CsExDic) :=
  ![∅,{csExDicFour 0,csExDicFour 1,csExDicFour 2},∅] i

theorem complementsEx02DicOrdersAndConjugation :
    (∀ i : ZMod 6, (csExDicB i)^2=csExDicA 3 ∧ orderOf (csExDicB i)=4 ∧
      csExDicA 1*csExDicB i*(csExDicA 1)⁻¹=csExDicB (i+2)) ∧
    (∀ x : CsExDic, orderOf x=2 ↔ x=csExDicA 3) ∧
    (∀ x : CsExDic, orderOf x=3 ↔ x=csExDicA 2 ∨ x=csExDicA 4) := by
  refine ⟨fun i => ⟨(by decide : ∀ i, (csExDicB i)^2=csExDicA 3) i,
    orderOf_xa _,(by decide : ∀ i, csExDicA 1*csExDicB i*(csExDicA 1)⁻¹=csExDicB (i+2)) i⟩,?_,?_⟩
  · intro x
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rw [orderOf_eq_prime_iff]
    exact (by decide : ∀ x : CsExDic, x^2=1 ∧ x≠1 ↔ x=csExDicA 3) x
  · intro x
    let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    rw [orderOf_eq_prime_iff]
    exact (by decide : ∀ x : CsExDic, x^3=1 ∧ x≠1 ↔ x=csExDicA 2 ∨ x=csExDicA 4) x

private def csExDicClass (i : Fin 6) : Finset CsExDic :=
  ![{1},{csExDicA 3},{csExDicA 1,csExDicA 5},{csExDicA 2,csExDicA 4},
    {csExDicB 0,csExDicB 2,csExDicB 4},{csExDicB 1,csExDicB 3,csExDicB 5}] i

private theorem csExDicClassTable :
    (∀ i : Fin 6, ∀ x∈csExDicClass i, ∀ y : CsExDic,
      (∃ g : CsExDic, g*x*g⁻¹=y) ↔ y∈csExDicClass i) ∧
    (∀ x : CsExDic, ∃ i, x∈csExDicClass i) := by decide

set_option maxHeartbeats 1500000 in
theorem complementsEx02DicNormalCatalogue (N : Subgroup CsExDic)
    (normal : N.Normal) (nOne : N≠⊥) (nAll : N≠⊤) :
    ∃ i : Fin 3, csExCarrier N=csExDicNormal i := by
  have card : Nat.card CsExDic=12 := by rw [Nat.card_eq_fintype_card,QuaternionGroup.card]
  obtain ⟨m,repr⟩ := csExNormalUnion csExDicClass csExDicClassTable.1 csExDicClassTable.2 N normal
  have div : (csExClassUnion csExDicClass m).card∣12 := by
    rw [← repr,csExCarrier_card,← card]
    exact N.card_subgroup_dvd_card
  have low : 1<(csExClassUnion csExDicClass m).card := by
    rw [← repr,csExCarrier_card]
    exact lt_of_le_of_ne (Nat.succ_le_iff.mpr Nat.card_pos) (fun e => nOne (Subgroup.card_eq_one.mp e.symm))
  have high : (csExClassUnion csExDicClass m).card<12 := by
    rw [← repr,csExCarrier_card,← card]
    simpa only [Subgroup.card_top] using Subgroup.card_lt_of_lt (lt_top_iff_ne_top.mpr nAll)
  have closed := csExCarrier_closed N
  rw [repr] at closed
  obtain ⟨i,e⟩ := (by decide : ∀ m : Fin 6 → Bool,
    (csExClassUnion csExDicClass m).card∣12 → 1<(csExClassUnion csExDicClass m).card →
    (csExClassUnion csExDicClass m).card<12 → csExClosedByDivision (csExClassUnion csExDicClass m) →
    ∃ i, csExClassUnion csExDicClass m=csExDicNormal i) m div low high closed
  exact ⟨i,repr.trans e⟩

private theorem csExDicOrderFour (H : Subgroup CsExDic) (size : Nat.card H=4) :
    ∃ i : ZMod 6, csExCarrier H=csExDicFour i := by
  have candidate : ∃ i : ZMod 6, csExDicB i∈H := by
    by_contra! no
    have le : csExCarrier H⊆csExDicCentre := by
      intro x hx
      have inside := (csExCarrier_mem H _).mp hx
      have root : x^4=1 := by
        let y : H := ⟨x,inside⟩
        have h : y^Nat.card H=1 := pow_card_eq_one'
        rw [size] at h
        exact congrArg Subtype.val h
      cases x with
      | a i => exact (by decide : ∀ i : ZMod 6, (QuaternionGroup.a i : CsExDic)^4=1 →
          (QuaternionGroup.a i : CsExDic)∈csExDicCentre) i root
      | xa i =>
        exact (no (-i) (by change QuaternionGroup.xa (- -i)∈H; rwa [neg_neg])).elim
    have upper := Finset.card_le_card le
    rw [csExCarrier_card,size,show csExDicCentre.card=2 by decide] at upper
    omega
  obtain ⟨i,hi⟩ := candidate
  have gen : Subgroup.zpowers (csExDicB i)=H := by
    apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hi)
    rw [Nat.card_zpowers,size,(complementsEx02DicOrdersAndConjugation.1 i).2.1]
  have catalogue (x : CsExDic) : x∈csExDicFour i → x∈Subgroup.zpowers (csExDicB i) := by
    intro hx
    obtain ⟨k,e⟩ := (by decide : ∀ i : ZMod 6, ∀ x∈csExDicFour i,
      ∃ k : Fin 4, (csExDicB i)^k.val=x) i x hx
    exact e ▸ (Subgroup.zpowers (csExDicB i)).pow_mem (Subgroup.mem_zpowers _) _
  have smaller : csExDicFour i⊆csExCarrier H := by
    intro x hx
    exact (csExCarrier_mem H x).mpr (gen ▸ catalogue x hx)
  refine ⟨i,(Finset.eq_of_subset_of_card_le smaller ?_).symm⟩
  rw [csExCarrier_card,size,(by decide : ∀ i : ZMod 6, (csExDicFour i).card=4)]

private def csExDicCandidates : Finset (Finset CsExDic) :=
  Finset.univ.image csExDicNormal ∪ Finset.univ.image csExDicFour

private theorem csExDicCarrierCandidate (H : Subgroup CsExDic) (h : Nat.card H=2 ∨ Nat.card H=4 ∨ Nat.card H=6) :
    csExCarrier H∈csExDicCandidates := by
  have card : Nat.card CsExDic=12 := by rw [Nat.card_eq_fintype_card,QuaternionGroup.card]
  rcases h with two|four|six
  · obtain ⟨x,ne,hx,eq⟩ := csExOrderTwoCarrier H two
    rw [eq]
    exact (by decide : ∀ x : CsExDic, x≠1 → x^2=1 → ({1,x} : Finset CsExDic)∈csExDicCandidates) x ne hx
  · obtain ⟨i,e⟩ := csExDicOrderFour H four
    exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,e.symm⟩))
  · have normal : H.Normal := by
      apply Subgroup.normal_of_index_eq_two
      have eq := H.index_mul_card
      rw [six,card] at eq
      omega
    have nOne : H≠⊥ := by intro e; rw [e,Subgroup.card_bot] at six; omega
    have nAll : H≠⊤ := by intro e; rw [e,Subgroup.card_top,card] at six; omega
    obtain ⟨i,e⟩ := complementsEx02DicNormalCatalogue H normal nOne nAll
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,e.symm⟩))

theorem complementsEx02DicExactComplementLists (i : Fin 3) (N H : Subgroup CsExDic)
    (repr : csExCarrier N=csExDicNormal i) :
    N.IsComplement' H ↔ csExCarrier H∈csExDicLists i := by
  rw [csExComplementByCarrier,repr]
  change ((csExDicNormal i).card * (csExCarrier H).card=12 ∧ _) ↔ _
  constructor
  · intro h
    have possible : Nat.card H=2 ∨ Nat.card H=4 ∨ Nat.card H=6 := by
      have prod := h.1
      rw [csExCarrier_card] at prod
      fin_cases i <;> change _ * Nat.card H = 12 at prod
      · change 2*Nat.card H=12 at prod; omega
      · change 3*Nat.card H=12 at prod; omega
      · change 6*Nat.card H=12 at prod; omega
    exact ((by decide : ∀ i : Fin 3, ∀ S : csExDicCandidates,
      ((csExDicNormal i).card * S.val.card=12 ∧ csExDicNormal i ∩ S.val={1} ↔ S.val∈csExDicLists i)) i
      ⟨_,csExDicCarrierCandidate H possible⟩).mp h
  · intro h
    exact (by decide : ∀ i : Fin 3, ∀ S : csExDicLists i,
      (csExDicNormal i).card * S.val.card=12 ∧ csExDicNormal i∩S.val={1}) i ⟨_,h⟩

theorem complementsEx02DicSingleNonemptyClass (i : Fin 3) (H K : Subgroup CsExDic)
    (hH : csExCarrier H∈csExDicLists i) (hK : csExCarrier K∈csExDicLists i) :
    ∃ g : CsExDic, subgroupConjugate H g=K := by
  rw [csExNamedConjugacyClasses (_C:=csExDicLists i)]
  exact (by decide : ∀ i : Fin 3, ∀ A B : csExDicLists i,
    ∃ g : CsExDic, csExConjugateCarrier g A.val=B.val) i ⟨_,hH⟩ ⟨_,hK⟩

private abbrev CsExQ8 := QuaternionGroup 2
private def csExQ8Minus : CsExQ8 := a 2
private def csExQ8Centre : Finset CsExQ8 := {1,csExQ8Minus}
private def csExQ8I : Finset CsExQ8 := {1,csExQ8Minus,a 1,a 3}
private def csExQ8J : Finset CsExQ8 := {1,csExQ8Minus,xa 0,xa 2}
private def csExQ8K : Finset CsExQ8 := {1,csExQ8Minus,xa 1,xa 3}

theorem complementsEx01QuaternionAllNormalAndProperList (N : Subgroup CsExQ8) :
    N.Normal ∧ (N≠⊥ → N≠⊤ →
      csExCarrier N=csExQ8Centre ∨ csExCarrier N=csExQ8I ∨
      csExCarrier N=csExQ8J ∨ csExCarrier N=csExQ8K) := by
  have card : Nat.card CsExQ8=8 := by rw [Nat.card_eq_fintype_card,QuaternionGroup.card]
  have catalogue (proper : N≠⊥) (larger : N≠⊤) :
      csExCarrier N=csExQ8Centre ∨ csExCarrier N=csExQ8I ∨
      csExCarrier N=csExQ8J ∨ csExCarrier N=csExQ8K := by
    have d := N.card_subgroup_dvd_card
    rw [card] at d
    have lo : 1<Nat.card N := lt_of_le_of_ne (Nat.succ_le_iff.mpr Nat.card_pos)
      (fun e => proper (Subgroup.card_eq_one.mp e.symm))
    have hi : Nat.card N<8 := by
      rw [← card]
      simpa only [Subgroup.card_top] using Subgroup.card_lt_of_lt (lt_top_iff_ne_top.mpr larger)
    have cases : Nat.card N=2 ∨ Nat.card N=4 :=
      (by decide : ∀ i : Fin 8, (1 : ℕ) < i.val → i.val∣8 → i.val=2 ∨ i.val=4) ⟨_,hi⟩ lo d
    rcases cases with two|four
    · left
      obtain ⟨x,ne,hx,eq⟩ := csExOrderTwoCarrier N two
      have name := (by decide : ∀ x : CsExQ8, x≠1 → x^2=1 → x=csExQ8Minus) x ne hx
      rw [eq,name]
      rfl
    · right
      have some : ∃ x∈N, x∉csExQ8Centre := by
        by_contra! no
        have le : csExCarrier N⊆csExQ8Centre := fun x hx => no x ((csExCarrier_mem N _).mp hx)
        have upper := Finset.card_le_card le
        rw [csExCarrier_card,four,show csExQ8Centre.card=2 by decide] at upper
        omega
      obtain ⟨x,hx,hnot⟩ := some
      let S : Finset CsExQ8 := {1,x,x^2,x^3}
      have sh : S⊆csExCarrier N := by
        intro y hy
        apply (csExCarrier_mem N _).mpr
        simp only [S,Finset.mem_insert,Finset.mem_singleton] at hy
        rcases hy with rfl|rfl|rfl|rfl
        · exact N.one_mem
        · exact hx
        · exact N.pow_mem hx 2
        · exact N.pow_mem hx 3
      have eq := Finset.eq_of_subset_of_card_le sh (by
        rw [csExCarrier_card,four]
        exact ((by decide : ∀ x : CsExQ8, x∉csExQ8Centre → ({1,x,x^2,x^3}:Finset CsExQ8).card=4) x hnot).ge)
      rw [← eq]
      exact (by decide : ∀ x : CsExQ8, x∉csExQ8Centre →
        ({1,x,x^2,x^3}:Finset CsExQ8)=csExQ8I ∨ {1,x,x^2,x^3}=csExQ8J ∨ {1,x,x^2,x^3}=csExQ8K) x hnot
  refine ⟨?_,catalogue⟩
  by_cases bot : N=⊥
  · rw [bot]
    infer_instance
  by_cases top : N=⊤
  · rw [top]
    infer_instance
  apply (csExCarrier_normal N).mpr
  rcases catalogue bot top with r|r|r|r
  · rw [r]; decide
  · rw [r]; decide
  · rw [r]; decide
  · rw [r]; decide

theorem complementsEx01QuaternionSharesMinusOne (N : Subgroup CsExQ8) (nontrivial : N≠⊥) :
    csExQ8Minus∈N := by
  obtain ⟨x,hx,ne⟩ : ∃ x : CsExQ8, x∈N ∧ x≠1 := by
    by_contra! h
    exact nontrivial ((Subgroup.eq_bot_iff_forall N).mpr h)
  rcases (by decide : ∀ x : CsExQ8, x≠1 → x=csExQ8Minus ∨ x^2=csExQ8Minus) x ne with a|a
  · exact a ▸ hx
  · exact a ▸ N.pow_mem hx 2

theorem complementsEx01QuaternionNoProperSplitting (N : Subgroup CsExQ8) (nontrivial : N≠⊥)
    (proper : N≠⊤) : ¬ ∃ H, N.IsComplement' H := by
  rintro ⟨H,comp⟩
  have ne : H≠⊥ := fun h => proper (Subgroup.isComplement'_bot_right.mp (h ▸ comp))
  have both : csExQ8Minus∈N⊓H :=
    ⟨complementsEx01QuaternionSharesMinusOne N nontrivial,complementsEx01QuaternionSharesMinusOne H ne⟩
  rw [disjoint_iff.mp comp.disjoint,Subgroup.mem_bot] at both
  exact (by decide : csExQ8Minus≠1) both

end ComplementsExercisesQuaternionDicyclicTables

end

section

section ComplementsExerciseDihedralClasses

open Arche.Lessons.Products.SemidirectProducts

private abbrev CsEx06RotationBase (n : ℕ) :=
  (SemidirectProduct.inl : Multiplicative (ZMod n) →* SemiNamedDihedral (ZMod n)).range

noncomputable def complementsEx06ComplementLabels (n : ℕ) :
    ZMod n ≃ {K : Subgroup (SemiNamedDihedral (ZMod n)) // complementCondition (CsEx06RotationBase n) K} := by
  let f (a : ZMod n) : {K : Subgroup (SemiNamedDihedral (ZMod n)) //
      complementCondition (CsEx06RotationBase n) K} :=
    ⟨Subgroup.zpowers (ComplementsNamedReflection a),complementsNamedIsDihedralReflectionComplement a⟩
  apply Equiv.ofBijective f
  constructor
  · intro a b eq
    exact (complementsNamedDihedralReflectionsUnique a b).mp (congrArg Subtype.val eq)
  · intro H
    obtain ⟨a,exactName⟩ := (complementsNamedDihedralAllReflectionComplements H.val).mp H.property
    exact ⟨a,Subtype.ext exactName.symm⟩

theorem complementsEx06CrossedAndComplementCounts (n : ℕ) [NeZero n] :
    Nat.card (crossedHomomorphisms (semiNamedReflection (ZMod n)))=n ∧
    Nat.card {K : Subgroup (SemiNamedDihedral (ZMod n)) // complementCondition (CsEx06RotationBase n) K}=n := by
  have card : Nat.card (ZMod n)=n := by rw [Nat.card_eq_fintype_card,ZMod.card]
  exact ⟨(Nat.card_congr (complementsNamedDihedralCrossEquiv (R:=ZMod n)).toEquiv).trans card,
    (Nat.card_congr (complementsEx06ComplementLabels n).symm).trans card⟩

private abbrev csEx06Doubles (n : ℕ) := AddSubgroup.zmultiples (2 : ZMod n)

private theorem csEx06DoublesMembership (n : ℕ) (x : ZMod n) :
    x∈csEx06Doubles n ↔ ∃ z : ZMod n, x=2*z := by
  constructor
  · intro hx
    obtain ⟨m,hm⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
    refine ⟨(m : ZMod n),?_⟩
    rw [← hm,zsmul_eq_mul,mul_comm]
  · rintro ⟨z,rfl⟩
    obtain ⟨m,rfl⟩ := ZMod.intCast_surjective z
    apply AddSubgroup.mem_zmultiples_iff.mpr
    exact ⟨m,by rw [zsmul_eq_mul,mul_comm]⟩

theorem complementsEx06ConjugacyIffDoubles (n : ℕ) (a b : ZMod n) :
    (∃ g : SemiNamedDihedral (ZMod n),
      subgroupConjugate (Subgroup.zpowers (ComplementsNamedReflection a)) g =
        Subgroup.zpowers (ComplementsNamedReflection b)) ↔
      b-a∈csEx06Doubles n := by
  rw [complementsNamedDihedralConjugacy,csEx06DoublesMembership]
  refine exists_congr fun m => ?_
  rw [sub_eq_iff_eq_add, add_comm a (2*m)]

private theorem csEx06DoublesCard (n : ℕ) [NeZero n] :
    Nat.card (csEx06Doubles n) = n / Nat.gcd n 2 := by
  rw [Nat.card_zmultiples]
  exact ZMod.addOrderOf_coe 2 (NeZero.ne _)

theorem complementsEx06ClassSizesViaPrincipal (n : ℕ) [NeZero n] (a : ZMod n) :
    Nat.card {b : ZMod n // ∃ g : SemiNamedDihedral (ZMod n),
      subgroupConjugate (Subgroup.zpowers (ComplementsNamedReflection a)) g =
        Subgroup.zpowers (ComplementsNamedReflection b)} =
      n / Nat.gcd n 2 := by
  let e : (csEx06Doubles n : Type) ≃ {b : ZMod n // ∃ g : SemiNamedDihedral (ZMod n),
    subgroupConjugate (Subgroup.zpowers (ComplementsNamedReflection a)) g =
      Subgroup.zpowers (ComplementsNamedReflection b)} :=
    { toFun := fun v => ⟨v.val+a,(complementsEx06ConjugacyIffDoubles n a _).mpr (by
        rw [add_sub_cancel_right]; exact v.property)⟩
      invFun := fun b => ⟨b.val-a,(complementsEx06ConjugacyIffDoubles n a _).mp b.property⟩
      left_inv := fun v => Subtype.ext (add_sub_cancel_right _ _)
      right_inv := fun b => Subtype.ext (sub_add_cancel _ _) }
  exact (Nat.card_congr e.symm).trans (csEx06DoublesCard n)

theorem complementsEx06OddSingleClass (n : ℕ) [NeZero n] (odd : Odd n) :
    ∀ a b : ZMod n, ∃ g : SemiNamedDihedral (ZMod n),
      subgroupConjugate (Subgroup.zpowers (ComplementsNamedReflection a)) g =
        Subgroup.zpowers (ComplementsNamedReflection b) := by
  intro a b
  apply (complementsEx06ConjugacyIffDoubles n a b).mpr
  rw [csEx06DoublesMembership]
  obtain ⟨r,hr⟩ := odd
  have zero : (↑n : ZMod n)=0 := ZMod.natCast_self n
  have unit : (2 : ZMod n) * (- (r : ZMod n))=1 := by
    have castOdd := congrArg (fun z : ℕ => (z : ZMod n)) hr
    rw [zero,Nat.cast_add] at castOdd
    push_cast at castOdd
    linear_combination castOdd
  exact ⟨-(r : ZMod n)*(b-a),by rw [← mul_assoc,unit,one_mul]⟩

theorem complementsEx06EvenParityClasses (n : ℕ) [NeZero n] (even : Even n) (a b : ZMod n) :
    (∃ g : SemiNamedDihedral (ZMod n),
      subgroupConjugate (Subgroup.zpowers (ComplementsNamedReflection a)) g =
        Subgroup.zpowers (ComplementsNamedReflection b)) ↔ (a.val : ZMod 2)=(b.val : ZMod 2) := by
  have div : 2∣n := even.two_dvd
  let parity := ZMod.castHom div (ZMod 2)
  have exactVal (o : ZMod n) : parity o=(o.val : ZMod 2) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val o]
    rw [map_natCast]
  rw [complementsEx06ConjugacyIffDoubles,csEx06DoublesMembership,← exactVal,← exactVal]
  constructor
  · rintro ⟨z,e⟩
    have ep := congrArg parity e
    rw [map_sub,map_mul,map_ofNat,show (2 : ZMod 2)=0 by decide,zero_mul,sub_eq_zero] at ep
    exact ep.symm
  · intro same
    have zero : parity (b-a)=0 := by rw [map_sub,same,sub_self]
    rw [exactVal,ZMod.natCast_eq_zero_iff] at zero
    obtain ⟨k,hk⟩ := zero
    refine ⟨(k : ZMod n),?_⟩
    calc
      b-a = (↑(b-a).val : ZMod n) := (ZMod.natCast_zmod_val _).symm
      _ = _ := by rw [hk,Nat.cast_mul]; rfl

theorem complementsEx06EvenClassSize (n : ℕ) [NeZero n] (even : Even n) (a : ZMod n) :
    Nat.card {b : ZMod n // ∃ g : SemiNamedDihedral (ZMod n),
      subgroupConjugate (Subgroup.zpowers (ComplementsNamedReflection a)) g =
        Subgroup.zpowers (ComplementsNamedReflection b)} = n/2 := by
  rw [complementsEx06ClassSizesViaPrincipal,Nat.gcd_eq_right even.two_dvd]

theorem complementsEx06OddClassSize (n : ℕ) [NeZero n] (odd : Odd n) (a : ZMod n) :
    Nat.card {b : ZMod n // ∃ g : SemiNamedDihedral (ZMod n),
      subgroupConjugate (Subgroup.zpowers (ComplementsNamedReflection a)) g =
        Subgroup.zpowers (ComplementsNamedReflection b)} = n := by
  have cop : n.Coprime 2 := (Nat.coprime_two_right).mpr odd
  rw [complementsEx06ClassSizesViaPrincipal,show n.gcd 2=1 from cop,Nat.div_one]

end ComplementsExerciseDihedralClasses

open Arche.Lessons.Products.SemidirectProducts in
theorem complementsEx06SectionCount (n : ℕ) [NeZero n] :
    let N := CsEx06RotationBase n
    let _ : N.Normal := semidirectBaseNormal (semiNamedReflection (ZMod n))
    Nat.card {s : (SemiNamedDihedral (ZMod n) ⧸ N) →* SemiNamedDihedral (ZMod n) //
      homomorphicQuotientSection N s}=n := by
  let N := CsEx06RotationBase n
  let : N.Normal := semidirectBaseNormal (semiNamedReflection (ZMod n))
  change Nat.card {s : (SemiNamedDihedral (ZMod n) ⧸ N) →* SemiNamedDihedral (ZMod n) //
    homomorphicQuotientSection N s}=n
  rw [Nat.card_congr (csExCanonicalSectionComplementEquiv N),
    Nat.card_congr (Equiv.subtypeEquivRight (fun H => (csExComplementConditionIff N H).symm))]
  exact (complementsEx06CrossedAndComplementCounts n).2

end

section

section ComplementsExerciseOddInvolutions

open Equiv.Perm

private abbrev CsOddInvolutions (n : ℕ) :=
  {σ : Equiv.Perm (Fin n) // orderOf σ=2 ∧ sign σ=-1}

private noncomputable def csEx07PermutationComplements (n : ℕ) [Nontrivial (Fin n)] :
    CsOddInvolutions n ≃ {H : Subgroup (Equiv.Perm (Fin n)) // (alternatingGroup (Fin n)).IsComplement' H} := by
  let f (σ : CsOddInvolutions n) : {H : Subgroup (Equiv.Perm (Fin n)) // (alternatingGroup (Fin n)).IsComplement' H} :=
    ⟨Subgroup.zpowers σ.val,(complementsNamedOddInvolutionComplements _).mpr ⟨σ.val,σ.property.1,σ.property.2,rfl⟩⟩
  apply Equiv.ofBijective f
  constructor
  · intro a b eq
    exact Subtype.ext (complementsNamedOddInvolutionUnique a.property.1 b.property.1 (congrArg Subtype.val eq))
  · intro H
    obtain ⟨σ,ord,sgn,eq⟩ := (complementsNamedOddInvolutionComplements _).mp H.property
    exact ⟨⟨σ,ord,sgn⟩,Subtype.ext eq.symm⟩

private theorem csEx07OddCycleTypes {n : ℕ} (upper : n≤9) (σ : Equiv.Perm (Fin n)) :
    orderOf σ=2 ∧ sign σ=-1 ↔ σ.cycleType=Multiset.replicate 1 2 ∨ σ.cycleType=Multiset.replicate 3 2 := by
  constructor
  · rintro ⟨ord,sign⟩
    obtain ⟨k,pos,bound,cycle,sgn⟩ := complementsNamedInvolutionCycleData σ ord
    rw [Fintype.card_fin] at bound
    have odds := (neg_one_pow_eq_neg_one_iff_odd (by decide : (-1 : ℤˣ)≠1)).mp (sgn.symm.trans sign)
    rcases (show k=1 ∨ k=3 by obtain ⟨r,h⟩ := odds; omega) with rfl|rfl
    · exact .inl cycle
    · exact .inr cycle
  · intro h
    rw [← lcm_cycleType,sign_of_cycleType']
    rcases h with e|e <;> rw [e] <;> decide

private def csEx07CycleFamily (n k : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter (fun σ => σ.cycleType=Multiset.replicate k 2)

private theorem csEx07CycleFamiliesDisjoint (n : ℕ) :
    Disjoint (csEx07CycleFamily n 1) (csEx07CycleFamily n 3) := by
  apply Finset.disjoint_left.mpr
  intro σ ha hb
  have a := (Finset.mem_filter.mp ha).2
  have b := (Finset.mem_filter.mp hb).2
  exact (by decide : Multiset.replicate 1 (2 : ℕ) ≠ Multiset.replicate 3 2) (a.symm.trans b)

theorem complementsEx07PermutationComplementCounts (n : ℕ) (lower : 6≤n) (upper : n≤9) :
    Nat.card {H : Subgroup (Equiv.Perm (Fin n)) // (alternatingGroup (Fin n)).IsComplement' H} =
      n.factorial / (2 * (n-2).factorial) + n.factorial / (48 * (n-6).factorial) := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  let e : CsOddInvolutions n ≃ ↥(csEx07CycleFamily n 1 ∪ csEx07CycleFamily n 3) :=
    Equiv.subtypeEquivRight (fun σ => (csEx07OddCycleTypes upper σ).trans (by
      simp only [csEx07CycleFamily,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and]))
  rw [Nat.card_congr (csEx07PermutationComplements n).symm,Nat.card_congr e,Nat.card_eq_finsetCard,
    Finset.card_union_of_disjoint (csEx07CycleFamiliesDisjoint n)]
  unfold csEx07CycleFamily
  rw [complementsNamedInvolutionCount (α:=Fin n) 1 (by decide) (by rw [Fintype.card_fin]; omega),
    complementsNamedInvolutionCount (α:=Fin n) 3 (by decide) (by rw [Fintype.card_fin]; omega),Fintype.card_fin]
  rfl

theorem complementsEx07SpecificPermutationCounts :
    Nat.card {H : Subgroup (Equiv.Perm (Fin 6)) // (alternatingGroup (Fin 6)).IsComplement' H}=30 ∧
    Nat.card {H : Subgroup (Equiv.Perm (Fin 7)) // (alternatingGroup (Fin 7)).IsComplement' H}=126 ∧
    Nat.card {H : Subgroup (Equiv.Perm (Fin 8)) // (alternatingGroup (Fin 8)).IsComplement' H}=448 := by
  constructor
  · exact (complementsEx07PermutationComplementCounts 6 (by decide) (by decide)).trans (by decide)
  · constructor
    · exact (complementsEx07PermutationComplementCounts 7 (by decide) (by decide)).trans (by decide)
    · exact (complementsEx07PermutationComplementCounts 8 (by decide) (by decide)).trans (by decide)

theorem complementsEx07TwoConjugacyClasses (n : ℕ) (lower : 6≤n) (upper : n≤9) :
    ∃ H K : Subgroup (Equiv.Perm (Fin n)),
      (alternatingGroup (Fin n)).IsComplement' H ∧ (alternatingGroup (Fin n)).IsComplement' K ∧
      (¬ ∃ g : Equiv.Perm (Fin n), subgroupConjugate H g=K) ∧
      ∀ L : Subgroup (Equiv.Perm (Fin n)), (alternatingGroup (Fin n)).IsComplement' L →
        (∃ g : Equiv.Perm (Fin n), subgroupConjugate H g=L) ∨
        (∃ g : Equiv.Perm (Fin n), subgroupConjugate K g=L) := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  obtain ⟨h,hcycle,hord,hsgn⟩ := (complementsNamedInvolutionOddCycleTypes (α:=Fin n) 1 (by decide)
    (by rw [Fintype.card_fin]; omega)).mpr (by decide)
  obtain ⟨k,kcycle,kord,ksgn⟩ := (complementsNamedInvolutionOddCycleTypes (α:=Fin n) 3 (by decide)
    (by rw [Fintype.card_fin]; omega)).mpr (by decide)
  refine ⟨Subgroup.zpowers h,Subgroup.zpowers k,
    (complementsNamedOddInvolutionComplements _).mpr ⟨h,hord,hsgn,rfl⟩,
    (complementsNamedOddInvolutionComplements _).mpr ⟨k,kord,ksgn,rfl⟩,?_,?_⟩
  · intro h
    have c := (complementsNamedInvolutionsConjugacy hord kord).mp h
    rw [hcycle,kcycle] at c
    exact (by decide : Multiset.replicate 1 (2:ℕ) ≠ Multiset.replicate 3 2) c
  · intro L comp
    obtain ⟨x,ord,sgn,rfl⟩ := (complementsNamedOddInvolutionComplements L).mp comp
    rcases (csEx07OddCycleTypes upper x).mp ⟨ord,sgn⟩ with e|e
    · exact Or.inl ((complementsNamedInvolutionsConjugacy hord ord).mpr (hcycle.trans e.symm))
    · exact Or.inr ((complementsNamedInvolutionsConjugacy kord ord).mpr (kcycle.trans e.symm))

end ComplementsExerciseOddInvolutions

end

section

section ComplementsExercisesSplittingWitnesses

open Arche.Lessons.Homomorphisms.Automorphisms
open Arche.Lessons.Homomorphisms.CharacteristicSubgroups
open Arche.Lessons.Products.InternalSemidirectProducts
open Arche.Lessons.Products.SemidirectProducts

private theorem csEx08InvolutionsContainedPreventComplement {G : Type*} [Group G] (K : Subgroup G)
    (idx : K.index=2) (all : ∀ x : G, x^2=1 → x∈K) : ¬ ∃ H, K.IsComplement' H := by
  rintro ⟨H,comp⟩
  have size := comp.symm.index_eq_card.symm.trans idx
  obtain ⟨x,ne,_⟩ := (Nat.card_eq_two_iff' (1 : H)).mp size
  have sq : (x : G)^2=1 := by
    have kill : x^Nat.card H=1 := pow_card_eq_one'
    rw [size] at kill
    exact congrArg Subtype.val kill
  have both : (x : G)∈K⊓H := ⟨all x sq,x.property⟩
  rw [disjoint_iff.mp comp.disjoint,Subgroup.mem_bot] at both
  exact ne (Subtype.ext both)

private theorem csEx08zInK0 : characteristicD4Centre≤characteristicD4K₁ := by
  intro x hx
  change x∈({1,automorphismsD4r^2} : Finset AutomorphismsD4) at hx
  change x∈({1,automorphismsD4r^2,automorphismsD4s,automorphismsD4r^2*automorphismsD4s} : Finset AutomorphismsD4)
  exact (by decide : ∀ x : AutomorphismsD4, x∈({1,automorphismsD4r^2} : Finset AutomorphismsD4) →
    x∈({1,automorphismsD4r^2,automorphismsD4s,automorphismsD4r^2*automorphismsD4s} : Finset AutomorphismsD4)) x hx

theorem complementsEx08SmallerNormalD4Witness :
    characteristicD4Centre.Normal ∧ characteristicD4K₁.Normal ∧
    characteristicD4Centre≤characteristicD4K₁ ∧
    characteristicD4K₁.IsComplement' characteristicD4ShiftedReflection ∧
    (characteristicD4Centre.subgroupOf characteristicD4K₁).IsComplement'
      (characteristicD4Reflection.subgroupOf characteristicD4K₁) ∧
    ¬ ∃ H, characteristicD4Centre.IsComplement' H := by
  have cardK : Nat.card characteristicD4K₁=4 :=
    (Nat.card_eq_finsetCard ({1,automorphismsD4r^2,automorphismsD4s,
      automorphismsD4r^2*automorphismsD4s} : Finset AutomorphismsD4)).trans (by decide)
  have cardZ : Nat.card characteristicD4Centre=2 :=
    (Nat.card_eq_finsetCard ({1,automorphismsD4r^2} : Finset AutomorphismsD4)).trans (by decide)
  have cardS : Nat.card characteristicD4Reflection=2 :=
    (Nat.card_eq_finsetCard ({1,automorphismsD4s} : Finset AutomorphismsD4)).trans (by decide)
  have cardR : Nat.card characteristicD4ShiftedReflection=2 :=
    (Nat.card_eq_finsetCard ({1,automorphismsD4r*automorphismsD4s} : Finset AutomorphismsD4)).trans (by decide)
  have nZ : characteristicD4Centre.Normal := by
    apply Subgroup.normal_of_le_center
    intro x hx
    change x∈({1,automorphismsD4r^2} : Finset AutomorphismsD4) at hx
    exact Subgroup.mem_center_iff.mpr ((by decide : ∀ x∈({1,automorphismsD4r^2} : Finset AutomorphismsD4),
      ∀ g : AutomorphismsD4, g*x=x*g) x hx)
  have nK : characteristicD4K₁.Normal := by
    apply Subgroup.normal_of_index_eq_two
    have prod := characteristicD4K₁.index_mul_card
    rw [cardK,DihedralGroup.nat_card] at prod
    omega
  refine ⟨nZ,nK,csEx08zInK0,?_,?_,internalSemidirectEx05DihedralCentreNoComplement⟩
  · apply Subgroup.isComplement'_of_card_mul_and_disjoint
    · rw [cardK,cardR,DihedralGroup.nat_card]
    · apply disjoint_iff_inf_le.mpr
      rintro x ⟨hx,hy⟩
      change x∈({1,automorphismsD4r^2,automorphismsD4s,
        automorphismsD4r^2*automorphismsD4s} : Finset AutomorphismsD4) at hx
      change x∈({1,automorphismsD4r*automorphismsD4s} : Finset AutomorphismsD4) at hy
      exact Subgroup.mem_bot.mpr ((by decide : ∀ x∈({1,automorphismsD4r^2,automorphismsD4s,
        automorphismsD4r^2*automorphismsD4s} : Finset AutomorphismsD4),
        x∈({1,automorphismsD4r*automorphismsD4s} : Finset AutomorphismsD4) → x=1) x hx hy)
  · have sLe : characteristicD4Reflection≤characteristicD4K₁ := by
      intro x hx
      exact (by decide : ∀ x∈({1,automorphismsD4s} : Finset AutomorphismsD4),
        x∈({1,automorphismsD4r^2,automorphismsD4s,automorphismsD4r^2*automorphismsD4s} : Finset AutomorphismsD4)) x hx
    have zz := Nat.card_congr (Subgroup.subgroupOfEquivOfLe csEx08zInK0).toEquiv
    have ss := Nat.card_congr (Subgroup.subgroupOfEquivOfLe sLe).toEquiv
    apply Subgroup.isComplement'_of_card_mul_and_disjoint
    · rw [zz,ss,cardZ,cardS,cardK]
    · apply disjoint_iff_inf_le.mpr
      rintro x ⟨hx,hy⟩
      apply Subgroup.mem_bot.mpr
      apply Subtype.ext
      exact (by decide : ∀ x∈({1,automorphismsD4r^2} : Finset AutomorphismsD4),
        x∈({1,automorphismsD4s} : Finset AutomorphismsD4) → x=1) x hx hy

theorem complementsEx08NaturalProductChainFailsClosure :
    automorphismsD4s*(automorphismsD4r*automorphismsD4s)=automorphismsD4r^3 ∧
    (automorphismsD4r^3)^2=automorphismsD4r^2 ∧
    automorphismsD4r^2∉({1,automorphismsD4s,automorphismsD4r*automorphismsD4s,automorphismsD4r^3}
      : Finset AutomorphismsD4) := by decide

private abbrev CsExC4 := Multiplicative (ZMod 4)
private abbrev CsExC2 := Multiplicative (ZMod 2)
private abbrev CsEx82 := CsExC4 × CsExC2

private def csEx08Reduction : CsExC4 →* CsExC2 :=
  (ZMod.castHom (by decide : 2∣4) (ZMod 2)).toAddMonoidHom.toMultiplicative

private def csEx08K : Subgroup CsEx82 := (csEx08Reduction.comp (MonoidHom.fst _ _)).ker
private def csEx08N : Subgroup CsEx82 := (⊥ : Subgroup CsExC4).prod ⊤
private def csEx08H : Subgroup CsEx82 := (⊤ : Subgroup CsExC4).prod ⊥

theorem complementsEx08LargerNormalWitness :
    csEx08N.Normal ∧ csEx08K.Normal ∧ csEx08N≠⊥ ∧ csEx08K≠⊤ ∧ csEx08N≤csEx08K ∧
    csEx08N.IsComplement' csEx08H ∧ ¬ ∃ H, csEx08K.IsComplement' H := by
  let f := csEx08Reduction.comp (MonoidHom.fst CsExC4 CsExC2)
  have surj : Function.Surjective f := by
    intro x
    obtain ⟨y,hy⟩ := ZMod.castHom_surjective (by decide : 2∣4) x.toAdd
    exact ⟨(Multiplicative.ofAdd y,1),congrArg Multiplicative.ofAdd hy⟩
  have idx : csEx08K.index=2 := by
    change f.ker.index=2
    rw [Subgroup.index_ker,f.range_eq_top_of_surjective surj,Subgroup.card_top,Nat.card_eq_fintype_card]
    decide
  refine ⟨inferInstance,inferInstance,?_,?_,?_,?_,csEx08InvolutionsContainedPreventComplement _ idx ?_⟩
  · intro bot
    have mem : ((1, Multiplicative.ofAdd (1 : ZMod 2)) : CsEx82)∈csEx08N :=
      ⟨Subgroup.one_mem _,Subgroup.mem_top _⟩
    rw [bot,Subgroup.mem_bot] at mem
    exact (by decide : ((1, Multiplicative.ofAdd (1 : ZMod 2)) : CsEx82)≠1) mem
  · intro top
    rw [top,Subgroup.index_top] at idx
    omega
  · rintro ⟨a,b⟩ ha
    have aOne : a=1 := Subgroup.mem_bot.mp ha.1
    change csEx08Reduction a=1
    rw [aOne,map_one]
  · apply (csExComplementConditionIff _ _).mp
    constructor
    · rintro ⟨a,b⟩
      exact ⟨⟨(1,b),Subgroup.one_mem _,Subgroup.mem_top _⟩,
        ⟨(a,1),Subgroup.mem_top _,Subgroup.one_mem _⟩,Prod.ext (one_mul _) (mul_one _)⟩
    · apply bot_unique
      rintro ⟨a,b⟩ ⟨ha,hb⟩
      exact Subgroup.mem_bot.mpr (Prod.ext (Subgroup.mem_bot.mp ha.1) (Subgroup.mem_bot.mp hb.2))
  · intro x hx
    change csEx08Reduction x.1=1
    exact (by decide : ∀ x : CsEx82, x^2=1 → csEx08Reduction x.1=1) x hx

theorem complementsEx08ProperChainOrderAtLeastEight {G : Type*} [Group G] [Finite G]
    (N K : Subgroup G) (subset : N≤K) (nOne : N≠⊥) (kAll : K≠⊤)
    (splitN : ∃ H, N.IsComplement' H) (notSplitK : ¬ ∃ H, K.IsComplement' H) : 8≤Nat.card G := by
  have ne : N≠K := fun e => notSplitK (e ▸ splitN)
  have n : 2≤Nat.card N := by
    have pos : 0<Nat.card N := Nat.card_pos
    exact Nat.succ_le_iff.mpr (lt_of_le_of_ne pos (fun h => nOne (Subgroup.card_eq_one.mp h.symm)))
  have kn : 2≤N.relIndex K := by
    have pos : 0 < N.relIndex K := by
      change 0 < Nat.card (K ⧸ N.subgroupOf K)
      exact Nat.card_pos
    exact Nat.succ_le_iff.mpr (lt_of_le_of_ne pos
      (fun h => ne (le_antisymm subset (Subgroup.relIndex_eq_one.mp h.symm))))
  have gk : 2≤K.index := by
    have pos : 0<K.index := Subgroup.index_pos
    exact Nat.succ_le_iff.mpr (lt_of_le_of_ne pos (fun h => kAll (Subgroup.index_eq_one.mp h.symm)))
  have card := N.index_mul_card
  rw [← Subgroup.relIndex_mul_index subset] at card
  rw [← card]
  exact Nat.mul_le_mul (Nat.mul_le_mul kn gk) n

private def csEx08IntParity : Multiplicative ℤ →* CsExC2 :=
  (Int.castAddHom (ZMod 2)).toMultiplicative

private def csEx08IntInversion : Multiplicative ℤ →* MulAut (Multiplicative (ZMod 3)) :=
  (cyclicTwistAction 2 (-1 : (ZMod 3)ˣ) (by simp)).comp csEx08IntParity

abbrev ComplementsEx08InfiniteSwap := Multiplicative (ZMod 3) ⋊[csEx08IntInversion] Multiplicative ℤ

noncomputable instance csEx08NormalBase :
    (SemidirectProduct.inl : Multiplicative (ZMod 3) →* ComplementsEx08InfiniteSwap).range.Normal :=
  semidirectBaseNormal csEx08IntInversion

theorem complementsEx08InfiniteCyclicSplitsButNotDirect :
    Nonempty ((ComplementsEx08InfiniteSwap ⧸
      (SemidirectProduct.inl : Multiplicative (ZMod 3) →* ComplementsEx08InfiniteSwap).range)
        ≃* Multiplicative ℤ) ∧
    ¬ Nonempty (ComplementsEx08InfiniteSwap ≃* (Multiplicative (ZMod 3) × Multiplicative ℤ)) := by
  let π : ComplementsEx08InfiniteSwap →* Multiplicative ℤ := SemidirectProduct.rightHom
  have ker : (SemidirectProduct.inl : Multiplicative (ZMod 3) →* ComplementsEx08InfiniteSwap).range=π.ker :=
    SemidirectProduct.range_inl_eq_ker_rightHom
  refine ⟨?_,?_⟩
  · have right : Nonempty ((ComplementsEx08InfiniteSwap ⧸ π.ker) ≃* Multiplicative ℤ) :=
      ⟨QuotientGroup.quotientKerEquivOfSurjective π SemidirectProduct.rightHom_surjective⟩
    -- Transport the two quotient groups along the equality of the normal kernels.
    let eq := QuotientGroup.quotientMulEquivOfEq ker
    exact ⟨eq.trans right.some⟩
  rintro ⟨e⟩
  let x : ComplementsEx08InfiniteSwap := ⟨Multiplicative.ofAdd 1,1⟩
  let y : ComplementsEx08InfiniteSwap := ⟨1,Multiplicative.ofAdd 1⟩
  have no : x*y≠y*x := by
    intro same
    have left := congrArg (fun z : ComplementsEx08InfiniteSwap => z.left.toAdd) same
    have first : (x*y).left.toAdd=1 := by
      change ((1 : ZMod 3) + ((csEx08IntInversion 1) (1 : Multiplicative (ZMod 3))).toAdd)=1
      rw [map_one]
      exact add_zero _
    have second : (y*x).left.toAdd=2 := by
      change (1 : Multiplicative (ZMod 3)).toAdd +
        ((csEx08IntInversion (Multiplicative.ofAdd (1 : ℤ))) (Multiplicative.ofAdd (1 : ZMod 3))).toAdd=2
      change 0+_=2
      rw [zero_add]
      have parity : csEx08IntParity (Multiplicative.ofAdd (1 : ℤ)) = Multiplicative.ofAdd 1 := by
        change ((↑(1 : ℤ) : ZMod 2))=1
        exact Int.cast_one
      change ((cyclicTwistAction 2 (-1 : (ZMod 3)ˣ) _ (csEx08IntParity (Multiplicative.ofAdd 1)))
        (Multiplicative.ofAdd (1 : ZMod 3))).toAdd=2
      rw [parity]
      decide
    rw [first,second] at left
    exact (by decide : (1 : ZMod 3)≠2) left
  exact no (e.injective ((e.map_mul x y).trans ((mul_comm (e x) (e y)).trans (e.map_mul y x).symm)))

end ComplementsExercisesSplittingWitnesses

section ComplementsExercisesShortExamples

open Arche.Lessons.Homomorphisms.Automorphisms
open Arche.Lessons.Homomorphisms.CharacteristicSubgroups
open Arche.Lessons.Products.InternalSemidirectProducts

private theorem csEx03AmbientCommutesFromNormalComplements {G : Type*} [Group G]
    (N K : Subgroup G) [N.Normal] [K.Normal] (comp : N.IsComplement' K)
    (ncomm : ∀ x y : N, x*y=y*x) (kcomm : ∀ x y : K, x*y=y*x) : ∀ x y : G, x*y=y*x := by
  intro x y
  obtain ⟨⟨n,k⟩,rfl⟩ := comp.2 x
  obtain ⟨⟨m,l⟩,rfl⟩ := comp.2 y
  have move (h : K) (g : N) : (h : G)*(g : G)=(g : G)*(h : G) :=
    (internalSemidirectEx03TwoNormalForceCommutation N K (disjoint_iff.mp comp.disjoint) h g).eq
  have rearrange (a b : N) (c d : K) :
      ((a : G)*(c : G))*((b : G)*(d : G))=((a : G)*(b : G))*((c : G)*(d : G)) := by
    calc
      _ = (a : G)*((c : G)*(b : G))*(d : G) := by simp only [mul_assoc]
      _ = (a : G)*((b : G)*(c : G))*(d : G) := by rw [move c b]
      _ = _ := by simp only [mul_assoc]
  change ((n : G)*(k : G))*((m : G)*(l : G))=((m : G)*(l : G))*((n : G)*(k : G))
  calc
    _ = ((n : G)*(m : G))*((k : G)*(l : G)) := rearrange n m k l
    _ = ((m : G)*(n : G))*((l : G)*(k : G)) := by
      rw [show (n : G)*(m : G)=(m : G)*(n : G) from congrArg Subtype.val (ncomm n m),
        show (k : G)*(l : G)=(l : G)*(k : G) from congrArg Subtype.val (kcomm k l)]
    _ = _ := (rearrange m n l k).symm

private theorem csEx03NormalComplementImpossible {G : Type*} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] (p : ℕ) (prime : Nat.Prime p) (index : N.index=p)
    (ncomm : ∀ x y : N, x*y=y*x) (noncomm : ∃ x y : G, x*y≠y*x) :
    ¬ ∃ K : Subgroup G, N.IsComplement' K ∧ K.Normal := by
  rintro ⟨K,comp,normal⟩
  let := normal
  let : Fact p.Prime := ⟨prime⟩
  have card : Nat.card K=p := comp.symm.index_eq_card.symm.trans index
  let : IsCyclic K := isCyclic_of_prime_card card
  obtain ⟨x,y,h⟩ := noncomm
  exact h (csEx03AmbientCommutesFromNormalComplements N K comp ncomm (fun a b => (inferInstance : IsMulCommutative _).is_comm.comm a b) x y)

private def csEx01A4Cycle (i : Fin 4) : alternatingGroup (Fin 4) :=
  ⟨(![Equiv.swap 1 2*Equiv.swap 2 3, Equiv.swap 0 2*Equiv.swap 2 3,
      Equiv.swap 0 1*Equiv.swap 1 3, Equiv.swap 0 1*Equiv.swap 1 2] : Fin 4 → Equiv.Perm (Fin 4)) i,
    Equiv.Perm.mem_alternatingGroup.mpr ((by decide : ∀ i, Equiv.Perm.sign
      ((![Equiv.swap 1 2*Equiv.swap 2 3, Equiv.swap 0 2*Equiv.swap 2 3,Equiv.swap 0 1*Equiv.swap 1 3,
        Equiv.swap 0 1*Equiv.swap 1 2] : Fin 4 → Equiv.Perm (Fin 4)) i)=1) i)⟩

private def csEx01A4Double (i : Fin 4) : alternatingGroup (Fin 4) :=
  ⟨(![1,Equiv.swap 0 1*Equiv.swap 2 3,Equiv.swap 0 2*Equiv.swap 1 3,
      Equiv.swap 0 3*Equiv.swap 1 2] : Fin 4 → Equiv.Perm (Fin 4)) i,
    Equiv.Perm.mem_alternatingGroup.mpr ((by decide : ∀ i, Equiv.Perm.sign
      ((![1,Equiv.swap 0 1*Equiv.swap 2 3,Equiv.swap 0 2*Equiv.swap 1 3,
        Equiv.swap 0 3*Equiv.swap 1 2] : Fin 4 → Equiv.Perm (Fin 4)) i)=1) i)⟩

private theorem csEx01A4DoublesInV (i : Fin 4) : csEx01A4Double i∈characteristicA4Klein := by
  change csEx01A4Double i ∈ ({1,csEx01A4Double 1,csEx01A4Double 2,csEx01A4Double 3} :
    Finset (alternatingGroup (Fin 4)))
  revert i
  decide

private theorem csEx01A4CardV : Nat.card characteristicA4Klein=4 :=
  (Nat.card_eq_finsetCard ({1,csEx01A4Double 1,csEx01A4Double 2,csEx01A4Double 3} :
    Finset (alternatingGroup (Fin 4)))).trans (by decide)

private abbrev CsExA4 := alternatingGroup (Fin 4)
private theorem csEx01A4Card : Nat.card CsExA4=12 := by rw [Nat.card_eq_fintype_card]; decide

private theorem csEx01A4Catalogue (H : Subgroup CsExA4) :
    characteristicA4Klein.IsComplement' H ↔ ∃ i : Fin 4, Subgroup.zpowers (csEx01A4Cycle i)=H := by
  have e : characteristicA4Klein.Normal :=
    (characteristicA4Types characteristicA4Klein).1.mpr (Or.inr (Or.inl rfl))
  have p : characteristicA4Klein≠⊥ := by
    intro eq
    have card := csEx01A4CardV
    rw [eq,Subgroup.card_bot] at card
    omega
  have q : characteristicA4Klein≠⊤ := by
    intro eq
    have card := csEx01A4CardV
    rw [eq,Subgroup.card_top,csEx01A4Card] at card
    omega
  exact (internalSemidirectEx05A4NormalComplementCatalogue _ H e p q).2

theorem complementsEx01A4NormalAndComplements :
    (∀ N : Subgroup CsExA4, N.Normal ↔ N=⊥ ∨ N=characteristicA4Klein ∨ N=⊤) ∧
    Nat.card {H : Subgroup CsExA4 // characteristicA4Klein.IsComplement' H}=4 ∧
    ∀ H K : Subgroup CsExA4, characteristicA4Klein.IsComplement' H →
      characteristicA4Klein.IsComplement' K →
      ∃ g : characteristicA4Klein, subgroupConjugate H (g : CsExA4)=K := by
  refine ⟨fun _ => (characteristicA4Types _).1,internalSemidirectEx05A4FourComplements,?_⟩
  intro H K hc kc
  obtain ⟨i,rfl⟩ := (csEx01A4Catalogue H).mp hc
  obtain ⟨j,rfl⟩ := (csEx01A4Catalogue K).mp kc
  obtain ⟨g,eq⟩ := (by decide : ∀ i j : Fin 4, ∃ g : Fin 4,
    csEx01A4Double g*csEx01A4Cycle i*(csEx01A4Double g)⁻¹=csEx01A4Cycle j ∨
    csEx01A4Double g*csEx01A4Cycle i*(csEx01A4Double g)⁻¹=(csEx01A4Cycle j)⁻¹) i j
  refine ⟨⟨csEx01A4Double g,csEx01A4DoublesInV g⟩,?_⟩
  unfold subgroupConjugate
  rw [MonoidHom.map_zpowers]
  change Subgroup.zpowers (csEx01A4Double g*csEx01A4Cycle i*(csEx01A4Double g)⁻¹)=_
  rcases eq with h|h
  · rw [h]
  · rw [h,Subgroup.zpowers_inv]

theorem complementsEx03ThreeSplitNotDirect :
    (alternatingGroup (Fin 3)).IsComplement' (Subgroup.zpowers automorphismsS3t12) ∧
    (¬ ∃ H, (alternatingGroup (Fin 3)).IsComplement' H ∧ H.Normal) ∧
    characteristicA4Klein.IsComplement' (Subgroup.zpowers (csEx01A4Cycle 3)) ∧
    (¬ ∃ H, characteristicA4Klein.IsComplement' H ∧ H.Normal) ∧
    characteristicD4Rotations.IsComplement' characteristicD4Reflection ∧
    (¬ ∃ H, characteristicD4Rotations.IsComplement' H ∧ H.Normal) := by
  have cA3 : Nat.card (alternatingGroup (Fin 3))=3 := by rw [Nat.card_eq_fintype_card]; decide
  have cS3 : Nat.card AutomorphismsS3=6 := by rw [Nat.card_eq_fintype_card]; decide
  have iA3 : (alternatingGroup (Fin 3)).index=2 := by
    have prod := (alternatingGroup (Fin 3)).index_mul_card
    rw [cA3,cS3] at prod
    omega
  have vidx : characteristicA4Klein.index=3 := by
    have prod := characteristicA4Klein.index_mul_card
    rw [csEx01A4CardV,csEx01A4Card] at prod
    omega
  have cR : Nat.card characteristicD4Rotations=4 :=
    (Nat.card_eq_finsetCard ({1,automorphismsD4r,automorphismsD4r^2,automorphismsD4r^3}
      : Finset AutomorphismsD4)).trans (by decide)
  have cH : Nat.card characteristicD4Reflection=2 :=
    (Nat.card_eq_finsetCard ({1,automorphismsD4s} : Finset AutomorphismsD4)).trans (by decide)
  have ridx : characteristicD4Rotations.index=2 := by
    have prod := characteristicD4Rotations.index_mul_card
    rw [cR,DihedralGroup.nat_card] at prod
    omega
  let : characteristicA4Klein.Normal := (characteristicA4Types _).1.mpr (.inr (.inl rfl))
  let : characteristicD4Rotations.Normal := Subgroup.normal_of_index_eq_two ridx
  refine ⟨(internalSemidirectEx05S3Complements _).mpr ⟨0,rfl⟩,?_ ,
    (csEx01A4Catalogue _).mpr ⟨3,rfl⟩,?_,?_,?_⟩
  · apply csEx03NormalComplementImpossible _ 2 Nat.prime_two iA3
    · let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      let : IsCyclic (alternatingGroup (Fin 3)) := isCyclic_of_prime_card cA3
      exact fun a b => (inferInstance : IsMulCommutative _).is_comm.comm a b
    · exact ⟨automorphismsS3t12,automorphismsS3t23,by decide⟩
  · apply csEx03NormalComplementImpossible _ 3 Nat.prime_three vidx
    · intro a b
      apply Subtype.ext
      exact (by decide : ∀ a b : CsExA4, a∈({1,csEx01A4Double 1,csEx01A4Double 2,
        csEx01A4Double 3} : Finset CsExA4) → b∈({1,csEx01A4Double 1,csEx01A4Double 2,
        csEx01A4Double 3} : Finset CsExA4) → a*b=b*a) a b a.property b.property
    · exact ⟨csEx01A4Cycle 3,csEx01A4Double 1,by decide⟩
  · apply Subgroup.isComplement'_of_card_mul_and_disjoint
    · rw [cR,cH,DihedralGroup.nat_card]
    · apply disjoint_iff_inf_le.mpr
      rintro x ⟨a,b⟩
      exact Subgroup.mem_bot.mpr ((by decide : ∀ x : AutomorphismsD4,
        x∈({1,automorphismsD4r,automorphismsD4r^2,automorphismsD4r^3} : Finset AutomorphismsD4) →
        x∈({1,automorphismsD4s} : Finset AutomorphismsD4) → x=1) x a b)
  · apply csEx03NormalComplementImpossible _ 2 Nat.prime_two ridx
    · intro a b
      apply Subtype.ext
      exact (by decide : ∀ a b : AutomorphismsD4,
        a∈({1,automorphismsD4r,automorphismsD4r^2,automorphismsD4r^3} : Finset AutomorphismsD4) →
        b∈({1,automorphismsD4r,automorphismsD4r^2,automorphismsD4r^3} : Finset AutomorphismsD4) → a*b=b*a)
        a b a.property b.property
    · exact ⟨automorphismsD4r,automorphismsD4s,by decide⟩

open Arche.Lessons.Products.InternalDirectProduct in
theorem complementsEx03CyclicSixDirect :
    internalOpeningCyclicTwo.IsComplement' internalOpeningCyclicThree ∧ internalOpeningCyclicThree.Normal :=
  ⟨((csExComplementConditionIff _ _).mp ⟨internalSemiNamedC6Factors.2.2,internalSemiNamedC6Factors.2.1⟩).symm,
    inferInstance⟩

end ComplementsExercisesShortExamples

open Arche.Lessons.Products.InternalSemidirectProducts in
theorem complementsEx03ThreeNotSplit :
    (¬ ∃ H, csEx08Reduction.ker.IsComplement' H) ∧
    (¬ ∃ H, (csExSubgroupOfFinset csExQ8Centre (by decide)).IsComplement' H) ∧
    ¬ ∃ H, (Subgroup.zpowers (QuaternionGroup.a (1 : ZMod 4) : QuaternionGroup 2)).IsComplement' H := by
  refine ⟨internalSemidirectEx07CyclicQuotientC4Witness.2,?_,
    internalSemidirectEx07QuaternionPrimeIndexNoComplement.2.2.2⟩
  let N := csExSubgroupOfFinset csExQ8Centre (by decide)
  have size : Nat.card N=2 := (Nat.card_eq_finsetCard csExQ8Centre).trans (by decide)
  apply complementsEx01QuaternionNoProperSplitting N
  · intro eq
    rw [eq,Subgroup.card_bot] at size
    omega
  · intro eq
    rw [eq,Subgroup.card_top,Nat.card_eq_fintype_card,QuaternionGroup.card] at size
    omega

end

section

section ComplementsExercisesIntermediateS4

open Arche.Lessons.Homomorphisms.SimpleGroups
open Arche.Lessons.Products.InternalSemidirectProducts

private def csEx05SmallTransposition (i : Fin 3) : CsExS3 :=
  ![Equiv.swap 0 2,Equiv.swap 1 2,Equiv.swap 0 1] i

private def csEx05S3List (i : Fin 6) : Finset CsExS3 :=
  ![{1},{1,csEx05SmallTransposition 0},{1,csEx05SmallTransposition 1},{1,csEx05SmallTransposition 2},
    {1,Equiv.swap 0 1*Equiv.swap 1 2,(Equiv.swap 0 1*Equiv.swap 1 2)⁻¹},Finset.univ] i

private def csEx05S3Subgroup (i : Fin 6) : Subgroup CsExS3 :=
  csExSubgroupOfFinset (csEx05S3List i) ((by decide : ∀ i, csExClosedByDivision (csEx05S3List i)) i)

def complementsEx05NamedIntermediate (i : Fin 6) : Subgroup CsExS4 :=
  (csEx05S3Subgroup i).comap complementsEx04PairingsAction

private theorem csEx05S3Subgroups (J : Subgroup CsExS3) : ∃ i : Fin 6, J=csEx05S3Subgroup i := by
  obtain ⟨i,eq⟩ := (by decide : ∀ T∈(Finset.univ : Finset CsExS3).powerset,
    csExClosedByDivision T → ∃ i, T=csEx05S3List i) (csExCarrier J)
    (Finset.mem_powerset.mpr (Finset.subset_univ _)) (csExCarrier_closed J)
  refine ⟨i,SetLike.coe_injective ?_⟩
  rw [← csExCarrier_coe J,eq]
  rfl

theorem complementsEx05IntermediateCatalogue (K : Subgroup CsExS4) :
    simpleExamplesS4Klein≤K ↔ ∃ i : Fin 6, K=complementsEx05NamedIntermediate i := by
  rw [← complementsEx04PairingsKernel]
  constructor
  · intro le
    obtain ⟨i,eq⟩ := csEx05S3Subgroups (K.map complementsEx04PairingsAction)
    exact ⟨i,(Subgroup.comap_map_eq_self le).symm.trans (congrArg (Subgroup.comap _) eq)⟩
  · rintro ⟨i,rfl⟩ x hx
    change complementsEx04PairingsAction x=1 at hx
    change complementsEx04PairingsAction x∈csEx05S3Subgroup i
    exact hx.symm ▸ (csEx05S3Subgroup i).one_mem

private def csEx05AmbientList (i : Fin 6) : Finset CsExS4 :=
  Finset.univ.filter (fun x => complementsEx04PairingsAction x∈csEx05S3List i)

private theorem csEx05AmbientCarrier (i : Fin 6) :
    csExCarrier (complementsEx05NamedIntermediate i)=csEx05AmbientList i := by
  ext x
  rw [csExCarrier_mem]
  simp only [csEx05AmbientList,Finset.mem_filter,Finset.mem_univ,true_and]
  rfl

theorem complementsEx05IntermediateOrders (i : Fin 6) :
    Nat.card (complementsEx05NamedIntermediate i)=(![4,8,8,8,12,24] : Fin 6 → ℕ) i := by
  rw [← csExCarrier_card,csEx05AmbientCarrier]
  exact (by decide : ∀ i : Fin 6, (csEx05AmbientList i).card=(![4,8,8,8,12,24] : Fin 6 → ℕ) i) i

private def csEx05D4Rotation (i : Fin 3) : CsExS4 :=
  (![Equiv.swap 0 1*Equiv.swap 1 2*Equiv.swap 2 3,
    Equiv.swap 0 1*Equiv.swap 1 3*Equiv.swap 3 2,
    Equiv.swap 0 2*Equiv.swap 2 1*Equiv.swap 1 3] : Fin 3 → CsExS4) i

private def csEx05D4Reflection (i : Fin 3) : CsExS4 :=
  (![Equiv.swap 0 2,Equiv.swap 0 3,Equiv.swap 0 1] : Fin 3 → CsExS4) i

theorem complementsEx05IntermediateDihedralGenerators (i : Fin 3) :
    complementsEx05NamedIntermediate (⟨i.val+1,by omega⟩ : Fin 6) =
      Subgroup.closure ({csEx05D4Rotation i,csEx05D4Reflection i} : Set CsExS4) := by
  have inside : ∀ i : Fin 3, csEx05D4Rotation i∈csEx05AmbientList ⟨i.val+1,by omega⟩ ∧
    csEx05D4Reflection i∈csEx05AmbientList ⟨i.val+1,by omega⟩ := by decide
  apply le_antisymm
  · intro g hg
    have hg' := (csExCarrier_mem _ _).mpr hg
    rw [csEx05AmbientCarrier] at hg'
    have names : ∀ i : Fin 3, ∀ g∈csEx05AmbientList (⟨i.val+1,by omega⟩ : Fin 6),
        ∃ j : Fin 4, g=(csEx05D4Rotation i)^j.val ∨ g=(csEx05D4Rotation i)^j.val*csEx05D4Reflection i := by decide
    obtain ⟨j,e|e⟩ := names i g hg'
    · exact e.symm ▸ Subgroup.pow_mem _ (Subgroup.subset_closure (Set.mem_insert _ _)) _
    · exact e.symm ▸ Subgroup.mul_mem _ (Subgroup.pow_mem _ (Subgroup.subset_closure (Set.mem_insert _ _)) _)
        (Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl))
  · apply (Subgroup.closure_le _).mpr
    intro g hg
    have step : g=csEx05D4Rotation i ∨ g=csEx05D4Reflection i := by simpa using hg
    apply (csExCarrier_mem _ _).mp
    rw [csEx05AmbientCarrier]
    rcases step with rfl|rfl
    · exact (inside i).1
    · exact (inside i).2

theorem complementsEx05PointFourIntersectionComplements (K : Subgroup CsExS4)
    (containing : simpleExamplesS4Klein≤K) :
    (simpleExamplesS4Klein.subgroupOf K).IsComplement'
      ((complementsNamedS4Point 3).subgroupOf K) := by
  let : simpleExamplesS4Klein.Normal := (simpleExamplesS4NormalList _).mpr (.inr (.inl rfl))
  have hs : simpleExamplesS4Klein.IsComplement' (complementsNamedS4Point 3) :=
    complementsNamedS4PointIsComplement 3
  have sub := complementRestrictContainingBase simpleExamplesS4Klein (complementsNamedS4Point 3)
    ((csExComplementConditionIff _ _).mpr hs) K containing
  exact (csExComplementConditionIff _ _).mp sub.2

private def csEx05FirstPointComplementCarrier (i : Fin 6) : Finset CsExS4 :=
  (csEx05AmbientList i).filter (fun g => g 3=3)

theorem complementsEx05PointFourIntersections :
    csEx05FirstPointComplementCarrier 1={1,Equiv.swap 0 2} ∧
    csEx05FirstPointComplementCarrier 2={1,Equiv.swap 1 2} ∧
    csEx05FirstPointComplementCarrier 3={1,Equiv.swap 0 1} ∧
    csEx05FirstPointComplementCarrier 4={1,Equiv.swap 0 1*Equiv.swap 1 2,
      (Equiv.swap 0 1*Equiv.swap 1 2)⁻¹} := by decide

private def csEx05OtherTransposition (i : Fin 3) : CsExS4 :=
  (![Equiv.swap 1 3,Equiv.swap 1 2,Equiv.swap 2 3] : Fin 3 → CsExS4) i

theorem complementsEx05D4TwoConjugateGenerators (i : Fin 3) :
    {g ∈ csEx05AmbientList (⟨i.val+1,by omega⟩ : Fin 6) |
      g^2=1 ∧ g∉csEx04KleinSet}={csEx05D4Reflection i,csEx05OtherTransposition i} ∧
    csEx05D4Rotation i*csEx05D4Reflection i*(csEx05D4Rotation i)⁻¹=csEx05OtherTransposition i :=
  (by decide : ∀ i : Fin 3,
    {g ∈ csEx05AmbientList (⟨i.val+1,by omega⟩ : Fin 6) |
      g^2=1 ∧ g∉csEx04KleinSet}={csEx05D4Reflection i,csEx05OtherTransposition i} ∧
    csEx05D4Rotation i*csEx05D4Reflection i*(csEx05D4Rotation i)⁻¹=csEx05OtherTransposition i) i

end ComplementsExercisesIntermediateS4

section ComplementsExercisesIntermediateCounts

open Arche.Lessons.Homomorphisms.SimpleGroups
open Arche.Lessons.Products.InternalSemidirectProducts

private abbrev CsEx05V := simpleExamplesS4Klein
private abbrev CsEx05IntermediateCompl (K : Subgroup CsExS4) :=
  {H : Subgroup K // (CsEx05V.subgroupOf K).IsComplement' H}

private theorem csEx05NormalSize (K : Subgroup CsExS4) (hle : CsEx05V≤K) :
    Nat.card (CsEx05V.subgroupOf K)=4 :=
  (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv).trans internalSemiS4KleinSize

private theorem csEx05VContained (i : Fin 6) : CsEx05V≤complementsEx05NamedIntermediate i :=
  (complementsEx05IntermediateCatalogue _).mpr ⟨i,rfl⟩

private noncomputable def csEx05ComplInvolutions {G : Type*} [Group G] [Finite G]
    (N : Subgroup G) (eq : Nat.card N*2=Nat.card G) :
    {x : G // x^2=1 ∧ x≠1 ∧ x∉N} ≃ {H : Subgroup G // N.IsComplement' H} := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let f (x : {x : G // x^2=1 ∧ x≠1 ∧ x∉N}) : {H : Subgroup G // N.IsComplement' H} :=
    ⟨Subgroup.zpowers x.val,by
      have ord := orderOf_eq_prime x.property.1 x.property.2.1
      apply Subgroup.isComplement'_of_card_mul_and_disjoint
      · rwa [Nat.card_zpowers,ord]
      · apply disjoint_iff_inf_le.mpr
        rintro y ⟨inN,inH⟩
        rcases (complementsOrderTwoMembers ord y).mp inH with rfl|rfl
        · exact Subgroup.one_mem _
        · exact (x.property.2.2 inN).elim⟩
  apply Equiv.ofBijective f
  constructor
  · intro a b h
    apply Subtype.ext
    have eq1 : Subgroup.zpowers a.val=Subgroup.zpowers b.val := congrArg Subtype.val h
    have belongs : a.val∈Subgroup.zpowers b.val := eq1 ▸ Subgroup.mem_zpowers _
    exact ((complementsOrderTwoMembers (orderOf_eq_prime b.property.1 b.property.2.1) a.val).mp belongs).resolve_left
      a.property.2.1
  · intro H
    have size : Nat.card H.val=2 := Nat.eq_of_mul_eq_mul_left Nat.card_pos (H.property.card_mul_card.trans eq.symm)
    obtain ⟨x,ord,name⟩ := complementsOrderTwoGenerator H.val size
    have out : x∉N := by
      intro hx
      have both : x∈N⊓H.val := ⟨hx,name.symm ▸ Subgroup.mem_zpowers x⟩
      rw [disjoint_iff.mp H.property.disjoint,Subgroup.mem_bot] at both
      exact (orderOf_eq_prime_iff.mp ord).2 both
    exact ⟨⟨x,(orderOf_eq_prime_iff.mp ord).1,(orderOf_eq_prime_iff.mp ord).2,out⟩,Subtype.ext name.symm⟩

private def csEx05D4Slot (i : Fin 3) : Fin 6 := ⟨i.val+1,by omega⟩

private theorem csEx05KleinMembership (g : CsExS4) : g∈CsEx05V ↔ g∈csEx04KleinSet := by
  change g∈({1,Equiv.swap 0 1*Equiv.swap 2 3,Equiv.swap 0 2*Equiv.swap 1 3,
    Equiv.swap 0 3*Equiv.swap 1 2} : Finset CsExS4) ↔ _
  revert g
  decide

private noncomputable def csEx05D4ComplLabels (i : Fin 3) :
    CsEx05IntermediateCompl (complementsEx05NamedIntermediate (csEx05D4Slot i)) ≃
      ↥({csEx05D4Reflection i,csEx05OtherTransposition i} : Finset CsExS4) := by
  let K := complementsEx05NamedIntermediate (csEx05D4Slot i)
  have size : Nat.card K=8 := by
    exact (complementsEx05IntermediateOrders (csEx05D4Slot i)).trans
      ((by decide : ∀ i : Fin 3, (![4,8,8,8,12,24] : Fin 6 → ℕ) (csEx05D4Slot i)=8) i)
  let e := csEx05ComplInvolutions (CsEx05V.subgroupOf K)
    (by rw [csEx05NormalSize K (csEx05VContained _),size])
  refine e.symm.trans ?_
  have memb (g : CsExS4) :
      g∈({csEx05D4Reflection i,csEx05OtherTransposition i} : Finset CsExS4) ↔
        g∈K ∧ g^2=1 ∧ g∉CsEx05V := by
    rw [← (complementsEx05D4TwoConjugateGenerators i).1,Finset.mem_filter,← csEx05AmbientCarrier,
      csExCarrier_mem,csEx05KleinMembership]
    rfl
  let f (x : {x : K // x^2=1 ∧ x≠1 ∧ x∉CsEx05V.subgroupOf K}) :
      ↥({csEx05D4Reflection i,csEx05OtherTransposition i} : Finset CsExS4) :=
    ⟨x.val,(memb x.val).mpr ⟨x.val.property,congrArg Subtype.val x.property.1,x.property.2.2⟩⟩
  let inv (g : ↥({csEx05D4Reflection i,csEx05OtherTransposition i} : Finset CsExS4)) :
      {x : K // x^2=1 ∧ x≠1 ∧ x∉CsEx05V.subgroupOf K} := by
    have props := (memb g.val).mp g.property
    refine ⟨⟨g.val,props.1⟩,Subtype.ext props.2.1,fun e => props.2.2 ?_,props.2.2⟩
    rw [show g.val=1 from congrArg Subtype.val e]
    exact CsEx05V.one_mem
  exact { toFun := f, invFun := inv,
          left_inv := fun _ => Subtype.ext (Subtype.ext rfl),right_inv := fun _ => Subtype.ext rfl }

theorem complementsEx05OrderEightExactlyTwo (i : Fin 3) :
    Nat.card (CsEx05IntermediateCompl (complementsEx05NamedIntermediate (csEx05D4Slot i)))=2 := by
  rw [Nat.card_congr (csEx05D4ComplLabels i),Nat.card_eq_finsetCard]
  exact (by decide : ∀ i : Fin 3,
    ({csEx05D4Reflection i,csEx05OtherTransposition i} : Finset CsExS4).card=2) i

private theorem csEx05IntermediateAtZero : complementsEx05NamedIntermediate 0=CsEx05V := by
  apply (Subgroup.eq_of_le_of_card_ge (csEx05VContained 0) ?_).symm
  rw [internalSemiS4KleinSize,complementsEx05IntermediateOrders]
  decide

private theorem csEx05IntermediateAtFour : complementsEx05NamedIntermediate 4=alternatingGroup (Fin 4) := by
  ext g
  change complementsEx04PairingsAction g∈csEx05S3List 4 ↔ Equiv.Perm.sign g=1
  revert g
  decide

private theorem csEx05IntermediateAtFive : complementsEx05NamedIntermediate 5=⊤ := by
  ext g
  change complementsEx04PairingsAction g∈csEx05S3List 5 ↔ True
  simp [csEx05S3List]

private theorem csEx05RestrictKleinA4 :
    CsEx05V.subgroupOf (alternatingGroup (Fin 4))=Arche.Lessons.Homomorphisms.CharacteristicSubgroups.characteristicA4Klein := by
  have le : CsEx05V≤alternatingGroup (Fin 4) := by
    intro g hg
    apply Equiv.Perm.mem_alternatingGroup.mpr
    exact (by decide : ∀ g∈csEx04KleinSet, Equiv.Perm.sign g=1) g ((csEx05KleinMembership _).mp hg)
  let N := CsEx05V.subgroupOf (alternatingGroup (Fin 4))
  let : CsEx05V.Normal := (simpleExamplesS4NormalList _).mpr (.inr (.inl rfl))
  have normal : N.Normal := inferInstance
  have card : Nat.card N=4 := csEx05NormalSize _ le
  have cases :=
    (Arche.Lessons.Homomorphisms.CharacteristicSubgroups.characteristicA4Types N).1.mp normal
  rcases cases with bot|named|top
  · rw [bot,Subgroup.card_bot] at card
    omega
  · exact named
  · rw [top,Subgroup.card_top,csEx01A4Card] at card
    omega

private noncomputable def csEx05ComplementsOfTop :
    CsEx05IntermediateCompl (⊤ : Subgroup CsExS4) ≃ {H : Subgroup CsExS4 // CsEx05V.IsComplement' H} := by
  let e : (⊤ : Subgroup CsExS4) ≃* CsExS4 := Subgroup.topEquiv
  let f := e.mapSubgroup
  have v : f (CsEx05V.subgroupOf (⊤ : Subgroup CsExS4))=CsEx05V := by
    ext x
    exact ⟨fun ⟨y,h,eq⟩ => eq ▸ h,fun h => ⟨⟨x,Subgroup.mem_top x⟩,h,rfl⟩⟩
  apply Equiv.subtypeEquiv f.toEquiv
  intro H
  change (CsEx05V.subgroupOf (⊤ : Subgroup CsExS4)).IsComplement' H ↔ CsEx05V.IsComplement' (f H)
  let J := CsEx05V.subgroupOf (⊤ : Subgroup CsExS4)
  change J.IsComplement' H ↔ CsEx05V.IsComplement' (f H)
  have cards (L : Subgroup (⊤ : Subgroup CsExS4)) : Nat.card (f L)=Nat.card L :=
    (Nat.card_congr (e.subgroupMap L).toEquiv).symm
  have cardJ : Nat.card CsEx05V = Nat.card J := v ▸ cards J
  have disj : Disjoint J H ↔ Disjoint CsEx05V (f H) := by
    calc
      Disjoint J H ↔ Disjoint (f J) (f H) := by
        rw [disjoint_iff,disjoint_iff,← f.map_inf,← f.map_bot]
        exact ⟨congrArg f,fun h => f.injective h⟩
      _ ↔ Disjoint CsEx05V (f H) := by rw [v]
  rw [Subgroup.isComplement'_iff_card_mul_and_disjoint,Subgroup.isComplement'_iff_card_mul_and_disjoint,
    cardJ,cards,← Nat.card_congr e.toEquiv,disj]

theorem complementsEx05ExactCounts :
    (Nat.card (CsEx05IntermediateCompl (complementsEx05NamedIntermediate 0))=1) ∧
    (∀ i : Fin 3, Nat.card (CsEx05IntermediateCompl (complementsEx05NamedIntermediate (csEx05D4Slot i)))=2) ∧
    (Nat.card (CsEx05IntermediateCompl (complementsEx05NamedIntermediate 4))=4) ∧
    Nat.card (CsEx05IntermediateCompl (complementsEx05NamedIntermediate 5))=4 := by
  refine ⟨?_,complementsEx05OrderEightExactlyTwo,?_,?_⟩
  · rw [csEx05IntermediateAtZero]
    change Nat.card {H : Subgroup CsEx05V // (CsEx05V.subgroupOf CsEx05V).IsComplement' H}=1
    rw [Subgroup.subgroupOf_self]
    exact (Nat.card_congr (Equiv.subtypeEquivRight
      (fun H : Subgroup CsEx05V => Subgroup.isComplement'_top_left))).trans
      (Nat.card_eq_one_iff_unique.mpr ⟨⟨fun x y => Subtype.ext (x.property.trans y.property.symm)⟩,⟨⟨⊥,rfl⟩⟩⟩)
  · rw [csEx05IntermediateAtFour]
    change Nat.card {H : Subgroup CsExA4 // (CsEx05V.subgroupOf (alternatingGroup (Fin 4))).IsComplement' H}=4
    rw [csEx05RestrictKleinA4]
    exact internalSemidirectEx05A4FourComplements
  · rw [csEx05IntermediateAtFive]
    exact (Nat.card_congr csEx05ComplementsOfTop).trans internalSemidirectEx05S4ComplementCounts.1

end ComplementsExercisesIntermediateCounts

end

section

section ComplementsExercisesMinimalGroups

open scoped Pointwise
open Arche.Lessons.Products.SemidirectProducts

private def csEx09Conjugates {G : Type*} [Group G] (H : Subgroup G) :=
  {K : Subgroup G // ∃ g : G, subgroupConjugate H g=K}

private theorem csEx09ConjugatesCard {G : Type*} [Group G] (H : Subgroup G) :
    Nat.card (csEx09Conjugates H)=(Subgroup.normalizer (H : Set G)).index := by
  let : MulAction G (Subgroup G) :=
    { smul := fun g K => subgroupConjugate K g
      one_smul := fun K => by
        ext x
        constructor
        · rintro ⟨y,hy,rfl⟩
          simpa using hy
        · intro hx
          exact ⟨x,hx,by simp⟩
      mul_smul := fun g h K => subgroupConjugateComposite K g h }
  have stabilizer : MulAction.stabilizer G H=Subgroup.normalizer (H : Set G) := by
    ext g
    change subgroupConjugate H g=H ↔ g ∈ Subgroup.normalizer (H : Set G)
    exact (Subgroup.mem_normalizer_iff_map_conj_eq).symm
  exact (Nat.card_congr (MulAction.orbitEquivQuotientStabilizer G H)).trans (congrArg Subgroup.index stabilizer)

private theorem csEx09PrimeSquareComm {G : Type*} [Group G] [Finite G] (p : ℕ)
    (prime : Nat.Prime p) (h : Nat.card G=p^2) : IsMulCommutative G := by
  let : Fact p.Prime := ⟨prime⟩
  exact IsPGroup.isMulCommutative_of_card_eq_prime_sq (p:=p) h

private theorem csEx09CardAtMostFiveComm {G : Type*} [Group G] [Finite G] (small : Nat.card G≤5) :
    IsMulCommutative G := by
  have pos : 0<Nat.card G := Nat.card_pos
  have help (p : ℕ) (prime : p.Prime) (card : Nat.card G=p) : IsMulCommutative G := by
    let : Fact p.Prime := ⟨prime⟩
    let : IsCyclic G := isCyclic_of_prime_card card
    infer_instance
  interval_cases h : Nat.card G
  · have := (Nat.card_eq_one_iff_unique.mp h).1
    exact ⟨⟨fun _ _ => Subsingleton.elim _ _⟩⟩
  · exact help 2 Nat.prime_two rfl
  · exact help 3 Nat.prime_three rfl
  · exact csEx09PrimeSquareComm 2 Nat.prime_two h
  · exact help 5 (by decide) rfl

private theorem csEx09NonNormalSmallClassCard {G : Type*} [Group G] [Finite G]
    (small : Nat.card G<12) (N H : Subgroup G) [N.Normal]
    (comp : N.IsComplement' H) (notComm : ¬ IsMulCommutative G) (ni : N≠⊥) (nt : N≠⊤) :
    Nat.card (csEx09Conjugates H) = if Nat.card N=4 then 2 else Nat.card N := by
  let M := Subgroup.normalizer (H : Set G)
  have hi : H≠⊥ := by
    intro e
    exact nt (Subgroup.isComplement'_bot_right.mp (e ▸ comp))
  have ln : 2≤Nat.card N := Nat.succ_le_iff.mpr (lt_of_le_of_ne (Nat.succ_le_iff.mpr Nat.card_pos)
    (fun e => ni (Subgroup.card_eq_one.mp e.symm)))
  have lh : 2≤Nat.card H := Nat.succ_le_iff.mpr (lt_of_le_of_ne (Nat.succ_le_iff.mpr Nat.card_pos)
    (fun e => hi (Subgroup.card_eq_one.mp e.symm)))
  have card := comp.card_mul_card
  have nsmall : Nat.card N≤5 := by
    have d := Nat.mul_le_mul_left (Nat.card N) lh
    omega
  have hsmall : Nat.card H≤5 := by
    have d := Nat.mul_le_mul_right (Nat.card H) ln
    omega
  have nonnormal : ¬ H.Normal := by
    intro normal
    let := normal
    exact notComm ⟨⟨csEx03AmbientCommutesFromNormalComplements N H comp
      (csEx09CardAtMostFiveComm nsmall).is_comm.comm (csEx09CardAtMostFiveComm hsmall).is_comm.comm⟩⟩
  have ht : M≠⊤ := fun e => nonnormal (Subgroup.normalizer_eq_top_iff.mp e)
  have mlo : 1<M.index := lt_of_le_of_ne (Nat.succ_le_iff.mpr Subgroup.index_pos)
    (fun e => ht (Subgroup.index_eq_one.mp e.symm))
  have di : M.index∣Nat.card N := comp.index_eq_card ▸ Subgroup.index_dvd_of_le (Subgroup.le_normalizer (H:=H))
  rw [csEx09ConjugatesCard]
  have result : M.index = if Nat.card N=4 then 2 else Nat.card N := by
    by_cases four : Nat.card N=4
    · rw [ite_eq_left four]
      have htwo : Nat.card H=2 := by rw [four] at card; omega
      have card8 : Nat.card G=8 := by rw [four,htwo] at card; omega
      let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have pgroup : IsPGroup 2 G := IsPGroup.iff_card.mpr ⟨3,card8⟩
      let : Group.IsNilpotent G := pgroup.isNilpotent
      have strict : H < M := Group.normalizerCondition_of_isNilpotent H
        (lt_top_iff_ne_top.mpr (fun e => nonnormal (e.symm ▸ (inferInstance : (⊤ : Subgroup G).Normal))))
      have subIndex := Subgroup.relIndex_mul_index strict.le
      rw [comp.index_eq_card,four] at subIndex
      have sublo : 2≤H.relIndex M := by
        have pos : 0<H.relIndex M := by
          change 0<Nat.card (M ⧸ H.subgroupOf M)
          exact Nat.card_pos
        exact Nat.succ_le_iff.mpr (lt_of_le_of_ne (Nat.succ_le_iff.mpr pos)
          (fun e => strict.ne (le_antisymm strict.le (Subgroup.relIndex_eq_one.mp e.symm))))
      have mhi := Nat.mul_le_mul_right M.index sublo
      omega
    · rw [ite_eq_right four]
      have choices : Nat.card N=2 ∨ Nat.card N=3 ∨ Nat.card N=5 := by omega
      have prime : Nat.Prime (Nat.card N) := by rcases choices with h|h|h <;> rw [h] <;> decide
      exact ((Nat.dvd_prime prime).mp di).resolve_left (by omega)
  exact result

theorem complementsEx09SmallerGroupsEqualConjugacyClassSizes {G : Type*} [Group G] [Finite G]
    (small : Nat.card G<12) (N H K : Subgroup G) [N.Normal]
    (hH : N.IsComplement' H) (hK : N.IsComplement' K) :
    Nat.card (csEx09Conjugates H)=Nat.card (csEx09Conjugates K) := by
  by_cases comm : IsMulCommutative G
  · rw [csEx09ConjugatesCard,csEx09ConjugatesCard]
    let := comm
    have eq (J : Subgroup G) : Subgroup.normalizer (J : Set G)=⊤ := by
      apply Subgroup.normalizer_eq_top_iff.mpr
      refine ⟨fun x hx g => ?_⟩
      rw [comm.is_comm.comm g x,mul_assoc,mul_inv_cancel,mul_one]
      exact hx
    rw [eq,eq]
  · by_cases bot : N=⊥
    · rw [bot,Subgroup.isComplement'_bot_left] at hH hK
      rw [hH,hK]
    by_cases top : N=⊤
    · rw [top,Subgroup.isComplement'_top_left] at hH hK
      rw [hH,hK]
    exact (csEx09NonNormalSmallClassCard small N H hH comm bot top).trans
      (csEx09NonNormalSmallClassCard small N K hK comm bot top).symm

theorem complementsEx09EqualFactorsMinimum {G : Type*} [Group G] [Finite G]
    (N H : Subgroup G) (comp : N.IsComplement' H) (iso : Nonempty (H ≃* N)) (hn : ¬ H.Normal) :
    16≤Nat.card G := by
  obtain ⟨e⟩ := iso
  have mult := comp.card_mul_card
  rw [Nat.card_congr e.toEquiv] at mult
  by_contra! less
  have small : Nat.card N≤3 := by
    by_contra! big
    have h := Nat.mul_le_mul big big
    omega
  have ambient : Nat.card G≤9 := by
    have h := Nat.mul_le_mul small small
    omega
  have comm : IsMulCommutative G := by
    have pos : 0<Nat.card N := Nat.card_pos
    interval_cases h : Nat.card N
    · exact csEx09CardAtMostFiveComm (by omega)
    · apply csEx09PrimeSquareComm 2 Nat.prime_two
      exact mult.symm
    · apply csEx09PrimeSquareComm 3 Nat.prime_three
      exact mult.symm
  apply hn
  refine ⟨fun x hx g => ?_⟩
  rw [comm.is_comm.comm g x,mul_assoc,mul_inv_cancel,mul_one]
  exact hx

end ComplementsExercisesMinimalGroups

section ComplementsExercisesMinimalWitnesses

open Arche.Lessons.Products.SemidirectProducts

private def csEx09D6N : Subgroup CsExD6 := csExSubgroupOfFinset csExD6Even (by decide)
private def csEx09D6H : Subgroup CsExD6 := csExSubgroupOfFinset csExD6z (by decide)
private def csEx09D6K : Subgroup CsExD6 := csExSubgroupOfFinset (csExD6Reflection 1) (by decide)

private theorem csEx09D6NLabel : csExCarrier csEx09D6N=csExD6Normal 3 :=
  csExCarrier_ofFinset _ _

private theorem csEx09D6HLabel : csExCarrier csEx09D6H=csExD6z :=
  csExCarrier_ofFinset _ _

private theorem csEx09D6KLabel : csExCarrier csEx09D6K=csExD6Reflection 1 :=
  csExCarrier_ofFinset _ _

private theorem csEx09D6OrbitByCarrier (H : Subgroup CsExD6) :
    Nat.card (csEx09Conjugates H) =
      (Finset.univ.image (fun g : CsExD6 => csExConjugateCarrier g (csExCarrier H))).card := by
  classical
  let L := Finset.univ.image (fun g : CsExD6 => csExConjugateCarrier g (csExCarrier H))
  let f (K : csEx09Conjugates H) : L := ⟨csExCarrier K.val,by
    obtain ⟨g,hg⟩ := K.property
    exact Finset.mem_image.mpr ⟨g,Finset.mem_univ _,(csExCarrier_conjugate _ _).symm.trans (congrArg csExCarrier hg)⟩⟩
  have inj : Function.Injective f := by
    intro a b eq
    apply Subtype.ext
    apply SetLike.coe_injective
    have e := congrArg (fun x : L => (x.val : Set CsExD6)) eq
    simpa only [f,csExCarrier_coe] using e
  have surj : Function.Surjective f := by
    intro A
    obtain ⟨g,_,eq⟩ := Finset.mem_image.mp A.property
    exact ⟨⟨subgroupConjugate H g,g,rfl⟩,Subtype.ext ((csExCarrier_conjugate g H).trans eq)⟩
  exact (Nat.card_congr (Equiv.ofBijective f ⟨inj,surj⟩)).trans (Nat.card_eq_finsetCard L)

theorem complementsEx09D6TwoUnequalClasses :
    csEx09D6N.Normal ∧ csEx09D6N.IsComplement' csEx09D6H ∧ csEx09D6N.IsComplement' csEx09D6K ∧
    Nat.card (csEx09Conjugates csEx09D6H)=1 ∧ Nat.card (csEx09Conjugates csEx09D6K)=3 ∧
    ∀ L : Subgroup CsExD6, csEx09D6N.IsComplement' L →
      (∃ g : CsExD6, subgroupConjugate csEx09D6H g=L) ∨ (∃ g : CsExD6, subgroupConjugate csEx09D6K g=L) := by
  have normal : csEx09D6N.Normal := by
    apply (csExCarrier_normal _).mpr
    rw [csEx09D6NLabel]
    decide
  have namedH : csExCarrier csEx09D6H∈csExD6Lists 3 := by rw [csEx09D6HLabel]; decide
  have namedK : csExCarrier csEx09D6K∈csExD6Lists 3 := by rw [csEx09D6KLabel]; decide
  refine ⟨normal,(complementsEx02DihedralExactComplementLists 3 _ _ csEx09D6NLabel).mpr namedH,
    (complementsEx02DihedralExactComplementLists 3 _ _ csEx09D6NLabel).mpr namedK,?_,?_,?_⟩
  · rw [csEx09D6OrbitByCarrier,csEx09D6HLabel]
    decide
  · rw [csEx09D6OrbitByCarrier,csEx09D6KLabel]
    decide
  · intro L comp
    have names := (complementsEx02DihedralExactComplementLists 3 _ _ csEx09D6NLabel).mp comp
    by_cases h : csExCarrier L=csExD6z
    · left
      exact ⟨1,by
        apply SetLike.coe_injective
        have eq := (csExCarrier_conjugate 1 csEx09D6H).trans (by rw [csEx09D6HLabel,h]; decide :
          csExConjugateCarrier 1 (csExCarrier csEx09D6H)=csExCarrier L)
        simpa only [csExCarrier_coe] using congrArg (fun S : Finset CsExD6 => (S : Set CsExD6)) eq⟩
    · right
      apply (complementsEx02DihedralExactConjugacyClasses 3 _ _ namedK names).mpr
      rw [csEx09D6KLabel]
      exact (by decide : ∀ A : csExD6Lists 3, A.val≠csExD6z →
        ∃ U∈csExD6ClassLists 3, csExD6Reflection 1∈U ∧ A.val∈U) ⟨_,names⟩ h

private def csEx09FourFourAction :=
  cyclicTwistAction 4 (-1 : (ZMod 4)ˣ) (by decide)

private abbrev CsEx09FourFour := Multiplicative (ZMod 4) ⋊[csEx09FourFourAction] Multiplicative (ZMod 4)
private abbrev csEx09FourFourBase := (SemidirectProduct.inl : Multiplicative (ZMod 4) →* CsEx09FourFour).range
private abbrev csEx09FourFourActing := (SemidirectProduct.inr : Multiplicative (ZMod 4) →* CsEx09FourFour).range

theorem complementsEx09EqualFactorsOrderSixteenWitness :
    Nat.card CsEx09FourFour=16 ∧ csEx09FourFourBase.Normal ∧
    csEx09FourFourBase.IsComplement' csEx09FourFourActing ∧
    Nonempty (csEx09FourFourActing ≃* csEx09FourFourBase) ∧ ¬csEx09FourFourActing.Normal := by
  let : csEx09FourFourBase.Normal := semidirectBaseNormal csEx09FourFourAction
  have card : Nat.card (Multiplicative (ZMod 4))=4 := by
    change Nat.card (ZMod 4)=4
    rw [Nat.card_eq_fintype_card,ZMod.card]
  let α : Multiplicative (ZMod 4) ≃* csEx09FourFourBase :=
    MonoidHom.ofInjective SemidirectProduct.inl_injective
  let β : Multiplicative (ZMod 4) ≃* csEx09FourFourActing :=
    MonoidHom.ofInjective SemidirectProduct.inr_injective
  refine ⟨by rw [SemidirectProduct.card,card],inferInstance,?_,⟨β.symm.trans α⟩,?_⟩
  · apply (csExComplementConditionIff _ _).mp
    constructor
    · intro x
      exact ⟨⟨SemidirectProduct.inl x.left,⟨x.left,rfl⟩⟩,⟨SemidirectProduct.inr x.right,⟨x.right,rfl⟩⟩,
        SemidirectProduct.inl_left_mul_inr_right x⟩
    · apply bot_unique
      rintro x ⟨h,k⟩
      exact Subgroup.mem_bot.mpr (SemidirectProduct.ext ((semidirectMemComplement _ _).mp k)
        ((semidirectMemBase _ _).mp h))
  · intro normal
    have trivial := semidirectNormalImpliesTrivialByConjugation csEx09FourFourAction normal
    have eq := trivial (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1)
    exact (by decide : csEx09FourFourAction (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) ≠
      Multiplicative.ofAdd 1) eq

end ComplementsExercisesMinimalWitnesses

end

section

section IntegerUpperUnitriangular

structure ComplementEx11IntegerMatrix where
  a : ℤ
  b : ℤ
  c : ℤ

namespace ComplementEx11IntegerMatrix

@[ext] theorem ext {x y : ComplementEx11IntegerMatrix}
    (a : x.a=y.a) (b : x.b=y.b) (c : x.c=y.c) : x=y := by
  cases x
  cases y
  simp_all

instance : Group ComplementEx11IntegerMatrix where
  one := ⟨0,0,0⟩
  mul x y := ⟨x.a+y.a,x.b+y.b,x.c+y.c+x.a*y.b⟩
  inv x := ⟨-x.a,-x.b,-x.c+x.a*x.b⟩
  mul_assoc x y z := by
    refine ext ?_ ?_ ?_
    · change (x.a+y.a)+z.a=x.a+(y.a+z.a)
      ring
    · change (x.b+y.b)+z.b=x.b+(y.b+z.b)
      ring
    · change x.c+y.c+x.a*y.b+z.c+(x.a+y.a)*z.b=x.c+(y.c+z.c+y.a*z.b)+x.a*(y.b+z.b)
      ring
  one_mul x := by
    exact ext (zero_add _) (zero_add _) (by change 0+x.c+0*x.b=x.c; ring)
  mul_one x := by
    exact ext (add_zero _) (add_zero _) (by change x.c+0+x.a*0=x.c; ring)
  inv_mul_cancel x := by
    exact ext (neg_add_cancel _) (neg_add_cancel _) (by change -x.c+x.a*x.b+x.c+(-x.a)*x.b=0; ring)

open Matrix

def entries (x : ComplementEx11IntegerMatrix) : Matrix (Fin 3) (Fin 3) ℤ :=
  !![1,x.a,x.c;0,1,x.b;0,0,1]

theorem entriesInjective : Function.Injective entries := fun _ _ e =>
  ComplementEx11IntegerMatrix.ext (congrArg (· 0 1) e) (congrArg (· 1 2) e) (congrArg (· 0 2) e)

theorem entriesMultiply (x y : ComplementEx11IntegerMatrix) :
    entries (x*y)=entries x*entries y := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [entries,Matrix.mul_apply,Fin.sum_univ_three]
  · change x.a+y.a=y.a+x.a
    ring
  · change x.c+y.c+x.a*y.b=y.c+x.a*y.b+x.c
    ring
  · change x.b+y.b=y.b+x.b
    ring

def basisProjection : ComplementEx11IntegerMatrix →* Multiplicative (ℤ × ℤ) where
  toFun x := Multiplicative.ofAdd (x.a,x.b)
  map_one' := rfl
  map_mul' _ _ := rfl

theorem basisProjectionOnto : Function.Surjective basisProjection :=
  fun x => ⟨⟨x.toAdd.1,x.toAdd.2,0⟩,rfl⟩

theorem basisProjectionKernel (x : ComplementEx11IntegerMatrix) :
    x∈basisProjection.ker ↔ x.a=0 ∧ x.b=0 := by
  change (x.a,x.b)=((0,0) : ℤ × ℤ) ↔ _
  simp

noncomputable def quotientIsIntegerPlane :
    (ComplementEx11IntegerMatrix ⧸ basisProjection.ker) ≃* Multiplicative (ℤ × ℤ) :=
  QuotientGroup.quotientKerEquivOfSurjective basisProjection basisProjectionOnto

theorem basisLiftsMultiply (c z : ℤ) :
    (⟨1,0,c⟩ : ComplementEx11IntegerMatrix)*⟨0,1,z⟩=⟨1,1,c+z+1⟩ ∧
    (⟨0,1,z⟩ : ComplementEx11IntegerMatrix)*⟨1,0,c⟩=⟨1,1,c+z⟩ := by
  constructor
  · rfl
  · apply ComplementEx11IntegerMatrix.ext
    · rfl
    · rfl
    · change z+c+0*0=c+z
      ring

theorem basisLiftsCommutator (c z : ℤ) :
    let x : ComplementEx11IntegerMatrix := ⟨1,0,c⟩
    let y : ComplementEx11IntegerMatrix := ⟨0,1,z⟩
    x*y*x⁻¹*y⁻¹=⟨0,0,1⟩ := by
  dsimp only
  apply ComplementEx11IntegerMatrix.ext
  · change ((1+0)+(-1))+(-0)=0
    rfl
  · rfl
  · change (c+z+1*1)+(-c+1*0)+(1+0)*(-0)+(-z+0*1)+((1+0)+(-1))*(-1)=1
    ring

theorem noComplementOfProjectionKernel (H : Subgroup ComplementEx11IntegerMatrix) :
    ¬ complementCondition basisProjection.ker H := by
  intro comp
  let e := (complementIsoByTransversal basisProjection.ker H comp).trans quotientIsIntegerPlane
  have formula (h : H) : e h=basisProjection h := rfl
  let x := e.symm (Multiplicative.ofAdd (1,0))
  let y := e.symm (Multiplicative.ofAdd (0,1))
  have hx : basisProjection x=Multiplicative.ofAdd (1,0) := (formula x).symm.trans (e.apply_symm_apply _)
  have hy : basisProjection y=Multiplicative.ofAdd (0,1) := (formula y).symm.trans (e.apply_symm_apply _)
  have xCoords : (x : ComplementEx11IntegerMatrix)=⟨1,0,(x : ComplementEx11IntegerMatrix).c⟩ :=
    ComplementEx11IntegerMatrix.ext (congrArg (fun w : Multiplicative (ℤ × ℤ) => w.toAdd.1) hx)
      (congrArg (fun w : Multiplicative (ℤ × ℤ) => w.toAdd.2) hx) rfl
  have yCoords : (y : ComplementEx11IntegerMatrix)=⟨0,1,(y : ComplementEx11IntegerMatrix).c⟩ :=
    ComplementEx11IntegerMatrix.ext (congrArg (fun w : Multiplicative (ℤ × ℤ) => w.toAdd.1) hy)
      (congrArg (fun w : Multiplicative (ℤ × ℤ) => w.toAdd.2) hy) rfl
  have commute : x*y=y*x := e.injective (by rw [map_mul,map_mul,mul_comm])
  have eq := congrArg Subtype.val commute
  change (x : ComplementEx11IntegerMatrix)*y=(y : ComplementEx11IntegerMatrix)*x at eq
  have rewritten := ((congrArg₂ (· * ·) xCoords yCoords).symm.trans eq).trans (congrArg₂ (· * ·) yCoords xCoords)
  have calculations := basisLiftsMultiply (x : ComplementEx11IntegerMatrix).c (y : ComplementEx11IntegerMatrix).c
  have contradiction := congrArg ComplementEx11IntegerMatrix.c (calculations.1.symm.trans (rewritten.trans calculations.2))
  change (x : ComplementEx11IntegerMatrix).c+(y : ComplementEx11IntegerMatrix).c+1 =
    (x : ComplementEx11IntegerMatrix).c+(y : ComplementEx11IntegerMatrix).c at contradiction
  omega

end ComplementEx11IntegerMatrix
end IntegerUpperUnitriangular

end

section

open Arche.Lessons.Products.InternalSemidirectProducts

section ComplementOrbits

open scoped Pointwise

variable {G : Type*} [Group G] (N H : Subgroup G) [N.Normal]

private local instance : MulAction N (Subgroup G) :=
  MulAction.compHom _ ((MulAut.conj : G →* MulAut G).comp N.subtype)

def exercise12CentralizerInNormal : Subgroup N :=
  (Subgroup.centralizer (H : Set G)).comap N.subtype

theorem exercise12StabilizerByCommutator (comp : complementCondition N H) :
    MulAction.stabilizer N H=exercise12CentralizerInNormal N H := by
  ext n
  change subgroupConjugate H (n : G)=H ↔ (n : G)∈Subgroup.centralizer (H : Set G)
  rw [Subgroup.mem_centralizer_iff]
  constructor
  · intro hn h hh
    have inH : (n : G)*h*(n : G)⁻¹∈H := hn ▸ Subgroup.mem_map.mpr ⟨h,hh,rfl⟩
    have commutatorH : (n : G)*h*(n : G)⁻¹*h⁻¹∈H := H.mul_mem inH (H.inv_mem hh)
    have commutatorN : (n : G)*h*(n : G)⁻¹*h⁻¹∈N := by
      rw [mul_assoc (n : G) h (n : G)⁻¹,mul_assoc]
      exact N.mul_mem n.property ((inferInstance : N.Normal).conj_mem _ (N.inv_mem n.property) h)
    have both : (n : G)*h*(n : G)⁻¹*h⁻¹∈N ⊓ H := ⟨commutatorN,commutatorH⟩
    rw [comp.2] at both
    have e := Subgroup.mem_bot.mp both
    have ne := congrArg (fun x : G => x*h*(n : G)) e
    simpa [mul_assoc] using ne.symm
  · intro hn
    ext x
    constructor
    · rintro ⟨h,hh,rfl⟩
      change (n : G)*h*(n : G)⁻¹∈H
      rwa [← hn h hh,mul_inv_cancel_right]
    · intro hx
      refine ⟨x,hx,?_⟩
      change (n : G)*x*(n : G)⁻¹=x
      rw [← hn x hx,mul_inv_cancel_right]

omit [N.Normal] in
theorem exercise12FixedByConjugation (n : N) :
    n∈exercise12CentralizerInNormal N H ↔ ∀ h : H, (h : G)*(n : G)*(h : G)⁻¹=n := by
  change (n : G)∈Subgroup.centralizer (H : Set G) ↔ _
  rw [Subgroup.mem_centralizer_iff]
  exact ⟨fun h x => by rw [h x x.property,mul_inv_cancel_right],
    fun h x hx => by
      have e := congrArg (· * x) (h ⟨x,hx⟩)
      simpa only [inv_mul_cancel_right] using e⟩

theorem exercise12CountConjugates (comp : complementCondition N H) [Finite N] :
    let S := {K : Subgroup G // ∃ g : G, subgroupConjugate H g=K}
    let fixed := {n : N // ∀ h : H, (h : G)*(n : G)*(h : G)⁻¹=n}
    Nat.card S=(exercise12CentralizerInNormal N H).index ∧ Nat.card S=Nat.card N / Nat.card fixed := by
  dsimp only
  have orbit : {K : Subgroup G | ∃ g : G, subgroupConjugate H g=K}=MulAction.orbit N H := by
    ext K
    exact complementsConjugateIffByNormal N comp
  have count : Nat.card {K : Subgroup G // ∃ g : G, subgroupConjugate H g=K} =
      (exercise12CentralizerInNormal N H).index := by
    change Nat.card ↥{K : Subgroup G | ∃ g : G, subgroupConjugate H g=K}=_
    rw [orbit,Nat.card_coe_set_eq]
    rw [← MulAction.index_stabilizer,exercise12StabilizerByCommutator N H comp]
  refine ⟨count,?_⟩
  let e : exercise12CentralizerInNormal N H ≃ {n : N // ∀ h : H, (h : G)*(n : G)*(h : G)⁻¹=n} :=
    Equiv.subtypeEquivProp (funext fun n => propext (exercise12FixedByConjugation N H n))
  rw [count,← Nat.card_congr e,Subgroup.index_eq_card_div]

end ComplementOrbits

section MissingGraphStep

variable {G : Type*} [Group G] (N H : Subgroup G) [N.Normal]

def exercise17GraphInAmbient (d : H → N) : Set G :=
  Set.range fun h : H => (d h : G)*(h : G)

theorem exercise17MissingGraphMembership (meet : N ⊓ H=⊥) (d : H → N) (h k : H) :
    (((d h*internalConjugationAction N H h (d k) : N) : G)*((h*k : H) : G)∈
      exercise17GraphInAmbient N H d) ↔ d (h*k)=d h*internalConjugationAction N H h (d k) := by
  constructor
  · rintro ⟨l,e⟩
    have equal : (d l,l)=(d h*internalConjugationAction N H h (d k),h*k) :=
      internalPairProductInjective N H meet e
    have right : l=h*k := congrArg Prod.snd equal
    have left : d l=d h*internalConjugationAction N H h (d k) := congrArg Prod.fst equal
    rwa [right] at left
  · intro e
    exact ⟨h*k,congrArg (fun n : N => (n : G)*((h*k : H) : G)) e⟩

theorem exercise17AmbientGraphClosedIff (meet : N ⊓ H=⊥) (d : H → N) :
    (∀ x∈exercise17GraphInAmbient N H d, ∀ y∈exercise17GraphInAmbient N H d,
      x*y∈exercise17GraphInAmbient N H d) ↔
      ∀ h k, d (h*k)=d h*internalConjugationAction N H h (d k) := by
  have regroup (h k : H) :
      ((d h : G)*(h : G))*((d k : G)*(k : G)) =
        ((d h*internalConjugationAction N H h (d k) : N) : G)*((h*k : H) : G) := by
    change ((d h : G)*(h : G))*((d k : G)*(k : G)) =
      (d h : G)*((h : G)*(d k : G)*(h : G)⁻¹)*((h : G)*(k : G))
    group
  constructor
  · intro closed h k
    apply (exercise17MissingGraphMembership N H meet d h k).mp
    rw [← regroup]
    exact closed _ ⟨h,rfl⟩ _ ⟨k,rfl⟩
  · rintro cross _ ⟨h,rfl⟩ _ ⟨k,rfl⟩
    rw [regroup]
    exact (exercise17MissingGraphMembership N H meet d h k).mpr (cross h k)

end MissingGraphStep

end

section

section BasisComplements

open Submodule Set Module
open scoped Pointwise

universe u v

private theorem exercise13ExtendBasis {F : Type u} {E : Type v} [Field F] [AddCommGroup E] [Module F E]
    (L : Submodule F E) :
    ∃ B : Basis (Basis.ofVectorSpaceIndex F L) F L,
      ∃ (I : Type v) (C : Basis I F E) (selected : Set I),
        Set.range (L.subtype ∘ B) = C '' selected ∧
        ∃ K : Submodule F E, K=Submodule.span F (C '' selectedᶜ) ∧ IsCompl L K := by
  let B := Basis.ofVectorSpace F L
  let v : Basis.ofVectorSpaceIndex F L → E := L.subtype ∘ B
  have vIndependent : LinearIndependent F v := B.linearIndependent.map' L.subtype L.ker_subtype
  let S := Set.range v
  have sIndependent : LinearIndepOn F id S := vIndependent.linearIndepOn_id
  let I := sIndependent.extend (Set.subset_univ S)
  let C := Basis.extend sIndependent
  let selected := Set.preimage (fun i : ↥I => i.val) S
  have rangeEq : S=C '' selected := by
    ext x
    constructor
    · intro hx
      exact ⟨⟨x,sIndependent.subset_extend _ hx⟩,hx,Basis.extend_apply_self _ _⟩
    · rintro ⟨i,hi,rfl⟩
      have e : C i=i.val := Basis.extend_apply_self sIndependent i
      rw [e]
      exact hi
  have spanS : Submodule.span F S=L := by
    change Submodule.span F (Set.range (L.subtype ∘ B))=L
    rw [Set.range_comp,← Submodule.map_span,B.span_eq,Submodule.map_top,L.range_subtype]
  let K := Submodule.span F (C '' selectedᶜ)
  have so := C.linearIndependent.isCompl_span_image C.span_eq (isCompl_compl (x := selected))
  rw [← rangeEq,spanS] at so
  exact ⟨B,↥I,C,selected,rangeEq,K,rfl,so⟩

private theorem exercise13SubgroupsViaVectorSpace {E : Type*} [CommGroup E] (p : ℕ)
    [Fact (Nat.Prime p)] [Module (ZMod p) (Additive E)] (L : Subgroup E) :
    ∃ K : Subgroup E, L.IsComplement' K := by
  let L' : Submodule (ZMod p) (Additive E) := AddSubgroup.toZModSubmodule p L.toAddSubgroup
  obtain ⟨_,_,_,_,_,U,_,c⟩ := exercise13ExtendBasis L'
  let K : Subgroup E := U.toAddSubgroup.toSubgroup
  have product : ∀ x : E, ∃ l : L, ∃ k : K, (l : E)*(k : E)=x := by
    intro x
    have compTop : L' ⊔ U=⊤ := c.codisjoint.eq_top
    have mem : Additive.ofMul x ∈ L' ⊔ U := compTop.symm ▸ Submodule.mem_top
    obtain ⟨l,hl,k,hk,e⟩ := Submodule.mem_sup.mp mem
    exact ⟨⟨l.toMul,hl⟩,⟨k.toMul,hk⟩,congrArg Additive.toMul e⟩
  have dis : Disjoint L K := by
    rw [Subgroup.disjoint_def]
    intro x hl hk
    have m : Additive.ofMul x∈L' ⊓ U := Submodule.mem_inf.mpr ⟨hl,hk⟩
    have compBot : L' ⊓ U=⊥ := c.disjoint.eq_bot
    rw [compBot] at m
    have eq : Additive.ofMul x=0 := (Submodule.mem_bot (R := ZMod p)).mp m
    exact congrArg Additive.toMul eq
  exact ⟨K,Subgroup.isComplement'_of_disjoint_and_mul_eq_univ dis
    (Set.eq_univ_of_forall fun x => by
      obtain ⟨l,k,e⟩ := product x
      exact Set.mem_mul.mpr ⟨l,l.property,k,k.property,e⟩)⟩

theorem exercise13ElementaryGroupComplement {E : Type*} [CommGroup E] (p : ℕ) (prime : p.Prime)
    (elem : ∀ x : E, x≠1 → orderOf x=p) (L : Subgroup E) :
    ∃ K : Subgroup E, L.IsComplement' K := by
  let : Fact p.Prime := ⟨prime⟩
  let : Module (ZMod p) (Additive E) := AddCommGroup.zmodModule (fun x => by
    change x.toMul^p=1
    by_cases h : x.toMul=1
    · rw [h,one_pow]
    · rw [← elem x.toMul h,pow_orderOf_eq_one])
  exact exercise13SubgroupsViaVectorSpace p L

end BasisComplements

end

section

open Module Submodule

section CountLines

variable (F V : Type*) [Field F] [Fintype F] [AddCommGroup V] [Module F V] [Fintype V]
variable [FiniteDimensional F V]

abbrev Exercise13Line := {S : Submodule F V // finrank F S = 1}

private noncomputable def exercise13NonzeroCardEquiv {T : Type*} [Zero T] :
    ({x : T // x = 0} ⊕ {x : T // x ≠ 0}) ≃ T := by
  classical
  exact Equiv.sumCompl _

private theorem exercise13NonzeroCard (T : Type*) [Zero T] [Finite T] :
    Nat.card {x : T // x ≠ 0} = Nat.card T-1 := by
  let : Unique {x : T // x=0} :=
    { default := ⟨0,rfl⟩
      uniq := fun x => Subtype.ext x.property }
  have eq := Nat.card_congr (exercise13NonzeroCardEquiv (T := T))
  rw [Nat.card_sum,Nat.card_unique] at eq
  omega

private theorem exercise13DimensionCard (W : Type*) [AddCommGroup W] [Module F W] [Finite W] :
    Nat.card W = (Nat.card F)^(finrank F W) := by
  let : Fintype W := Fintype.ofFinite W
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  exact Module.card_eq_pow_finrank

/-- Each nonzero vector belongs to exactly one line, its span. -/
noncomputable def exercise13NonzeroVectorsByLines :
    (Σ S : Exercise13Line F V, {x : S.val // x ≠ 0}) ≃ {x : V // x ≠ 0} := by
  let f : (Σ S : Exercise13Line F V, {x : S.val // x ≠ 0}) → {x : V // x ≠ 0} :=
    fun p => ⟨p.2.val.val, fun zero => p.2.property (Subtype.ext zero)⟩
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨⟨S,hS⟩,x⟩ ⟨⟨T,hT⟩,y⟩ eq
    have vals : (x.val : V) = (y.val : V) := congrArg Subtype.val eq
    have neq : (x.val : V) ≠ 0 := fun h => x.property (Subtype.ext h)
    have spanS := eq_span_singleton_of_mem_of_finrank_eq_one hS x.val.property neq
    have spanT := eq_span_singleton_of_mem_of_finrank_eq_one hT y.val.property
      (show (y.val : V) ≠ 0 from vals ▸ neq)
    have same : S = T := spanS.trans (vals ▸ spanT.symm)
    subst T
    congr 1
    exact Subtype.ext (Subtype.ext vals)
  · rintro ⟨x,nonzero⟩
    refine ⟨⟨⟨F ∙ x,finrank_span_singleton nonzero⟩, ⟨⟨x,mem_span_singleton_self x⟩,?_⟩⟩, rfl⟩
    exact fun eq => nonzero (congrArg Subtype.val eq)

omit [FiniteDimensional F V] in
theorem exercise13CountAllLines (dim : finrank F V=2) :
    Nat.card (Exercise13Line F V) = Nat.card F + 1 := by
  let : Finite (Exercise13Line F V) :=
    Finite.of_injective (fun s : Exercise13Line F V => (s.val : Set V))
      (fun a b eq => Subtype.ext (SetLike.coe_injective eq))
  let : Fintype (Exercise13Line F V) := Fintype.ofFinite _
  let (l : Exercise13Line F V) : Fintype {x : l.val // x ≠ 0} := Fintype.ofFinite _
  have fibre (S : Exercise13Line F V) : Nat.card {x : S.val // x ≠ 0} = Nat.card F-1 := by
    rw [exercise13NonzeroCard,exercise13DimensionCard F, S.property,pow_one]
  have count := Nat.card_congr (exercise13NonzeroVectorsByLines F V)
  rw [exercise13NonzeroCard,exercise13DimensionCard F V,dim,Nat.card_eq_fintype_card,Fintype.card_sigma] at count
  simp_rw [← Nat.card_eq_fintype_card,fibre,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,
    ← Nat.card_eq_fintype_card] at count
  have twoField : 2 ≤ Nat.card F := Finite.one_lt_card
  have arithmetic : (Nat.card F+1)*(Nat.card F-1) = Nat.card F^2-1 := by
    rw [Nat.mul_sub_left_distrib,Nat.add_mul,Nat.mul_one,one_mul,pow_two]
    omega
  have positive : 0 < Nat.card F-1 := by omega
  exact Nat.eq_of_mul_eq_mul_right positive (count.trans arithmetic.symm)

omit [Fintype F] [Fintype V] in
theorem exercise13ComplementIffDifferentLine (dim : finrank F V=2) (L : Exercise13Line F V)
    (K : Submodule F V) :
    IsCompl L.val K ↔ finrank F K=1 ∧ K≠L.val := by
  constructor
  · intro comp
    have sum := Submodule.finrank_add_eq_of_isCompl comp
    rw [L.property,dim] at sum
    refine ⟨by omega,?_⟩
    intro he
    have bot := comp.disjoint.eq_bot
    rw [he,inf_idem] at bot
    have rk : finrank F L.val = 0 := by rw [bot,finrank_bot]
    omega
  · rintro ⟨rk,ne⟩
    have disj : Disjoint L.val K := by
      rw [disjoint_iff_inf_le]
      intro x hx
      by_contra hb
      have nz : x≠0 := fun eq => hb (by simpa only [Submodule.mem_bot] using eq)
      exact ne ((eq_span_singleton_of_mem_of_finrank_eq_one rk hx.2 nz).trans
        (eq_span_singleton_of_mem_of_finrank_eq_one L.property hx.1 nz).symm)
    have sum := Submodule.finrank_sup_add_finrank_inf_eq L.val K
    rw [disj.eq_bot,finrank_bot,add_zero,L.property,rk] at sum
    have top := Submodule.eq_top_of_finrank_eq (sum.trans dim.symm)
    exact ⟨disj,by rw [codisjoint_iff,top]⟩

theorem exercise13CountComplementsOfLine (dim : finrank F V=2) (L : Exercise13Line F V) :
    Nat.card {K : Submodule F V // IsCompl L.val K} = Nat.card F := by
  let e : {K : Submodule F V // IsCompl L.val K} ≃ {K : Exercise13Line F V // K≠L} :=
    { toFun := fun K => by
        obtain ⟨rk,ne⟩ := (exercise13ComplementIffDifferentLine F V dim L K.val).mp K.property
        exact ⟨⟨K.val,rk⟩, fun h => ne (congrArg Subtype.val h)⟩
      invFun := fun K => ⟨K.val.val,(exercise13ComplementIffDifferentLine F V dim L K.val.val).mpr
        ⟨K.val.property,fun h => K.property (Subtype.ext h)⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have eq := Nat.card_congr (Equiv.sumCompl (fun K : Exercise13Line F V => K=L))
  let : Unique {K : Exercise13Line F V // K=L} :=
    { default := ⟨L,rfl⟩
      uniq := fun K => Subtype.ext K.property }
  rw [Nat.card_sum,Nat.card_unique,exercise13CountAllLines F V dim] at eq
  have val : 1 + Nat.card {K : Exercise13Line F V // K≠L} = Nat.card F + 1 := eq
  rw [Nat.card_congr e]
  omega

/-- After choosing a complement, a projection onto L is determined by its map from that complement. -/
noncomputable def exercise13ProjectionsByRestriction (L Q : Submodule F V) (comp : IsCompl L Q) :
    {f : V →ₗ[F] L // ∀ x : L, f x = x} ≃ (Q →ₗ[F] L) where
  toFun f := f.val.comp Q.subtype
  invFun u := ⟨LinearMap.ofIsCompl comp LinearMap.id u,
    fun x => LinearMap.ofIsCompl_apply_left comp x⟩
  left_inv f := by
    apply Subtype.ext
    apply LinearMap.ofIsCompl_eq comp
    · exact fun x => (f.property x).symm
    · intro x
      rfl
  right_inv u := by
    apply LinearMap.ext
    exact fun x => LinearMap.ofIsCompl_apply_right comp x

theorem exercise13CountComplementsGeneral (L : Submodule F V) :
    Nat.card {Q : Submodule F V // IsCompl L Q} =
      (Nat.card F)^(finrank F L*(finrank F V-finrank F L)) := by
  obtain ⟨Q,comp⟩ := L.exists_isCompl
  let e := L.isComplEquivProj.trans (exercise13ProjectionsByRestriction F V L Q comp)
  let b := Module.finBasis F Q
  have dimension := Submodule.finrank_add_eq_of_isCompl comp
  have dimQ : finrank F Q = finrank F V-finrank F L := by omega
  calc
    Nat.card {Q : Submodule F V // IsCompl L Q} = Nat.card (Q →ₗ[F] L) := Nat.card_congr e
    _ = Nat.card (Fin (finrank F Q) → L) := Nat.card_congr (b.constr F).symm.toEquiv
    _ = (Nat.card F)^(finrank F L*(finrank F V-finrank F L)) := by
      rw [Nat.card_fun,Nat.card_fin,exercise13DimensionCard F,← pow_mul,dimQ]


end CountLines
section ZModLine

open scoped Pointwise
open Arche.Lessons.Products.InternalSemidirectProducts
open Arche.Lessons.Homomorphisms.SecondIsomorphism

variable {p : ℕ} [Fact p.Prime]

abbrev Exercise13Plane := ZMod p × ZMod p

private def exercise13SubgroupAsSubspace :
    Subgroup (Multiplicative (Exercise13Plane (p := p))) ≃o Submodule (ZMod p) (Exercise13Plane (p := p)) :=
  AddSubgroup.toSubgroup.symm.trans (AddSubgroup.toZModSubmodule p)

private theorem exercise13GroupComplementIffIsCompl {G : Type*} [CommGroup G]
    (N K : Subgroup G) : complementCondition N K ↔ IsCompl N K := by
  have prod : (↑(N ⊔ K) : Set G) = (N : Set G)*(K : Set G) := by
    rw [sup_comm,normalProductByProjectionIsJoin,normalProductPermutesByProjection]
  constructor
  · intro comp
    refine ⟨disjoint_iff.mpr comp.2,?_⟩
    rw [codisjoint_iff]
    apply SetLike.coe_injective
    rw [(internalFactorisesIffFullProduct N K).mp comp.1] at prod
    exact prod
  · intro comp
    refine ⟨(internalFactorisesIffFullProduct N K).mpr ?_,comp.inf_eq_bot⟩
    rw [← prod,comp.sup_eq_top]
    rfl

theorem exercise13PlaneComplementCount
    (N : Subgroup (Multiplicative (Exercise13Plane (p := p)))) (card : Nat.card N=p) :
    Nat.card {K // complementCondition N K} = p := by
  let e := exercise13SubgroupAsSubspace (p := p)
  let L := e N
  have Lcard : Nat.card L = p := card
  have rk : finrank (ZMod p) L=1 := by
    have eq := exercise13DimensionCard (ZMod p) L
    rw [Lcard,Nat.card_zmod] at eq
    exact (Nat.pow_right_injective (Fact.out : p.Prime).two_le) (eq.symm.trans (pow_one p).symm)
  have dimension : finrank (ZMod p) (Exercise13Plane (p := p)) = 2 := by
    rw [Module.finrank_prod,Module.finrank_self]
  let e' : {K // complementCondition N K} ≃ {K : Submodule (ZMod p) (Exercise13Plane (p := p)) //
      IsCompl L K} :=
    { toFun := fun K => ⟨e K.val,(e.isCompl_iff).mp ((exercise13GroupComplementIffIsCompl N K.val).mp K.property)⟩
      invFun := fun K => ⟨e.symm K.val,(exercise13GroupComplementIffIsCompl N _).mpr
        ((e.isCompl_iff).mpr (by rw [e.apply_symm_apply]; exact K.property))⟩
      left_inv := fun K => Subtype.ext (e.symm_apply_apply K.val)
      right_inv := fun K => Subtype.ext (e.apply_symm_apply K.val) }
  rw [Nat.card_congr e']
  exact (exercise13CountComplementsOfLine (ZMod p) _ dimension ⟨L,rk⟩).trans (Nat.card_zmod p)

end ZModLine

end

section

section SquarefreeComplements

open Subgroup
open scoped Pointwise

variable {G : Type*} [CommGroup G]

theorem exercise14PrimeSquareObstruction (p : ℕ) (prime : p.Prime) (x : G) (ord : orderOf x=p^2)
    (K : Subgroup G) : ¬ (zpowers (x^p)).IsComplement' K := by
  intro comp
  let M := zpowers (x^p)
  have ofxp : orderOf (x^p)=p := by
    rw [orderOf_pow_of_dvd prime.ne_zero (by rw [ord,pow_two]; exact Nat.dvd_mul_right _ _),
      ord,pow_two,Nat.mul_div_cancel_left _ prime.pos]
  obtain ⟨⟨m,k⟩,eq⟩ := comp.surjective x
  change (m : G)*(k : G)=x at eq
  have dm : orderOf (m : G) ∣ orderOf (x^p) := orderOf_dvd_of_mem_zpowers m.property
  rw [ofxp] at dm
  have mp : (m : G)^p=1 := orderOf_dvd_iff_pow_eq_one.mp dm
  have same : x^p=(k : G)^p := by rw [← eq,mul_pow,mp,one_mul]
  have inBoth : x^p∈M ⊓ K := ⟨mem_zpowers _,same.symm ▸ K.pow_mem k.property p⟩
  have e : M ⊓ K=⊥ := comp.disjoint.eq_bot
  rw [e] at inBoth
  have bad : p=1 := ofxp.symm.trans (orderOf_eq_one_iff.mpr (mem_bot.mp inBoth))
  exact prime.ne_one bad

theorem exercise14NoPrimeSquareIffSquarefree [Finite G] :
    (∀ p : ℕ, p.Prime → ∀ x : G, orderOf x≠p^2) ↔ Squarefree (Monoid.exponent G) := by
  rw [Nat.squarefree_iff_prime_squarefree]
  constructor
  · intro no p prime div
    obtain ⟨x,hx⟩ := Monoid.exists_orderOf_eq_exponent (G := G) Monoid.ExponentExists.of_finite
    have d : p^2 ∣ orderOf x := by rwa [hx,pow_two]
    have ord := orderOf_pow_orderOf_div (x := x) (orderOf_pos x).ne' d
    exact no p prime _ ord
  · intro square p prime x eq
    exact square p prime (by simpa only [← pow_two,← eq] using Monoid.order_dvd_exponent x)

section CoordinateCRT

variable {I : Type*} [Fintype I] [DecidableEq I] {F : I → Type*} [∀ i, CommGroup (F i)]
variable (p : I → ℕ) (prime : ∀ i, (p i).Prime) (distinct : Function.Injective p)
variable (exponent : ∀ i (x : F i), x^(p i)=1)

include p prime distinct exponent

theorem exercise14PrimaryCoordinateIsPower (x : ∀ i, F i) (i : I) :
    ∃ n : ℕ, x^n=Pi.mulSingle i (x i) := by
  let a := fun j => if j=i then 1 else 0
  let n := Nat.chineseRemainderOfFinset a p Finset.univ
    (fun j _ => (prime j).ne_zero)
    (fun j _ k _ ne => (Nat.coprime_primes (prime j) (prime k)).mpr (distinct.ne ne))
  refine ⟨n,funext fun j => ?_⟩
  have powerEq := pow_eq_pow_of_modEq (n.property j (Finset.mem_univ _)) (exponent j (x j))
  change x j ^ (n : ℕ) = Pi.mulSingle i (x i) j
  by_cases same : j=i
  · subst j
    simpa [a] using powerEq
  · simpa [a,same,Pi.mulSingle_eq_of_ne same] using powerEq

theorem exercise14SubgroupIsProductByPowers (L : Subgroup (∀ i, F i)) :
    L=Subgroup.pi Set.univ (fun i => L.map (Pi.evalMonoidHom F i)) := by
  ext x
  rw [Subgroup.mem_pi]
  constructor
  · intro mem i _
    exact ⟨x,mem,rfl⟩
  · intro coordinate
    have inside (i : I) : Pi.mulSingle i (x i)∈L := by
      obtain ⟨y,hy,eq⟩ := coordinate i (Set.mem_univ _)
      change y i=x i at eq
      obtain ⟨n,w⟩ := exercise14PrimaryCoordinateIsPower p prime distinct exponent y i
      rw [← eq,← w]
      exact L.pow_mem hy n
    have rebuild : (∏ i : I, Pi.mulSingle i (x i))=x := by
      ext j
      rw [Finset.prod_apply,Finset.prod_eq_single j]
      · simp
      · intro i _ ne
        simp [Pi.mulSingle_eq_of_ne (Ne.symm ne)]
      · simp
    rw [← rebuild]
    exact L.prod_mem fun i _ => inside i

theorem exercise14ProductOfPrimaryComplements
    (elem : ∀ i (x : F i), x≠1 → orderOf x=p i) (L : Subgroup (∀ i, F i)) :
    ∃ K : Subgroup (∀ i, F i), L.IsComplement' K := by
  classical
  let L' := fun i => L.map (Pi.evalMonoidHom F i)
  choose K' comp using fun i => exercise13ElementaryGroupComplement (p i) (prime i) (elem i) (L' i)
  let K := Subgroup.pi Set.univ K'
  have identity : L=Subgroup.pi Set.univ L' := exercise14SubgroupIsProductByPowers p prime distinct exponent L
  have full : (L : Set (∀ i, F i)) * (K : Set (∀ i, F i)) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    choose pair eq using fun i => (comp i).surjective (x i)
    refine Set.mem_mul.mpr ⟨fun i => (pair i).1,?_,fun i => (pair i).2,?_,funext eq⟩
    · change (fun i => (pair i).1.val)∈L
      rw [identity,Subgroup.mem_pi]
      exact fun i _ => (pair i).1.property
    · exact fun i _ => (pair i).2.property
  have meet : Disjoint L K := by
    rw [Subgroup.disjoint_def]
    intro x hL hK
    rw [identity,Subgroup.mem_pi] at hL
    exact funext fun i => Subgroup.disjoint_def.mp (comp i).disjoint
      (hL i (Set.mem_univ _)) (hK i (Set.mem_univ _))
  exact ⟨K,isComplement'_of_disjoint_and_mul_eq_univ meet full⟩

end CoordinateCRT

theorem exercise14DecomposesAsElementaryFactors [Finite G]
    (good : ∀ p : ℕ, p.Prime → ∀ x : G, orderOf x≠p^2) (L : Subgroup G) :
    ∃ K : Subgroup G, L.IsComplement' K := by
  classical
  let I := ↥(Nat.card G).primeFactors
  let P (i : I) := ∀ Q : Sylow (i : ℕ) G, Q
  let e : (∀ i : I, P i) ≃* G := Sylow.directProductOfNormal (fun Q => inferInstanceAs (Q : Subgroup G).Normal)
  have prime (i : I) : (i : ℕ).Prime := Nat.prime_of_mem_primeFactors i.property
  have orderP (i : I) (Q : Sylow (i : ℕ) G) (x : Q) : orderOf x=1 ∨ orderOf x=i := by
    obtain ⟨n,hn⟩ := Q.isPGroup x
    have ord := orderOf_dvd_of_pow_eq_one hn
    obtain ⟨k,_,hk⟩ := (Nat.dvd_prime_pow (prime i)).mp ord
    have kle : k≤1 := by
      by_contra! contra
      have d' : (i : ℕ)^2 ∣ orderOf x := hk.symm ▸ pow_dvd_pow _ (show 2≤k by omega)
      have found := orderOf_pow_orderOf_div (x := x) (orderOf_pos x).ne' d'
      have ambient := (Subgroup.orderOf_coe (x ^ (orderOf x/(i : ℕ)^2))).trans found
      exact good i (prime i) _ ambient
    interval_cases k <;> simp_all
  have powP (i : I) (x : P i) : x^(i : ℕ)=1 := by
    apply funext
    intro Q
    change x Q ^ (i : ℕ)=1
    apply orderOf_dvd_iff_pow_eq_one.mp
    rcases orderP i Q (x Q) with h|h
    · rw [h]; exact one_dvd _
    · rw [h]
  have elemP (i : I) (x : P i) (ne : x≠1) : orderOf x=i :=
    ((Nat.dvd_prime (prime i)).mp (orderOf_dvd_of_pow_eq_one (powP i x))).resolve_left
      (fun h => ne (orderOf_eq_one_iff.mp h))
  obtain ⟨K,comp⟩ := exercise14ProductOfPrimaryComplements (fun i : I => (i : ℕ)) prime Subtype.val_injective
    powP elemP (L.comap e.toMonoidHom)
  let K' := K.map e.toMonoidHom
  have meet : Disjoint L K' := by
    rw [Subgroup.disjoint_def]
    intro x hxL hxK
    obtain ⟨y,hy,rfl⟩ := Subgroup.mem_map.mp hxK
    have trivial := Subgroup.disjoint_def.mp comp.disjoint (show y∈L.comap e.toMonoidHom from hxL) hy
    rw [trivial,map_one]
  have full : (L : Set G)* (K' : Set G)=Set.univ := by
    apply Set.eq_univ_of_forall
    intro g
    obtain ⟨⟨a,b⟩,eq⟩ := comp.surjective (e.symm g)
    refine Set.mem_mul.mpr ⟨e a,a.property,e b,⟨b,b.property,rfl⟩,?_⟩
    have h : (a : ∀ i : I, P i)*(b : ∀ i : I, P i)=e.symm g := eq
    rw [← map_mul,h,e.apply_symm_apply]
  exact ⟨K',isComplement'_of_disjoint_and_mul_eq_univ meet full⟩

theorem exercise14EverySubgroupComplementedIff [Finite G] :
    (∀ L : Subgroup G, ∃ K : Subgroup G, L.IsComplement' K) ↔ Squarefree (Monoid.exponent G) := by
  rw [← exercise14NoPrimeSquareIffSquarefree]
  exact ⟨fun all p prime x ord =>
    let ⟨K,comp⟩ := all (zpowers (x^p))
    exercise14PrimeSquareObstruction p prime x ord K comp,exercise14DecomposesAsElementaryFactors⟩

abbrev Exercise14C (n : ℕ) := Multiplicative (ZMod n)

private theorem exercise14CExponent (n : ℕ) : Monoid.exponent (Exercise14C n)=n :=
  ZMod.exponent n

private theorem exercise14SquarefreeSix : Squarefree (6 : ℕ) := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p prime div
  have large := Nat.le_of_dvd (by decide : 0 < 6) div
  have small : p≤2 := by
    by_contra! h
    have le : 3*3≤p*p := Nat.mul_le_mul h h
    omega
  have lower := prime.two_le
  interval_cases p
  exact (by decide : ¬ (2 * 2 ∣ 6)) div

private theorem exercise14SquarefreeThirty : Squarefree (30 : ℕ) := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p prime div
  have large := Nat.le_of_dvd (by decide : 0 < 30) div
  have small : p≤5 := by
    by_contra! h
    have le : 6*6≤p*p := Nat.mul_le_mul h h
    omega
  have lower := prime.two_le
  interval_cases p <;> exact (by decide : ¬ (_ * _ ∣ _)) div

theorem exercise14NamedGood :
    (∀ L : Subgroup (Exercise14C 6), ∃ K : Subgroup (Exercise14C 6), L.IsComplement' K) ∧
    (∀ L : Subgroup (Exercise14C 2 × Exercise14C 2 × Exercise14C 3),
      ∃ K : Subgroup (Exercise14C 2 × Exercise14C 2 × Exercise14C 3), L.IsComplement' K) ∧
    (∀ L : Subgroup (Exercise14C 30), ∃ K : Subgroup (Exercise14C 30), L.IsComplement' K) := by
  refine ⟨exercise14EverySubgroupComplementedIff.mpr ?_,
    exercise14EverySubgroupComplementedIff.mpr ?_,exercise14EverySubgroupComplementedIff.mpr ?_⟩
  · rw [exercise14CExponent]; exact exercise14SquarefreeSix
  · rw [Monoid.exponent_prod,Monoid.exponent_prod,lcm_eq_nat_lcm,lcm_eq_nat_lcm,
      exercise14CExponent,exercise14CExponent]
    exact exercise14SquarefreeSix
  · rw [exercise14CExponent]; exact exercise14SquarefreeThirty

theorem exercise14NamedBad :
    ¬ (∀ L : Subgroup (Exercise14C 4), ∃ K : Subgroup (Exercise14C 4), L.IsComplement' K) ∧
    ¬ (∀ L : Subgroup (Exercise14C 2 × Exercise14C 4),
      ∃ K : Subgroup (Exercise14C 2 × Exercise14C 4), L.IsComplement' K) ∧
    ¬ (∀ L : Subgroup (Exercise14C 9), ∃ K : Subgroup (Exercise14C 9), L.IsComplement' K) := by
  constructor
  · rw [exercise14EverySubgroupComplementedIff,exercise14CExponent]
    decide
  · constructor
    · rw [exercise14EverySubgroupComplementedIff,Monoid.exponent_prod,lcm_eq_nat_lcm,
        exercise14CExponent,exercise14CExponent]
      decide
    · rw [exercise14EverySubgroupComplementedIff,exercise14CExponent,Nat.squarefree_iff_prime_squarefree]
      intro h
      exact h 3 Nat.prime_three (by decide)

theorem exercise14A4OrderTwoCannotBeComplemented
    (M : Subgroup (alternatingGroup (Fin 4))) (cardM : Nat.card M=2)
    (K : Subgroup (alternatingGroup (Fin 4))) : ¬ M.IsComplement' K := by
  intro comp
  have g : Nat.card (alternatingGroup (Fin 4))=12 := Nat.card_eq_fintype_card.trans (by decide)
  have size := comp.card_mul_card
  rw [cardM,g] at size
  exact Arche.Lessons.Cosets.Lagrange.a4HasNoSubgroupOfOrderSix K (by omega)

end SquarefreeComplements

end

section

section SplittingFiniteCyclicQuotients

open Subgroup

variable {G : Type*} [Group G] [Finite G] (N : Subgroup G) [N.Normal]

theorem exercise15CyclicComplementFromGenerator (x : G) (m : ℕ)
    (generate : zpowers (QuotientGroup.mk' N x)=⊤) (size : Nat.card (G ⧸ N)=m)
    (coprime : m.Coprime (Nat.card N)) :
    ∃ b : ℕ, orderOf x=m*b ∧ x^m∈N ∧ orderOf (x^m)=b ∧ b∣Nat.card N ∧
      orderOf (x^b)=m ∧ zpowers (QuotientGroup.mk' N (x^b))=⊤ ∧ N.IsComplement' (zpowers (x^b)) := by
  let q := QuotientGroup.mk' N
  have mq : orderOf (q x)=m := (orderOf_eq_card_of_zpowers_eq_top generate).trans size
  have mpos : 0 < m := size ▸ Nat.card_pos
  obtain ⟨b,hb⟩ : m ∣ orderOf x := mq ▸ orderOf_map_dvd q x
  have xNm : x^m∈N := by
    apply (QuotientGroup.eq_one_iff _).mp
    show q (x^m)=1
    rw [map_pow,← mq,pow_orderOf_eq_one]
  have xMord : orderOf (x^m)=b := by
    rw [orderOf_pow_of_dvd mpos.ne' ⟨b,hb⟩,hb,Nat.mul_div_cancel_left _ mpos]
  have bN : b∣Nat.card N := xMord ▸ N.orderOf_dvd_natCard xNm
  have copMB := coprime.coprime_dvd_right bN
  have bpos : 0 < b := Nat.pos_of_dvd_of_pos bN Nat.card_pos
  have ordY : orderOf (x^b)=m := by
    rw [orderOf_pow_of_dvd bpos.ne' ⟨m,hb.trans (Nat.mul_comm m b)⟩,hb,Nat.mul_div_cancel _ bpos]
  have ordQY : orderOf (q (x^b))=m := by
    rw [map_pow]
    have h : (orderOf (q x)).Coprime b := mq ▸ copMB
    exact h.orderOf_pow.trans mq
  have generateY : zpowers (q (x^b))=⊤ :=
    (card_eq_iff_eq_top _).mp ((Nat.card_zpowers _).trans (ordQY.trans size.symm))
  have meet : Disjoint N (zpowers (x^b)) := by
    apply disjoint_iff.mpr
    apply bot_unique
    intro w hw
    obtain ⟨j,rfl⟩ := mem_zpowers_iff.mp hw.2
    have e : q ((x^b)^j)=1 := (QuotientGroup.eq_one_iff _).mpr hw.1
    rw [map_zpow] at e
    have d := orderOf_dvd_iff_zpow_eq_one.mpr e
    rw [ordQY] at d
    apply mem_bot.mpr
    exact orderOf_dvd_iff_zpow_eq_one.mp (ordY ▸ d)
  have card : Nat.card N*Nat.card (zpowers (x^b))=Nat.card G := by
    rw [Nat.card_zpowers,ordY,← size,← Subgroup.index_eq_card]
    exact N.card_mul_index
  exact ⟨b,hb,xNm,xMord,bN,ordY,generateY,isComplement'_of_card_mul_and_disjoint card meet⟩

theorem exercise15CyclicCoprimeQuotient [IsCyclic (G ⧸ N)]
    (coprime : (Nat.card (G ⧸ N)).Coprime (Nat.card N)) :
    ∃ H : Subgroup G, N.IsComplement' H := by
  obtain ⟨q,hq⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (show IsCyclic (G ⧸ N) from inferInstance)
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective N q
  obtain ⟨b,_,_,_,_,_,_,comp⟩ := exercise15CyclicComplementFromGenerator N x _ hq rfl coprime
  exact ⟨zpowers (x^b),comp⟩

theorem exercise15PrimeCoprimeIndex (p : ℕ) (prime : p.Prime) (index : N.index=p)
    (coprime : ¬ p ∣ Nat.card N) : ∃ H : Subgroup G, N.IsComplement' H := by
  have size := N.index_eq_card.symm.trans index
  let : Fact p.Prime := ⟨prime⟩
  let : IsCyclic (G ⧸ N) := isCyclic_of_prime_card size
  exact exercise15CyclicCoprimeQuotient N (size ▸ (prime.coprime_iff_not_dvd.mpr coprime))

omit [N.Normal] in
theorem exercise15PrimeCoprimeIndexByCauchy (p : ℕ) (prime : p.Prime) (index : N.index=p)
    (coprime : ¬ p ∣ Nat.card N) : ∃ y : G, orderOf y=p ∧ N.IsComplement' (zpowers y) := by
  let : Fact p.Prime := ⟨prime⟩
  have size := N.card_mul_index
  rw [index] at size
  have dvd : p∣Nat.card G := size ▸ (Nat.dvd_mul_left p (Nat.card N))
  obtain ⟨y,hy⟩ := exists_prime_orderOf_dvd_card' p dvd
  exact ⟨y,hy,isComplement'_of_coprime (by rwa [Nat.card_zpowers,hy])
    (by rw [Nat.card_zpowers,hy]; exact (prime.coprime_iff_not_dvd.mpr coprime).symm)⟩

abbrev Exercise15C12 := Multiplicative (ZMod 12)

def exercise15C12N : Subgroup Exercise15C12 := zpowers (Multiplicative.ofAdd 4)

theorem exercise15C12Lift :
    let x : Exercise15C12 := Multiplicative.ofAdd 1
    let y : Exercise15C12 := Multiplicative.ofAdd 3
    orderOf x=12 ∧ orderOf (QuotientGroup.mk' exercise15C12N x)=4 ∧
      y=x^3 ∧ Nat.card (zpowers y)=4 ∧ exercise15C12N.IsComplement' (zpowers y) := by
  dsimp only
  let x : Exercise15C12 := Multiplicative.ofAdd 1
  let q := QuotientGroup.mk' exercise15C12N
  have oz : orderOf x=12 := ZMod.addOrderOf_one _
  have topX : zpowers x=⊤ := (card_eq_iff_eq_top _).mp
    ((Nat.card_zpowers _).trans (oz.trans (Nat.card_eq_fintype_card.trans (by decide)).symm))
  have topQ : zpowers (q x)=⊤ := by
    rw [← MonoidHom.map_zpowers,topX,map_top_of_surjective _ (QuotientGroup.mk'_surjective _)]
  have ncard : Nat.card exercise15C12N=3 := (Nat.card_zpowers _).trans
    (show addOrderOf (4 : ZMod 12)=3 from ZMod.addOrderOf_coe' 12 (by decide))
  have quotientCard : Nat.card (Exercise15C12 ⧸ exercise15C12N)=4 := by
    have eq := exercise15C12N.card_mul_index
    rw [ncard,index_eq_card,
      (Nat.card_eq_fintype_card.trans (by decide) : Nat.card Exercise15C12=12)] at eq
    omega
  obtain ⟨b,hb,_,_,_,hy,_,comp⟩ :=
    exercise15CyclicComplementFromGenerator exercise15C12N x 4 topQ quotientCard (by rw [ncard]; decide)
  rw [oz] at hb
  have b3 : b=3 := by omega
  rw [b3] at hy comp
  exact ⟨oz,(orderOf_eq_card_of_zpowers_eq_top topQ).trans quotientCard,rfl,
    (Nat.card_zpowers _).trans hy,comp⟩

end SplittingFiniteCyclicQuotients

end

section

section DyadicAffine

open Inclusion.IntervalDyadicReal
open Subgroup

abbrev Exercise16D := Dyadic

theorem exercise16DyadicExactlyFractions (x : ℚ) :
    (∃ d : Exercise16D, d.toRat=x) ↔ ∃ (m : ℤ) (j : ℕ), x=(m : ℚ)/2^j := by
  constructor
  · rintro ⟨d,rfl⟩
    have represented : ∃ (m : ℤ) (j : ℕ), d=Dyadic.ofIntWithPrec m j := by
      cases d with
      | zero => exact ⟨0,0,rfl⟩
      | ofOdd m k hm =>
        rw [Dyadic.ofOdd_eq_ofIntWithPrec]
        by_cases nonneg : 0≤k
        · exact ⟨m,k.toNat,by rw [Int.toNat_of_nonneg nonneg]⟩
        · have e : k+((-k).toNat : ℤ)=0 := by omega
          exact ⟨m <<< (-k).toNat,0,by
            have shift := @Dyadic.ofIntWithPrec_shiftLeft_add m k (-k).toNat
            rw [e] at shift
            exact shift.symm⟩
    obtain ⟨m,j,rfl⟩ := represented
    refine ⟨m,j,?_⟩
    rw [Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow,zpow_neg,zpow_natCast,div_eq_mul_inv]
  · rintro ⟨m,j,rfl⟩
    refine ⟨Dyadic.ofIntWithPrec m j,?_⟩
    rw [Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow,zpow_neg,zpow_natCast,div_eq_mul_inv]

def exercise16Scale (k : ℤ) : Exercise16D :=
  Dyadic.ofIntWithPrec 1 (-k)

theorem exercise16ScaleToRat (k : ℤ) : (exercise16Scale k).toRat=(2 : ℚ)^k := by
  rw [exercise16Scale,Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow,neg_neg]
  norm_num

theorem exercise16ScaleAdd (k l : ℤ) :
    exercise16Scale (k+l)=exercise16Scale k*exercise16Scale l := by
  apply Dyadic.toRat_inj.mp
  rw [Dyadic.toRat_mul,exercise16ScaleToRat,exercise16ScaleToRat,exercise16ScaleToRat,zpow_add₀ (by norm_num : (2 : ℚ)≠0)]

theorem exercise16ScaleZero : exercise16Scale 0=1 := by
  apply Dyadic.toRat_inj.mp
  rw [exercise16ScaleToRat,zpow_zero,Dyadic.toRat_one]

theorem exercise16ScaleOne : exercise16Scale 1=2 := by
  apply Dyadic.toRat_inj.mp
  rw [exercise16ScaleToRat,zpow_one,Dyadic.toRat_ofNat]

def exercise16ActionAt (k : ℤ) : Exercise16D ≃+ Exercise16D where
  toFun x := exercise16Scale k*x
  invFun x := exercise16Scale (-k)*x
  left_inv x := by dsimp only; rw [← mul_assoc,← exercise16ScaleAdd,neg_add_cancel,exercise16ScaleZero,one_mul]
  right_inv x := by dsimp only; rw [← mul_assoc,← exercise16ScaleAdd,add_neg_cancel,exercise16ScaleZero,one_mul]
  map_add' x y := mul_add _ x y

def exercise16Action : Multiplicative ℤ →* MulAut (Multiplicative Exercise16D) where
  toFun k := (AddEquiv.toMultiplicative (exercise16ActionAt k.toAdd))
  map_one' := by
    ext x
    change Multiplicative.ofAdd (exercise16Scale 0*x.toAdd)=x
    rw [exercise16ScaleZero,one_mul]
    rfl
  map_mul' k l := by
    ext x
    change Multiplicative.ofAdd (exercise16Scale (k.toAdd+l.toAdd)*x.toAdd) =
      Multiplicative.ofAdd (exercise16Scale k.toAdd*(exercise16Scale l.toAdd*x.toAdd))
    rw [exercise16ScaleAdd,mul_assoc]

abbrev Exercise16Affine := Multiplicative Exercise16D ⋊[exercise16Action] Multiplicative ℤ

def exercise16Affine (k : ℤ) (b : Exercise16D) : Exercise16Affine :=
  ⟨Multiplicative.ofAdd b,Multiplicative.ofAdd k⟩

def exercise16Apply (g : Exercise16Affine) (x : Exercise16D) : Exercise16D :=
  exercise16Scale g.right.toAdd*x+g.left.toAdd

theorem exercise16Parameters (g : Exercise16Affine) :
    exercise16Affine g.right.toAdd g.left.toAdd=g := rfl

theorem exercise16AffineCompose (k l : ℤ) (b c : Exercise16D) :
    exercise16Affine k b*exercise16Affine l c=exercise16Affine (k+l) (exercise16Scale k*c+b) := by
  apply SemidirectProduct.ext
  · change Multiplicative.ofAdd (b+exercise16Scale k*c)=Multiplicative.ofAdd (exercise16Scale k*c+b)
    rw [add_comm]
  · rfl

theorem exercise16EvaluateCompose (g h : Exercise16Affine) (x : Exercise16D) :
    exercise16Apply (g*h) x=exercise16Apply g (exercise16Apply h x) := by
  obtain ⟨b,k⟩ := g
  obtain ⟨c,l⟩ := h
  change exercise16Apply (exercise16Affine k.toAdd b.toAdd*exercise16Affine l.toAdd c.toAdd) x=_
  rw [exercise16AffineCompose]
  change exercise16Scale (k.toAdd+l.toAdd)*x+(exercise16Scale k.toAdd*c.toAdd+b.toAdd)=
    exercise16Scale k.toAdd*(exercise16Scale l.toAdd*x+c.toAdd)+b.toAdd
  rw [exercise16ScaleAdd,mul_assoc,mul_add,add_assoc]

theorem exercise16FaithfulAffineMaps : Function.Injective exercise16Apply := by
  intro g h same
  have shift : g.left.toAdd=h.left.toAdd := by
    have e := congrFun same 0
    simpa [exercise16Apply] using e
  have scale : exercise16Scale g.right.toAdd=exercise16Scale h.right.toAdd := by
    have e := congrFun same 1
    simpa [exercise16Apply,shift] using e
  have eqPow := congrArg Dyadic.toRat scale
  rw [exercise16ScaleToRat,exercise16ScaleToRat] at eqPow
  have k : g.right.toAdd=h.right.toAdd := (zpow_right_strictMono₀ (by norm_num : (1 : ℚ)<2)).injective eqPow
  exact SemidirectProduct.ext (Multiplicative.toAdd.injective shift) (Multiplicative.toAdd.injective k)

def exercise16Lambda : Exercise16Affine →* Multiplicative ℤ := SemidirectProduct.rightHom

abbrev exercise16Translations : Subgroup Exercise16Affine := exercise16Lambda.ker

theorem exercise16TranslationsExactly (g : Exercise16Affine) :
    g∈exercise16Translations ↔ ∃ b, g=exercise16Affine 0 b := by
  constructor
  · intro h
    have e : g.right=1 := h
    rw [← exercise16Parameters g,e]
    exact ⟨_,rfl⟩
  · rintro ⟨b,rfl⟩
    rfl

theorem exercise16LambdaOnto : Function.Surjective exercise16Lambda :=
  fun k => ⟨exercise16Affine k.toAdd 0,rfl⟩

noncomputable def exercise16QuotientIso :
    (Exercise16Affine ⧸ exercise16Translations) ≃* Multiplicative ℤ :=
  QuotientGroup.quotientKerEquivOfSurjective exercise16Lambda exercise16LambdaOnto

theorem exercise16AffineInverse (k : ℤ) (b : Exercise16D) :
    (exercise16Affine k b)⁻¹=exercise16Affine (-k) (-(exercise16Scale (-k)*b)) := by
  apply inv_eq_of_mul_eq_one_left
  rw [exercise16AffineCompose,neg_add_cancel,add_neg_cancel]
  rfl

theorem exercise16DoublingConjugation (b : Exercise16D) :
    exercise16Affine 1 0*exercise16Affine 0 b*(exercise16Affine 1 0)⁻¹=exercise16Affine 0 (2*b) := by
  rw [exercise16AffineInverse,exercise16AffineCompose,exercise16AffineCompose,add_zero,add_neg_cancel,
    mul_zero,neg_zero,mul_zero,zero_add,add_zero,exercise16ScaleOne]

theorem exercise16TranslateScaling (c : Exercise16D) :
    subgroupConjugate (zpowers (exercise16Affine 1 0)) (exercise16Affine 0 c)=
      zpowers (exercise16Affine 1 (-c)) := by
  unfold subgroupConjugate
  rw [MonoidHom.map_zpowers]
  congr 1
  change exercise16Affine 0 c*exercise16Affine 1 0*(exercise16Affine 0 c)⁻¹=_
  rw [exercise16AffineInverse,exercise16AffineCompose,exercise16AffineCompose]
  simp only [zero_add,neg_zero,add_zero,mul_zero,exercise16ScaleZero,one_mul,exercise16ScaleOne]
  congr 1
  ring

theorem exercise16AllComplements (K : Subgroup Exercise16Affine) :
    complementCondition exercise16Translations K ↔ ∃! b : Exercise16D, K=zpowers (exercise16Affine 1 b) := by
  have restrictTransversal (K : Subgroup Exercise16Affine) :
      complementCondition exercise16Translations K ↔ Function.Bijective (exercise16Lambda.comp K.subtype) := by
    let quotient := (QuotientGroup.mk' exercise16Translations).comp K.subtype
    refine (complementByTransversal exercise16Translations K).trans ?_
    change Function.Bijective quotient ↔ Function.Bijective (exercise16QuotientIso ∘ quotient)
    exact ⟨exercise16QuotientIso.bijective.comp,fun h =>
      ⟨fun x y eq => h.1 (congrArg exercise16QuotientIso eq),fun a => by
        obtain ⟨x,hx⟩ := h.2 (exercise16QuotientIso a)
        exact ⟨x,exercise16QuotientIso.injective hx⟩⟩⟩
  have genSub (b : Exercise16D) :
      complementCondition exercise16Translations (zpowers (exercise16Affine 1 b)) := by
    apply (restrictTransversal _).mpr
    constructor
    · rintro ⟨x,hx⟩ ⟨y,hy⟩ e
      obtain ⟨k,rfl⟩ := mem_zpowers_iff.mp hx
      obtain ⟨l,rfl⟩ := mem_zpowers_iff.mp hy
      change exercise16Lambda (exercise16Affine 1 b ^ k)=exercise16Lambda (exercise16Affine 1 b ^ l) at e
      rw [map_zpow,map_zpow] at e
      have ke : k=l := by simpa [exercise16Lambda,exercise16Affine,toAdd_zpow] using congrArg Multiplicative.toAdd e
      exact Subtype.ext (congrArg (fun i : ℤ => exercise16Affine 1 b ^ i) ke)
    · intro k
      refine ⟨⟨exercise16Affine 1 b ^ k.toAdd,zpow_mem_zpowers _ _⟩,?_⟩
      change exercise16Lambda (exercise16Affine 1 b ^ k.toAdd)=k
      rw [map_zpow]
      apply Multiplicative.toAdd.injective
      simp [exercise16Lambda,exercise16Affine,toAdd_zpow]
  constructor
  · intro comp
    have bij := (restrictTransversal K).mp comp
    obtain ⟨x,hx⟩ := bij.2 (Multiplicative.ofAdd 1)
    let b := (x : Exercise16Affine).left.toAdd
    have xeq : (x : Exercise16Affine)=exercise16Affine 1 b :=
      SemidirectProduct.ext rfl hx
    have inclusion : zpowers (exercise16Affine 1 b)≤K := zpowers_le.mpr (xeq ▸ x.property)
    have equal : K=zpowers (exercise16Affine 1 b) := by
      apply le_antisymm ?_ inclusion
      intro g hg
      obtain ⟨z,eq⟩ := ((restrictTransversal _).mp (genSub b)).2 (exercise16Lambda g)
      have same : (⟨z.val,inclusion z.property⟩ : K)=⟨g,hg⟩ := bij.1 eq
      have zg : z.val=g := congrArg Subtype.val same
      exact zg ▸ z.property
    refine ⟨b,equal,?_⟩
    intro c eq
    have first : exercise16Affine 1 b∈K := equal ▸ inclusion (mem_zpowers _)
    have second : exercise16Affine 1 c∈K := eq.symm ▸ mem_zpowers _
    have same : (⟨exercise16Affine 1 b,first⟩ : K)=⟨exercise16Affine 1 c,second⟩ := bij.1 rfl
    exact (congrArg (fun h : K => h.val.left.toAdd) same).symm
  · rintro ⟨b,rfl,_⟩
    exact genSub b

theorem exercise16SingleConjugacyClass (K : Subgroup Exercise16Affine)
    (comp : complementCondition exercise16Translations K) :
    ∃ c : Exercise16D, subgroupConjugate (zpowers (exercise16Affine 1 0)) (exercise16Affine 0 c)=K := by
  obtain ⟨b,rfl,_⟩ := (exercise16AllComplements K).mp comp
  exact ⟨-b,by rw [exercise16TranslateScaling,neg_neg]⟩

theorem exercise16PureScalingPowers (k : ℤ) :
    (exercise16Affine 1 0)^k=exercise16Affine k 0 := by
  let inr : Multiplicative ℤ →* Exercise16Affine := SemidirectProduct.inr
  have eq : (Multiplicative.ofAdd (1 : ℤ))^k=Multiplicative.ofAdd k := by
    apply Multiplicative.toAdd.injective
    simp [toAdd_zpow]
  exact ((map_zpow inr (Multiplicative.ofAdd 1) k).symm).trans (congrArg inr eq)

theorem exercise16CentredScaling (k : ℤ) (b x : Exercise16D) :
    exercise16Apply ((exercise16Affine 1 b)^k) x=exercise16Scale k*(x+b)-b := by
  let u := exercise16Affine 0 (-b)
  let c : Exercise16Affine →* Exercise16Affine := (MulAut.conj u).toMonoidHom
  have generator : c (exercise16Affine 1 0)=exercise16Affine 1 b := by
    change exercise16Affine 0 (-b)*exercise16Affine 1 0*(exercise16Affine 0 (-b))⁻¹=_
    rw [exercise16AffineInverse,exercise16AffineCompose,exercise16AffineCompose]
    simp only [zero_add,neg_zero,add_zero,mul_zero,exercise16ScaleZero,one_mul,exercise16ScaleOne,neg_neg]
    congr 1
    ring
  rw [← generator,← map_zpow,exercise16PureScalingPowers]
  change exercise16Apply (exercise16Affine 0 (-b)*exercise16Affine k 0*(exercise16Affine 0 (-b))⁻¹) x=_
  rw [exercise16AffineInverse,exercise16AffineCompose,exercise16AffineCompose]
  simp only [zero_add,neg_zero,add_zero,mul_zero,exercise16ScaleZero,one_mul,neg_neg]
  change exercise16Scale k*x+(exercise16Scale k*b+-b)=exercise16Scale k*(x+b)-b
  ring

theorem exercise16UniqueFixedPoint (b x : Exercise16D) :
    exercise16Apply (exercise16Affine 1 b) x=x ↔ x=-b := by
  change exercise16Scale 1*x+b=x ↔ x=-b
  rw [exercise16ScaleOne,two_mul]
  constructor
  · intro eq
    have e : x+b=0 := by simpa [add_assoc] using (add_left_cancel (a := x) (show x+(x+b)=x+0 by simpa [add_assoc] using eq))
    exact eq_neg_of_add_eq_zero_left e
  · rintro rfl
    ring

theorem exercise16EveryCrossedFunctionPrincipal
    (d : Multiplicative ℤ → Multiplicative Exercise16D) (cross : isCrossed exercise16Action d) :
    ∃ c : Multiplicative Exercise16D, d=crossedPrincipal exercise16Action c := by
  let g : Multiplicative ℤ := Multiplicative.ofAdd 1
  let c : Multiplicative Exercise16D := Multiplicative.ofAdd (-(d g).toAdd)
  let e := crossedPrincipal exercise16Action c
  have oneValue : d g=e g := by
    apply Multiplicative.toAdd.injective
    change (d g).toAdd=-(d g).toAdd + -(exercise16Scale 1 * -(d g).toAdd)
    rw [exercise16ScaleOne]
    ring
  let f := crossedSection exercise16Action d cross
  let h := crossedSection exercise16Action e (crossedPrincipal_isCrossed exercise16Action c)
  have gen : f g=h g := SemidirectProduct.ext oneValue rfl
  refine ⟨c,funext fun k => ?_⟩
  have representation : g^k.toAdd=k := by
    apply Multiplicative.toAdd.injective
    simp [g,toAdd_zpow]
  have equal : f k=h k := by
    rw [← representation,map_zpow,map_zpow,gen]
  exact congrArg SemidirectProduct.left equal

end DyadicAffine
open Subgroup in
theorem exercise16IntegerQuotientMayHaveTwoClasses :
    let G := Multiplicative ℤ × Multiplicative (ZMod 2)
    let N := (MonoidHom.fst (Multiplicative ℤ) (Multiplicative (ZMod 2))).ker
    let x : G := (Multiplicative.ofAdd 1,Multiplicative.ofAdd 0)
    let y : G := (Multiplicative.ofAdd 1,Multiplicative.ofAdd 1)
    Nonempty ((G ⧸ N) ≃* Multiplicative ℤ) ∧ complementCondition N (zpowers x) ∧
      complementCondition N (zpowers y) ∧
      ¬ ∃ g : G, subgroupConjugate (zpowers x) g=zpowers y := by
  dsimp only
  let G := Multiplicative ℤ × Multiplicative (ZMod 2)
  let q := MonoidHom.fst (Multiplicative ℤ) (Multiplicative (ZMod 2))
  let x : G := (Multiplicative.ofAdd 1,Multiplicative.ofAdd 0)
  let y : G := (Multiplicative.ofAdd 1,Multiplicative.ofAdd 1)
  have split (t : G) (ht : q t=Multiplicative.ofAdd 1) : complementCondition q.ker (zpowers t) := by
    have qpow (i : ℤ) : q (t^i)=Multiplicative.ofAdd i := by
      rw [map_zpow,ht]
      apply Multiplicative.toAdd.injective
      simp [toAdd_zpow]
    constructor
    · intro g
      let i := (q g).toAdd
      have e : q (g*(t^i)⁻¹)=1 := by rw [map_mul,map_inv,qpow]; exact mul_inv_cancel _
      exact ⟨⟨g*(t^i)⁻¹,e⟩,⟨t^i,zpow_mem_zpowers _ _⟩,inv_mul_cancel_right _ _⟩
    · apply bot_unique
      intro g hg
      obtain ⟨i,rfl⟩ := mem_zpowers_iff.mp hg.2
      have e : q (t^i)=1 := hg.1
      rw [qpow] at e
      have zero : i=0 := congrArg Multiplicative.toAdd e
      rw [zero,zpow_zero]
      exact one_mem _
  refine ⟨⟨QuotientGroup.quotientKerEquivOfSurjective q (fun k => ⟨(k,1),rfl⟩)⟩,
    split x rfl,split y rfl,?_⟩
  rintro ⟨g,e⟩
  have trivial : MulAut.conj g=1 := by
    apply DFunLike.ext
    intro z
    rw [MulAut.conj_apply,mul_comm g z,mul_inv_cancel_right]
    rfl
  change (zpowers x).map (MulAut.conj g).toMonoidHom=zpowers y at e
  rw [trivial] at e
  change (zpowers x).map (MonoidHom.id G)=zpowers y at e
  rw [Subgroup.map_id] at e
  have mem : y∈zpowers x := by simpa using e.symm ▸ mem_zpowers y
  obtain ⟨i,hi⟩ := mem_zpowers_iff.mp mem
  have second := congrArg Prod.snd hi
  change (1 : Multiplicative (ZMod 2))^i=Multiplicative.ofAdd 1 at second
  rw [one_zpow] at second
  exact (by decide : (1 : Multiplicative (ZMod 2))≠Multiplicative.ofAdd 1) second

end

section

open Arche.Lessons.Products.InternalSemidirectProducts

section Exercise18

variable {G : Type*} [Group G] (N H : Subgroup G) [N.Normal]
variable (comp : complementCondition N H)

noncomputable def exercise18FirstCoordinate (g : G) : N :=
  (internalChosenPair N H comp.1 comp.2 g).1

omit [N.Normal] in
theorem exercise18FirstCoordinate_onFactors (n : N) (h : H) :
    exercise18FirstCoordinate N H comp ((n : G)*(h : G)) = n :=
  congrArg Prod.fst (internalChosenPair_ofProduct N H comp.1 comp.2 (n,h))

theorem exercise18TwistingFirstCoordinate (n m : N) (h k : H) :
    exercise18FirstCoordinate N H comp (((n : G)*(h : G))*((m : G)*(k : G))) =
      n*internalConjugationAction N H h m := by
  have move : (((n : G)*(h : G))*((m : G)*(k : G))) =
      ((n*internalConjugationAction N H h m : N) : G)*((h*k : H) : G) := by
    change ((n : G)*(h : G))*((m : G)*(k : G)) =
      (n : G)*((h : G)*(m : G)*(h : G)⁻¹)*((h : G)*(k : G))
    group
  rw [move,exercise18FirstCoordinate_onFactors]

theorem exercise18FirstCoordinateMultiplicativeIff :
    (∀ x y, exercise18FirstCoordinate N H comp (x*y) =
        exercise18FirstCoordinate N H comp x * exercise18FirstCoordinate N H comp y) ↔
      ∀ h m, internalConjugationAction N H h m = m := by
  constructor
  · intro hm h m
    have eq := hm ((1 : N)*(h : G)) ((m : G)*(1 : H))
    rw [exercise18TwistingFirstCoordinate, exercise18FirstCoordinate_onFactors,
        exercise18FirstCoordinate_onFactors,one_mul,one_mul] at eq
    exact eq
  · intro trivial x y
    obtain ⟨n,h,rfl⟩ := comp.1 x
    obtain ⟨m,k,rfl⟩ := comp.1 y
    rw [exercise18TwistingFirstCoordinate, exercise18FirstCoordinate_onFactors,
        exercise18FirstCoordinate_onFactors,trivial]

noncomputable def exercise18ProductIsoWhenTrivial
    (trivial : ∀ h m, internalConjugationAction N H h m = m) : G ≃* N × H where
  toEquiv := internalChosenPair N H comp.1 comp.2
  map_mul' x y := by
    refine Prod.ext ((exercise18FirstCoordinateMultiplicativeIff N H comp).mpr trivial x y) ?_
    exact (internalProjectionByFactorisation N H comp.1 comp.2).map_mul x y

theorem exercise18MultiplicativeIffComplementNormal :
    (∀ x y, exercise18FirstCoordinate N H comp (x*y) =
        exercise18FirstCoordinate N H comp x * exercise18FirstCoordinate N H comp y) ↔ H.Normal := by
  rw [exercise18FirstCoordinateMultiplicativeIff]
  constructor
  · intro trivial
    constructor
    intro k hk g
    obtain ⟨n,h,rfl⟩ := comp.1 g
    have mix : (n : G)*(h*k*(h : G)⁻¹)*(n : G)⁻¹ = h*k*(h : G)⁻¹ := by
      let l : H := ⟨h*k*(h : G)⁻¹,H.mul_mem (H.mul_mem h.property hk) (H.inv_mem h.property)⟩
      have alone : (l : G)*(n : G)*(l : G)⁻¹ = n :=
        congrArg Subtype.val (trivial l n)
      have commute : (l : G)*(n : G) = n*l := (mul_inv_eq_iff_eq_mul.mp alone)
      change (n : G)*(l : G)*(n : G)⁻¹ = l
      rw [← commute,mul_assoc,mul_inv_cancel,mul_one]
    rw [show ((n : G)*(h : G))*k*((n : G)*(h : G))⁻¹ =
        (n : G)*((h : G)*k*(h : G)⁻¹)*(n : G)⁻¹ by group,mix]
    exact H.mul_mem (H.mul_mem h.property hk) (H.inv_mem h.property)
  · intro normal h n
    let : H.Normal := normal
    have commute := Arche.Lessons.Products.InternalDirectProduct.normalFactorsCommuteByCommutator
      N H comp.2 _ n.property _ h.property
    apply Subtype.ext
    change (h : G)*(n : G)*(h : G)⁻¹ = n
    rw [commute.symm.eq, mul_assoc, mul_inv_cancel,mul_one]

theorem exercise18TranspositionWitness :
    let r : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
    let h : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    (r*h)^2=1 ∧ r^2≠1 := by decide

theorem exercise18DiagonalWitness :
    let A := Equiv.Perm (Fin 3)
    let r : A := Equiv.swap 0 1 * Equiv.swap 1 2
    let h : A := Equiv.swap 1 2
    ¬ Commute ((h,h) : A × A) (r,1) := by
  change ¬ (((Equiv.swap 1 2,Equiv.swap 1 2) : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3)) *
      (Equiv.swap 0 1 * Equiv.swap 1 2,1) =
      (Equiv.swap 0 1 * Equiv.swap 1 2,1) * (Equiv.swap 1 2,Equiv.swap 1 2))
  decide

private def exercise18Diagonal (A : Type*) [Group A] : Subgroup (A × A) :=
  ((MonoidHom.id A).prod (MonoidHom.id A)).range

theorem exercise18DiagonalReallyComplement (A : Type*) [Group A] :
    complementCondition (MonoidHom.snd A A).ker (exercise18Diagonal A) := by
  constructor
  · rintro ⟨x,y⟩
    refine ⟨⟨(x*y⁻¹,1),rfl⟩,⟨(y,y),⟨y,rfl⟩⟩,?_⟩
    exact Prod.ext (inv_mul_cancel_right x y) (one_mul y)
  · apply bot_unique
    rintro a ⟨ha,⟨x,rfl⟩⟩
    have one : x=1 := ha
    subst x
    exact Subgroup.one_mem _


end Exercise18

section Exercise19

variable {G : Type*} [Group G] (N H : Subgroup G)

theorem exercise19CentralComplementIsNormal (central : N ≤ Subgroup.center G)
    (comp : complementCondition N H) : N.Normal ∧ H.Normal := by
  constructor
  · constructor
    intro n hn g
    have commute := Subgroup.mem_center_iff.mp (central hn) g
    rw [commute, mul_assoc, mul_inv_cancel, mul_one]
    exact hn
  · constructor
    intro k hk g
    obtain ⟨n,h,rfl⟩ := comp.1 g
    have eq : ((n : G)*(h : G))*k*((n : G)*(h : G))⁻¹ =
        (n : G)*((h : G)*k*(h : G)⁻¹)*(n : G)⁻¹ := by group
    rw [eq, (Subgroup.mem_center_iff.mp (central n.property) _).symm,
      mul_assoc, mul_inv_cancel,mul_one]
    exact H.mul_mem (H.mul_mem h.property hk) (H.inv_mem h.property)

theorem exercise19NoncentralComplementWitness :
    let C := Multiplicative (ZMod 2)
    let P := Equiv.Perm (Fin 3)
    let a : C × P := (1,Equiv.swap 0 1)
    let b : C × P := (1,Equiv.swap 1 2)
    a*b*a⁻¹ ≠ b := by decide

end Exercise19

end

section

section TwoElementAction

variable {N H : Type*} [CommGroup N] [Group H] (φ : H →* MulAut N)
variable (s : H) (ne : s ≠ 1) (sq : s*s=1) (two : ∀ h : H, h=1 ∨ h=s)

def exercise20Norm : N →* N where
  toFun x := x*φ s x
  map_one' := by rw [map_one,mul_one]
  map_mul' x y := by
    rw [map_mul]
    ac_rfl

def exercise20Difference : N →* N where
  toFun x := x*(φ s x)⁻¹
  map_one' := by rw [map_one,inv_one,mul_one]
  map_mul' x y := by
    rw [map_mul,mul_inv_rev]
    ac_rfl

include sq in
theorem exercise20ActionSquare (x : N) : φ s (φ s x) = x := by
  rw [← MulAut.mul_apply, ← map_mul, sq,map_one]
  rfl

include sq in
theorem exercise20DifferenceInNormKernel (x : N) :
    exercise20Difference φ s x ∈ (exercise20Norm φ s).ker := by
  change (x*(φ s x)⁻¹) * φ s (x*(φ s x)⁻¹) = 1
  rw [map_mul,map_inv,exercise20ActionSquare φ s sq]
  group

include sq in
theorem exercise20OutsideSquare (x : N) :
    (⟨x,s⟩ : N ⋊[φ] H)^2 = ⟨exercise20Norm φ s x,1⟩ := by
  rw [pow_two]
  exact SemidirectProduct.ext rfl sq

include ne sq in
theorem exercise20OutsideInvolution (x : N) :
    orderOf (⟨x,s⟩ : N ⋊[φ] H) = 2 ↔ x ∈ (exercise20Norm φ s).ker := by
  constructor
  · intro order
    have eq : (⟨x,s⟩ : N ⋊[φ] H)^2=1 := order ▸ pow_orderOf_eq_one _
    rw [exercise20OutsideSquare φ s sq] at eq
    exact congrArg SemidirectProduct.left eq
  · intro hx
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    apply orderOf_eq_prime
    · rw [exercise20OutsideSquare φ s sq]
      exact SemidirectProduct.ext hx rfl
    · exact fun eq => ne (congrArg SemidirectProduct.right eq)

private def exercise20CrossedCandidate [DecidableEq H] (x : N) (h : H) : N :=
  if h=1 then 1 else x

include ne sq two in
private theorem exercise20CandidateCrossed [DecidableEq H] (x : (exercise20Norm φ s).ker) :
    isCrossed φ (exercise20CrossedCandidate x.val) := by
  intro h k
  rcases two h with hh | hh <;> rcases two k with hk | hk
  · simp [hh,hk,exercise20CrossedCandidate]
  · simp [hh,hk,exercise20CrossedCandidate]
  · simp [hh,hk,exercise20CrossedCandidate]
  · have eq : x.val*φ s x.val=1 := x.property
    simpa [hh,hk,exercise20CrossedCandidate,sq,ne] using eq.symm

/-- A crossed homomorphism on C₂ is fixed by the value at its nonidentity element. -/
noncomputable def exercise20CrossedEvaluation :
    crossedHomomorphisms φ ≃* (exercise20Norm φ s).ker := by
  classical
  refine
    { toFun := fun d => ⟨d.val s,?_⟩
      invFun := fun x => ⟨exercise20CrossedCandidate x.val,exercise20CandidateCrossed φ s ne sq two x⟩
      left_inv := ?_
      right_inv := ?_
      map_mul' := fun _ _ => rfl }
  · have cross : isCrossed φ d.val := d.property
    have eq := cross s s
    rw [sq,crossedAtOne φ cross] at eq
    exact eq.symm
  · intro d
    apply Subtype.ext
    funext h
    change exercise20CrossedCandidate (d.val s) h = d.val h
    rcases two h with hh | hh
    · rw [hh,crossedAtOne φ d.property]
      simp [exercise20CrossedCandidate]
    · rw [hh]
      simp [exercise20CrossedCandidate,ne]
  · intro x
    apply Subtype.ext
    change exercise20CrossedCandidate x.val s = x.val
    simp [exercise20CrossedCandidate,ne]

theorem exercise20PrincipalEvaluatesToDifference (x : N) :
    ((exercise20CrossedEvaluation φ s ne sq two) (crossedPrincipalHom φ x) : N) =
      exercise20Difference φ s x := rfl

noncomputable def exercise20PrincipalRangeEvaluates :
    (crossedPrincipalHom φ).range ≃* (exercise20Difference φ s).range := by
  let e := exercise20CrossedEvaluation φ s ne sq two
  let f : (crossedPrincipalHom φ).range →* (exercise20Difference φ s).range :=
    { toFun := fun p => ⟨(e p.val).val,by
        obtain ⟨n,eq⟩ := p.property
        exact ⟨n,(exercise20PrincipalEvaluatesToDifference φ s ne sq two n).symm.trans
          (congrArg (fun y => (e y).val) eq)⟩⟩
      map_one' := Subtype.ext (congrArg (fun x : (exercise20Norm φ s).ker => x.val) e.map_one)
      map_mul' := fun p q => Subtype.ext (congrArg (fun x : (exercise20Norm φ s).ker => x.val) (e.map_mul p.val q.val)) }
  refine MulEquiv.ofBijective f ⟨?_,?_⟩
  · intro a b eq
    exact Subtype.ext (e.injective (Subtype.ext (congrArg (fun x : (exercise20Difference φ s).range => x.val) eq)))
  · rintro ⟨_,⟨n,rfl⟩⟩
    exact ⟨⟨crossedPrincipalHom φ n,⟨n,rfl⟩⟩,
      Subtype.ext (exercise20PrincipalEvaluatesToDifference φ s ne sq two n)⟩

include ne sq two in
theorem exercise20Counts [Finite N] :
    Nat.card (crossedHomomorphisms φ) = Nat.card (exercise20Norm φ s).ker ∧
    Nat.card ((crossedHomomorphisms φ) ⧸ (crossedPrincipalHom φ).range) =
      Nat.card (exercise20Norm φ s).ker / Nat.card (exercise20Difference φ s).range := by
  have families := Nat.card_congr (exercise20CrossedEvaluation φ s ne sq two).toEquiv
  have principals := Nat.card_congr (exercise20PrincipalRangeEvaluates φ s ne sq two).toEquiv
  have index := Subgroup.card_eq_card_quotient_mul_card_subgroup (crossedPrincipalHom φ).range
  let : Finite (crossedHomomorphisms φ) :=
    Finite.of_injective _ (exercise20CrossedEvaluation φ s ne sq two).injective
  refine ⟨families,?_⟩
  rw [← families, ← principals, index, Nat.mul_div_cancel _ Nat.card_pos]

include sq in
theorem exercise20OddActionSplits (cop : (Nat.card N).Coprime 2) (x : N) :
    ∃! p : N × N, φ s p.1 = p.1 ∧ φ s p.2 = p.2⁻¹ ∧ p.1*p.2=x := by
  let root : N ≃ N := powCoprime cop
  let a := root.symm (exercise20Norm φ s x)
  let b := root.symm (exercise20Difference φ s x)
  have aSquare : a^2 = x*φ s x := root.apply_symm_apply _
  have bSquare : b^2 = x*(φ s x)⁻¹ := root.apply_symm_apply _
  have unitary : φ s (φ s x) = x := exercise20ActionSquare φ s sq x
  have fix : φ s a = a := by
    apply root.injective
    change (φ s a)^2 = a^2
    rw [← map_pow,aSquare,map_mul,unitary,mul_comm]
  have invert : φ s b = b⁻¹ := by
    apply root.injective
    change (φ s b)^2 = (b⁻¹)^2
    rw [← map_pow,inv_pow,bSquare,map_mul,map_inv,unitary,mul_inv_rev,inv_inv]
  refine ⟨(a,b),⟨fix,invert,?_⟩,?_⟩
  · apply root.injective
    change (a*b)^2=x^2
    rw [mul_pow,aSquare,bSquare]
    calc
      x*(φ s x)*(x*(φ s x)⁻¹) = (x*x)*(φ s x*(φ s x)⁻¹) := by ac_rfl
      _ = x^2 := by rw [mul_inv_cancel,mul_one,pow_two]
  · rintro ⟨u,v⟩ ⟨hu,hv,uv⟩
    change φ s u=u at hu
    change φ s v=v⁻¹ at hv
    change u*v=x at uv
    apply Prod.ext
    · apply root.injective
      change u^2=a^2
      rw [aSquare,← uv,map_mul,hu,hv,pow_two]
      symm
      calc
        (u*v)*(u*v⁻¹) = (u*u)*(v*v⁻¹) := by ac_rfl
        _ = u*u := by rw [mul_inv_cancel,mul_one]
    · apply root.injective
      change v^2=b^2
      rw [bSquare,← uv,map_mul,hu,hv,pow_two,mul_inv_rev,inv_inv]
      symm
      calc
        (u*v)*(v*u⁻¹) = (v*v)*(u*u⁻¹) := by ac_rfl
        _ = v*v := by rw [mul_inv_cancel,mul_one]

include sq in
theorem exercise20OddEveryNormKernelPointPrincipal (cop : (Nat.card N).Coprime 2) :
    (exercise20Norm φ s).ker = (exercise20Difference φ s).range := by
  apply le_antisymm ?_ (fun _ ⟨x,eq⟩ => eq ▸ exercise20DifferenceInNormKernel φ s sq x)
  intro x hx
  let root : N ≃ N := powCoprime cop
  let v := root.symm x
  have square : v^2=x := root.apply_symm_apply x
  have alphaX : φ s x = x⁻¹ := eq_inv_of_mul_eq_one_right hx
  have invert : φ s v = v⁻¹ := by
    apply root.injective
    change (φ s v)^2=(v⁻¹)^2
    rw [← map_pow,inv_pow,square,alphaX]
  refine ⟨v,?_⟩
  change v*(φ s v)⁻¹=x
  rw [invert,inv_inv,← pow_two,square]

end TwoElementAction

section ConcreteCounts

private def exercise20ScalarKernel (n : ℕ) [NeZero n] (t : ZMod n) : Finset (ZMod n) :=
  Finset.univ.filter (fun x => x+t*x=0)

private def exercise20ScalarImages (n : ℕ) [NeZero n] (t : ZMod n) : Finset (ZMod n) :=
  Finset.univ.image (fun x => x-t*x)

theorem exercise20ScalarCounts :
    (exercise20ScalarKernel 4 1).card=2 ∧ (exercise20ScalarImages 4 1).card=1 ∧
    (exercise20ScalarKernel 4 3).card=4 ∧ (exercise20ScalarImages 4 3).card=2 ∧
    (exercise20ScalarKernel 8 1).card=2 ∧ (exercise20ScalarImages 8 1).card=1 ∧
    (exercise20ScalarKernel 8 3).card=4 ∧ (exercise20ScalarImages 8 3).card=4 ∧
    (exercise20ScalarKernel 8 5).card=2 ∧ (exercise20ScalarImages 8 5).card=2 ∧
    (exercise20ScalarKernel 8 7).card=8 ∧ (exercise20ScalarImages 8 7).card=4 := by decide

private abbrev Exercise20Klein := ZMod 2 × ZMod 2

private def exercise20KleinActions (i : Fin 4) (p : Exercise20Klein) : Exercise20Klein :=
  ![p, (p.2,p.1), (p.1+p.2,p.2), (p.1,p.1+p.2)] i

private def exercise20KleinKernel (i : Fin 4) : Finset Exercise20Klein :=
  Finset.univ.filter (fun p => p+exercise20KleinActions i p=0)

private def exercise20KleinImages (i : Fin 4) : Finset Exercise20Klein :=
  Finset.univ.image (fun p => p-exercise20KleinActions i p)

theorem exercise20KleinCounts :
    (exercise20KleinKernel 0).card=4 ∧ (exercise20KleinImages 0).card=1 ∧
    ∀ i : Fin 4, i≠0 → (exercise20KleinKernel i).card=2 ∧ (exercise20KleinImages i).card=2 := by decide

private abbrev Exercise20C2 := Multiplicative (ZMod 2)
private def exercise20Generator : Exercise20C2 := Multiplicative.ofAdd 1

private theorem exercise20GeneratorNe : exercise20Generator ≠ 1 := by decide
private theorem exercise20GeneratorSq : exercise20Generator * exercise20Generator = 1 := by decide
private theorem exercise20TwoElements : ∀ h : Exercise20C2, h=1 ∨ h=exercise20Generator := by decide

private def exercise20Action {M : Type*} [Group M] (α : MulAut M) (sq : α*α=1) :
    Exercise20C2 →* MulAut M where
  toFun h := if h=1 then 1 else α
  map_one' := by simp
  map_mul' h k := by
    rcases exercise20TwoElements h with hh | hh <;> rcases exercise20TwoElements k with hk | hk
    · simp [hh,hk]
    · simp [hh,hk]
    · simp [hh,hk]
    · simp [hh,hk,exercise20GeneratorSq,exercise20GeneratorNe,sq]

private theorem exercise20ActionAtGenerator {M : Type*} [Group M] (α : MulAut M) (sq : α*α=1) :
    exercise20Action α sq exercise20Generator = α := by simp [exercise20Action,exercise20GeneratorNe]

private def exercise20KleinAut (i : Fin 4) : MulAut (Multiplicative Exercise20Klein) where
  toFun p := Multiplicative.ofAdd (exercise20KleinActions i p.toAdd)
  invFun p := Multiplicative.ofAdd (exercise20KleinActions i p.toAdd)
  left_inv p := (by decide : ∀ (j : Fin 4) (q : Exercise20Klein),
    exercise20KleinActions j (exercise20KleinActions j q) = q) i p.toAdd
  right_inv p := (by decide : ∀ (j : Fin 4) (q : Exercise20Klein),
    exercise20KleinActions j (exercise20KleinActions j q) = q) i p.toAdd
  map_mul' p q := (by decide : ∀ (j : Fin 4) (p q : Exercise20Klein),
    exercise20KleinActions j (p+q) = exercise20KleinActions j p + exercise20KleinActions j q) i p.toAdd q.toAdd

private theorem exercise20KleinAutSq (i : Fin 4) :
    exercise20KleinAut i * exercise20KleinAut i = 1 := by
  apply MulEquiv.ext
  intro p
  exact (by decide : ∀ (j : Fin 4) (q : Exercise20Klein),
    exercise20KleinActions j (exercise20KleinActions j q) = q) i p.toAdd

theorem exercise20AllInvolutiveKleinActions (α : MulAut (Multiplicative Exercise20Klein))
    (sq : α*α=1) : ∃ i : Fin 4, α = exercise20KleinAut i := by
  have check : ∀ f : Equiv.Perm Exercise20Klein,
      (∀ a b, f (a+b)=f a+f b) → (∀ a, f (f a)=a) →
      ∃ i : Fin 4, ∀ a, f a=exercise20KleinActions i a := by decide
  let f : Equiv.Perm Exercise20Klein := α.toEquiv
  have sqAt (p : Exercise20Klein) : f (f p)=p :=
    congrArg (fun g : MulAut (Multiplicative Exercise20Klein) => (g p).toAdd) sq
  obtain ⟨i,eq⟩ := check f (fun p q => α.map_mul p q) sqAt
  exact ⟨i,MulEquiv.ext (fun p => eq p.toAdd)⟩

private def exercise20ScalarAut (n : ℕ) [NeZero n] (t : ZMod n) (sq : t*t=1) :
    MulAut (Multiplicative (ZMod n)) where
  toFun x := Multiplicative.ofAdd (t*x.toAdd)
  invFun x := Multiplicative.ofAdd (t*x.toAdd)
  left_inv x := show t*(t*x.toAdd)=x.toAdd by rw [← mul_assoc,sq,one_mul]
  right_inv x := show t*(t*x.toAdd)=x.toAdd by rw [← mul_assoc,sq,one_mul]
  map_mul' x y := mul_add t x.toAdd y.toAdd

private theorem exercise20ScalarAutSq (n : ℕ) [NeZero n] (t : ZMod n) (sq : t*t=1) :
    exercise20ScalarAut n t sq * exercise20ScalarAut n t sq = 1 := by
  ext p
  change t*(t*p.toAdd)=p.toAdd
  rw [← mul_assoc,sq,one_mul]

private theorem exercise20CycleTotals (n : ℕ) [NeZero n] (t : ZMod n) (sq : t*t=1) :
    let a := exercise20Action (exercise20ScalarAut n t sq) (exercise20ScalarAutSq n t sq)
    Nat.card (crossedHomomorphisms a) = (exercise20ScalarKernel n t).card ∧
    Nat.card ((crossedHomomorphisms a) ⧸ (crossedPrincipalHom a).range) =
      (exercise20ScalarKernel n t).card / (exercise20ScalarImages n t).card := by
  dsimp only
  let a := exercise20Action (exercise20ScalarAut n t sq) (exercise20ScalarAutSq n t sq)
  have gen : a exercise20Generator = exercise20ScalarAut n t sq := exercise20ActionAtGenerator _ _
  have K : (↑((exercise20Norm a exercise20Generator).ker) : Set (Multiplicative (ZMod n))) =
      (↑(exercise20ScalarKernel n t) : Set (ZMod n)) := by
    ext x
    change x * a exercise20Generator x = 1 ↔ x ∈ exercise20ScalarKernel n t
    rw [gen]
    change x.toAdd+t*x.toAdd=0 ↔ x.toAdd ∈ exercise20ScalarKernel n t
    simp only [exercise20ScalarKernel,Finset.mem_filter,Finset.mem_univ,true_and]
  have R : (↑((exercise20Difference a exercise20Generator).range) : Set (Multiplicative (ZMod n))) =
      (↑(exercise20ScalarImages n t) : Set (ZMod n)) := by
    ext x
    change (∃ y, y*(a exercise20Generator y)⁻¹ = x) ↔ x ∈ exercise20ScalarImages n t
    rw [gen]
    change (∃ y : ZMod n, y + -(t*y) = x.toAdd) ↔ x.toAdd ∈ exercise20ScalarImages n t
    rw [exercise20ScalarImages,Finset.mem_image]
    simp only [Finset.mem_univ,true_and,sub_eq_add_neg]
  have sizes := exercise20Counts a exercise20Generator exercise20GeneratorNe exercise20GeneratorSq exercise20TwoElements
  have nk : Nat.card (exercise20Norm a exercise20Generator).ker = (exercise20ScalarKernel n t).card :=
    (congrArg (fun S : Set (ZMod n) => S.ncard) K).trans (Set.ncard_coe_finset _)
  have nr : Nat.card (exercise20Difference a exercise20Generator).range = (exercise20ScalarImages n t).card :=
    (congrArg (fun S : Set (ZMod n) => S.ncard) R).trans (Set.ncard_coe_finset _)
  rw [nk,nr] at sizes
  exact sizes

private theorem exercise20KleinTotals (i : Fin 4) :
    let a := exercise20Action (exercise20KleinAut i) (exercise20KleinAutSq i)
    Nat.card (crossedHomomorphisms a) = (exercise20KleinKernel i).card ∧
    Nat.card ((crossedHomomorphisms a) ⧸ (crossedPrincipalHom a).range) =
      (exercise20KleinKernel i).card / (exercise20KleinImages i).card := by
  dsimp only
  let a := exercise20Action (exercise20KleinAut i) (exercise20KleinAutSq i)
  have gen : a exercise20Generator = exercise20KleinAut i := exercise20ActionAtGenerator _ _
  have K : (↑((exercise20Norm a exercise20Generator).ker) : Set (Multiplicative Exercise20Klein)) =
      (↑(exercise20KleinKernel i) : Set Exercise20Klein) := by
    ext x
    change x * a exercise20Generator x = 1 ↔ x ∈ exercise20KleinKernel i
    rw [gen]
    change x.toAdd + exercise20KleinActions i x.toAdd=0 ↔ x.toAdd ∈ exercise20KleinKernel i
    simp only [exercise20KleinKernel,Finset.mem_filter,Finset.mem_univ,true_and]
  have R : (↑((exercise20Difference a exercise20Generator).range) : Set (Multiplicative Exercise20Klein)) =
      (↑(exercise20KleinImages i) : Set Exercise20Klein) := by
    ext x
    change (∃ y, y*(a exercise20Generator y)⁻¹ = x) ↔ x ∈ exercise20KleinImages i
    rw [gen]
    change (∃ y : Exercise20Klein, y + -(exercise20KleinActions i y) = x.toAdd) ↔
      x.toAdd ∈ exercise20KleinImages i
    rw [exercise20KleinImages,Finset.mem_image]
    simp only [Finset.mem_univ,true_and,sub_eq_add_neg]
  have sizes := exercise20Counts a exercise20Generator exercise20GeneratorNe exercise20GeneratorSq exercise20TwoElements
  have nk : Nat.card (exercise20Norm a exercise20Generator).ker = (exercise20KleinKernel i).card :=
    (congrArg (fun S : Set Exercise20Klein => S.ncard) K).trans (Set.ncard_coe_finset _)
  have nr : Nat.card (exercise20Difference a exercise20Generator).range = (exercise20KleinImages i).card :=
    (congrArg (fun S : Set Exercise20Klein => S.ncard) R).trans (Set.ncard_coe_finset _)
  rw [nk,nr] at sizes
  exact sizes

private noncomputable def exercise20CardPair {M : Type*} [CommGroup M] (a : Exercise20C2 →* MulAut M) : ℕ × ℕ :=
  (Nat.card (crossedHomomorphisms a), Nat.card ((crossedHomomorphisms a) ⧸ (crossedPrincipalHom a).range))

private noncomputable def exercise20ScalarCardPair (n : ℕ) [NeZero n] (t : ZMod n) (sq : t*t=1) : ℕ × ℕ :=
  exercise20CardPair (exercise20Action (exercise20ScalarAut n t sq) (exercise20ScalarAutSq n t sq))

private theorem exercise20ScalarCardPair_eq (n : ℕ) [NeZero n] (t : ZMod n) (sq : t*t=1) :
    exercise20ScalarCardPair n t sq =
      ((exercise20ScalarKernel n t).card, (exercise20ScalarKernel n t).card / (exercise20ScalarImages n t).card) :=
  Prod.ext (exercise20CycleTotals n t sq).1 (exercise20CycleTotals n t sq).2

theorem exercise20CyclicTable :
    exercise20ScalarCardPair 4 1 (by decide) = (2,2) ∧
    exercise20ScalarCardPair 4 3 (by decide) = (4,2) ∧
    exercise20ScalarCardPair 8 1 (by decide) = (2,2) ∧
    exercise20ScalarCardPair 8 3 (by decide) = (4,1) ∧
    exercise20ScalarCardPair 8 5 (by decide) = (2,1) ∧
    exercise20ScalarCardPair 8 7 (by decide) = (8,2) := by
  simp only [exercise20ScalarCardPair_eq]
  decide

theorem exercise20KleinTable (i : Fin 4) :
    exercise20CardPair (exercise20Action (exercise20KleinAut i) (exercise20KleinAutSq i)) =
      if i=0 then (4,4) else (2,1) := by
  have counts := exercise20KleinTotals i
  have both : exercise20CardPair (exercise20Action (exercise20KleinAut i) (exercise20KleinAutSq i)) =
      ((exercise20KleinKernel i).card,(exercise20KleinKernel i).card/(exercise20KleinImages i).card) :=
    Prod.ext counts.1 counts.2
  rw [both]
  exact (by decide : ∀ j : Fin 4,
    ((exercise20KleinKernel j).card,(exercise20KleinKernel j).card/(exercise20KleinImages j).card) =
      if j=0 then (4,4) else (2,1)) i

end ConcreteCounts

end

end Arche.Lessons.Products.ComplementsAndSplitting
