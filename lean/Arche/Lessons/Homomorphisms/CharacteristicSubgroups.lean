import Mathlib
import Arche.Lessons.Cosets.NormalSubgroups
import Arche.Lessons.Cosets.CentreAndCentralisers
import Arche.Lessons.Cosets.Conjugation
import Arche.Lessons.Homomorphisms.MapsFromCyclic
import Arche.Lessons.Homomorphisms.AutOfCyclic
import Arche.Lessons.Homomorphisms.Automorphisms
import Arche.Lessons.Homomorphisms.KernelsAndProjections
import Arche.Lessons.Homomorphisms.FirstIsomorphism
import Arche.Lessons.Homomorphisms.SecondIsomorphism

namespace Arche.Lessons.Homomorphisms.CharacteristicSubgroups

open Subgroup
open Arche.Lessons.Homomorphisms.Automorphisms
open Arche.Lessons.Homomorphisms.KernelsAndProjections
open Arche.Lessons.Homomorphisms.FirstIsomorphism
open scoped Pointwise

section Characteristic

variable {G : Type*} [Group G]

def characteristicByInclusion (H : Subgroup G) : Prop :=
  ∀ f : MulAut G, H.map f.toMonoidHom ≤ H

def fullyInvariantByInclusion (H : Subgroup G) : Prop :=
  ∀ f : G →* G, H.map f ≤ H

-- characteristic-equivalent-forms.proof-apply-to-the-inverse
theorem characteristicByImageEquality (H : Subgroup G) :
    characteristicByInclusion H ↔ ∀ f : MulAut G, H.map f.toMonoidHom = H := by
  constructor
  · intro all f
    apply le_antisymm (all f)
    intro x hx
    refine ⟨f.symm x,?_,f.apply_symm_apply x⟩
    exact all f.symm ⟨x,hx,rfl⟩
  · intro all f
    exact (all f).le

noncomputable def restrictAutomorphismPreservingSubgroup (H : Subgroup G)
    (f : MulAut G) (equal : H.map f.toMonoidHom = H) : MulAut H := by
  let g : H →* H :=
    (f.toMonoidHom.comp H.subtype).codRestrict H fun x => by
      have mem : f x ∈ H.map f.toMonoidHom := ⟨x,x.property,rfl⟩
      exact (congrArg (fun K : Subgroup G => f x ∈ K) equal).mp mem
  refine MulEquiv.ofBijective g ⟨?_,?_⟩
  · intro x y he
    exact Subtype.ext (f.injective (congrArg (fun x : H => x.val) he))
  · rintro ⟨x,hx⟩
    have inImage : x ∈ H.map f.toMonoidHom := equal.symm ▸ hx
    obtain ⟨y,hy,eq⟩ := inImage
    exact ⟨⟨y,hy⟩,Subtype.ext eq⟩

theorem restrictAutomorphismPreservingSubgroup_apply (H : Subgroup G)
    (f : MulAut G) (equal : H.map f.toMonoidHom = H) (x : H) :
    (restrictAutomorphismPreservingSubgroup H f equal x).val = f x := rfl

theorem characteristicByRestrictions (H : Subgroup G) :
    characteristicByInclusion H ↔ (∀ f : MulAut G, ∃ r : MulAut H, ∀ h : H, r h = f h) := by
  constructor
  · intro char f
    exact ⟨restrictAutomorphismPreservingSubgroup H f ((characteristicByImageEquality H).mp char f),
      restrictAutomorphismPreservingSubgroup_apply H f _⟩
  · intro all f
    obtain ⟨r,rep⟩ := all f
    rintro y ⟨x,hx,rfl⟩
    change f x ∈ H
    rw [← rep ⟨x,hx⟩]
    exact (r ⟨x,hx⟩).property

theorem finiteInvariantSubgroupByOneAutomorphism (H : Subgroup G) [Finite H]
    (f : MulAut G) (stable : H.map f.toMonoidHom ≤ H) : H.map f.toMonoidHom = H := by
  let i : H → H := fun x => ⟨f x,stable ⟨x,x.property,rfl⟩⟩
  have inj : Function.Injective i :=
    fun _ _ he => Subtype.ext (f.injective (congrArg (fun x : H => x.val) he))
  let := Fintype.ofFinite H
  have onto := Finite.injective_iff_surjective.mp inj
  apply le_antisymm stable
  intro x hx
  obtain ⟨y,he⟩ := onto ⟨x,hx⟩
  exact ⟨y,y.property,congrArg (fun x : H => x.val) he⟩

-- characteristic-implies-normal.proof-conjugations-are-automorphisms
theorem characteristicImpliesNormalByConjugation (H : Subgroup G)
    (char : characteristicByInclusion H) : H.Normal := by
  constructor
  intro x hx g
  have stable := (characteristicByImageEquality H).mp char (conjugationAutomorphism g)
  change conjugationAutomorphism g x ∈ H
  rw [← stable]
  exact ⟨x,hx,rfl⟩

private theorem fixedMiddleMovesCharacteristicSubgroup (H K : Subgroup G) (inc : H ≤ K)
    (char : characteristicByInclusion (H.subgroupOf K)) (f : MulAut G)
    (fixed : K.map f.toMonoidHom = K) : H.map f.toMonoidHom = H := by
  let r := restrictAutomorphismPreservingSubgroup K f fixed
  have stable := (characteristicByImageEquality (H.subgroupOf K)).mp char r
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    have mem : r ⟨y,inc hy⟩ ∈ (H.subgroupOf K).map r.toMonoidHom := ⟨⟨y,inc hy⟩,hy,rfl⟩
    rw [stable] at mem
    exact mem
  · intro hx
    have mem : (⟨x,inc hx⟩ : K) ∈ (H.subgroupOf K).map r.toMonoidHom := stable.symm ▸ hx
    obtain ⟨y,hy,e⟩ := mem
    exact ⟨y,hy,congrArg (fun a : K => a.val) e⟩

-- characteristic-transitive.proof-restrict-to-the-middle
theorem characteristicIsTransitiveByRestriction (H K : Subgroup G) (inc : H ≤ K)
    (hChar : characteristicByInclusion (H.subgroupOf K)) (kChar : characteristicByInclusion K) :
    characteristicByInclusion H := by
  apply (characteristicByImageEquality H).mpr
  intro f
  exact fixedMiddleMovesCharacteristicSubgroup H K inc hChar f ((characteristicByImageEquality K).mp kChar f)

private theorem normalFixedUnderConjugation (K : Subgroup G) (norm : K.Normal) (g : G) :
    K.map (conjugationAutomorphism g).toMonoidHom = K := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact norm.conj_mem y hy g
  · intro hx
    exact ⟨(conjugationAutomorphism g).symm x,
      by rw [← MulAut.inv_apply,conjugationInverse]; exact norm.conj_mem x hx g⁻¹,
      (conjugationAutomorphism g).apply_symm_apply x⟩

-- characteristic-in-normal.proof-restrict-a-conjugation
theorem characteristicInNormalByRestrictingConjugation (H K : Subgroup G) (inc : H ≤ K)
    (hChar : characteristicByInclusion (H.subgroupOf K)) (kNorm : K.Normal) : H.Normal := by
  constructor
  intro x hx g
  have fixed := fixedMiddleMovesCharacteristicSubgroup H K inc hChar
    (conjugationAutomorphism g) (normalFixedUnderConjugation K kNorm g)
  change conjugationAutomorphism g x ∈ H
  rw [← fixed]
  exact ⟨x,hx,rfl⟩

theorem fullyInvariantSubgroupsAreCharacteristic (H : Subgroup G)
    (fully : fullyInvariantByInclusion H) : characteristicByInclusion H :=
  fun f => fully f.toMonoidHom

theorem fullyInvariantIsTransitiveByRestriction (H K : Subgroup G) (inc : H ≤ K)
    (hFully : fullyInvariantByInclusion (H.subgroupOf K)) (kFully : fullyInvariantByInclusion K) :
    fullyInvariantByInclusion H := by
  intro f
  let r : K →* K := (f.comp K.subtype).codRestrict K fun x => kFully f ⟨x,x.property,rfl⟩
  rintro _ ⟨x,hx,rfl⟩
  exact hFully r ⟨⟨x,inc hx⟩,hx,rfl⟩

-- centre-characteristic.proof-push-the-property
theorem surjectiveEndomorphismPreservesCentreByCommuting (f : G →* G) (onto : Function.Surjective f) :
    (center G).map f ≤ center G := by
  rintro _ ⟨z,hz,rfl⟩
  apply Subgroup.mem_center_iff.mpr
  intro y
  obtain ⟨x,rfl⟩ := onto y
  rw [← map_mul,← map_mul,Subgroup.mem_center_iff.mp hz x]

theorem uniqueIsomorphismTypeCharacteristic (H : Subgroup G)
    (unique : ∀ K : Subgroup G, Nonempty (H ≃* K) → K = H) : characteristicByInclusion H := by
  apply (characteristicByImageEquality H).mpr
  intro f
  exact unique (H.map f.toMonoidHom) ⟨Subgroup.equivMapOfInjective H f.toMonoidHom f.injective⟩

theorem uniqueCardinalityCharacteristic (H : Subgroup G)
    (unique : ∀ K : Subgroup G, Cardinal.mk K = Cardinal.mk H → K = H) : characteristicByInclusion H := by
  apply uniqueIsomorphismTypeCharacteristic H
  rintro K ⟨e⟩
  exact unique K (Cardinal.mk_congr e.symm.toEquiv)

theorem powerRootsIfSubgroupFullyInvariant (H : Subgroup G) (m : ℤ)
    (roots : ∀ x : G, x ∈ H ↔ x^m = 1) : fullyInvariantByInclusion H := by
  intro f
  rintro _ ⟨x,hx,rfl⟩
  apply (roots _).mpr
  rw [← map_zpow,(roots x).mp hx,map_one]

-- centre-characteristic.proof-kernel-of-conjugation
theorem centreCharacteristicByKernel : characteristicByInclusion (center G) := by
  intro f
  rintro _ ⟨z,hz,rfl⟩
  rw [← conjugationKernel] at hz ⊢
  have trivial : conjugationAutomorphism z = 1 := hz
  change conjugationAutomorphism (f z) = 1
  rw [← conjugatingAConjugation,trivial,mul_one,mul_inv_cancel]

-- power-subgroup-fully-invariant.proof-generators-to-generators
def powerGeneratedSubgroup (G : Type*) [Group G] (m : ℤ) : Subgroup G :=
  closure (Set.range fun x : G => x^m)

theorem powerGeneratedSubgroupFullyInvariant (m : ℤ) : fullyInvariantByInclusion (powerGeneratedSubgroup G m) := by
  intro f
  apply Subgroup.map_le_iff_le_comap.mpr
  change Subgroup.closure _ ≤ _
  rw [Subgroup.closure_le]
  rintro _ ⟨x,rfl⟩
  change f (x^m) ∈ powerGeneratedSubgroup G m
  rw [map_zpow]
  exact subset_closure ⟨f x,rfl⟩

end Characteristic

section

open Subgroup
open Arche.Lessons.Homomorphisms.KernelsAndProjections
open Arche.Lessons.Homomorphisms.FirstIsomorphism
open Arche.Lessons.Homomorphisms.SecondIsomorphism

section Hall

variable {G : Type*} [Group G] [Finite G]

omit [Finite G] in
private theorem elementOfSubgroupToItsCardPower (H : Subgroup G) (x : G) (hx : x ∈ H) :
    x^(Nat.card H) = 1 :=
  congrArg (fun y : H => y.val) (pow_card_eq_one' (x := (⟨x,hx⟩ : H)))

-- normal-hall-characteristic.proof-order-in-the-quotient
omit [Finite G] in
theorem hallMembershipByOrderOfCoset (H : Subgroup G) [H.Normal]
    (cop : (Nat.card H).Coprime H.index) (x : G) : x ∈ H ↔ x^(Nat.card H) = 1 := by
  constructor
  · exact elementOfSubgroupToItsCardPower H x
  · intro hx
    let π := canonicalProjection H
    have pow : (π x)^(Nat.card H) = 1 := by rw [← map_pow,hx,map_one]
    have dm := orderOf_dvd_iff_pow_eq_one.mpr pow
    have dn := orderOf_dvd_natCard (π x)
    change orderOf (π x) ∣ H.index at dn
    have exactOne : orderOf (π x) = 1 := Nat.dvd_one.mp (cop ▸ Nat.dvd_gcd dm dn)
    have kernel : x ∈ π.ker := orderOf_eq_one_iff.mp exactOne
    rw [canonicalProjection_kernel] at kernel
    exact kernel

omit [Finite G] in
theorem hallContainsSmallerByElementPowers (H K : Subgroup G) [H.Normal]
    (cop : (Nat.card H).Coprime H.index) (d : Nat.card K ∣ Nat.card H) : K ≤ H := by
  intro x hx
  obtain ⟨t,eq⟩ := d
  apply (hallMembershipByOrderOfCoset H cop x).mpr
  rw [eq,pow_mul,elementOfSubgroupToItsCardPower K x hx,one_pow]

private theorem sameCardinalityOfNestedFiniteSubgroups {H K : Subgroup G}
    (inc : K ≤ H) (same : Nat.card K = Nat.card H) : K = H := by
  have onto := ((Nat.bijective_iff_injective_and_card (Subgroup.inclusion inc)).mpr
    ⟨Subgroup.inclusion_injective inc,same⟩).surjective
  apply le_antisymm inc
  intro x hx
  obtain ⟨y,e⟩ := onto ⟨x,hx⟩
  have value : y.val = x := congrArg (fun y : H => y.val) e
  exact value ▸ y.property

theorem normalHallUniqueOfOrder (H K : Subgroup G) [H.Normal]
    (cop : (Nat.card H).Coprime H.index) (same : Nat.card K = Nat.card H) : K = H :=
  sameCardinalityOfNestedFiniteSubgroups (hallContainsSmallerByElementPowers H K cop (same ▸ dvd_rfl)) same

theorem normalHallCharacteristicByUniqueness (H : Subgroup G) [H.Normal]
    (cop : (Nat.card H).Coprime H.index) : characteristicByInclusion H := by
  apply (characteristicByImageEquality H).mpr
  intro f
  apply normalHallUniqueOfOrder H _ cop
  exact (Nat.card_congr (Subgroup.equivMapOfInjective H f.toMonoidHom f.injective).toEquiv).symm

-- normal-hall-characteristic.proof-image-in-the-quotient
omit [Finite G] in
theorem hallContainsSmallerByImageOrder (H K : Subgroup G) [H.Normal]
    (cop : (Nat.card H).Coprime H.index) (d : Nat.card K ∣ Nat.card H) : K ≤ H := by
  let π := restrictedProjection (K ⊔ H) H
  let J := (restrictedProjection K H).range
  let ontoJ : (K ⊔ H : Subgroup G) ⧸ H.subgroupOf (K ⊔ H) ≃* J :=
    ((QuotientGroup.quotientMulEquivOfEq (restrictedProjectionKernel (K ⊔ H) H).symm).trans
      (firstIsoByChecking π)).trans (MulEquiv.subgroupCongr (sameRestrictedImageOnProduct K H))
  let diamond := (secondIsoByRestriction K H).trans ontoJ
  have dm : Nat.card J ∣ Nat.card H := by
    have size := Nat.card_congr diamond.toEquiv
    have divides := (H.subgroupOf K).index_dvd_card
    change Nat.card (K ⧸ H.subgroupOf K) ∣ Nat.card K at divides
    rw [size] at divides
    exact divides.trans d
  have dn : Nat.card J ∣ H.index := J.card_subgroup_dvd_card
  have one : Nat.card J = 1 := Nat.dvd_one.mp (cop ▸ Nat.dvd_gcd dm dn)
  have trivial : J = ⊥ := Subgroup.eq_bot_of_card_eq J one
  intro x hx
  have inImage : canonicalProjection H x ∈ J := ⟨⟨x,hx⟩,rfl⟩
  rw [trivial] at inImage
  have inKer : x ∈ (canonicalProjection H).ker := Subgroup.mem_bot.mp inImage
  rwa [canonicalProjection_kernel] at inKer

omit [Finite G] in
theorem hallMembershipByCyclicImage (H : Subgroup G) [H.Normal]
    (cop : (Nat.card H).Coprime H.index) (x : G) : x ∈ H ↔ x^(Nat.card H) = 1 := by
  constructor
  · exact elementOfSubgroupToItsCardPower H x
  · intro hx
    apply hallContainsSmallerByImageOrder H (zpowers x) cop _ (mem_zpowers x)
    rw [Nat.card_zpowers]
    exact orderOf_dvd_iff_pow_eq_one.mpr hx

omit [Finite G] in
theorem normalHallFullyInvariantByPowerCriterion (H : Subgroup G) [H.Normal]
    (cop : (Nat.card H).Coprime H.index) : fullyInvariantByInclusion H := by
  intro f
  rintro _ ⟨x,hx,rfl⟩
  apply (hallMembershipByOrderOfCoset H cop _).mpr
  rw [← map_pow,(hallMembershipByOrderOfCoset H cop x).mp hx,map_one]

end Hall

end

section

open Subgroup
open Arche.Lessons.Homomorphisms.Automorphisms
open Arche.Lessons.Homomorphisms.FirstIsomorphism

section NormalizerCentralizer

variable {G : Type*} [Group G]

private theorem normalizerConjugationFixesSubgroup (H : Subgroup G) (g : normalizer (H : Set G)) :
    H.map (conjugationAutomorphism (g : G)).toMonoidHom = H := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact (Subgroup.mem_set_normalizer_iff.mp g.property y).mp hy
  · intro hx
    refine ⟨(g : G)⁻¹*x*(g : G),?_,?_⟩
    · have h := (Subgroup.mem_set_normalizer_iff.mp (inv_mem g.property) x).mp hx
      simpa only [inv_inv] using h
    · change (g : G)*((g : G)⁻¹*x*(g : G))*(g : G)⁻¹ = x
      group

-- n-over-c.proof-first-isomorphism
noncomputable def normalizerConjugatesOnSubgroup (H : Subgroup G) :
    normalizer (H : Set G) →* MulAut H where
  toFun g := restrictAutomorphismPreservingSubgroup H
    (conjugationAutomorphism (g : G)) (normalizerConjugationFixesSubgroup H g)
  map_one' := by
    apply MulEquiv.ext
    intro x
    apply Subtype.ext
    change (1 : G)*(x : G)*1⁻¹ = x
    simp
  map_mul' g h := by
    apply MulEquiv.ext
    intro x
    apply Subtype.ext
    change (g.val*h.val)*x.val*(g.val*h.val)⁻¹ = g.val*(h.val*x.val*h.val⁻¹)*g.val⁻¹
    group

theorem normalizerConjugatesOnSubgroup_apply (H : Subgroup G) (g : normalizer (H : Set G)) (x : H) :
    (normalizerConjugatesOnSubgroup H g x : G) = g.val*x.val*g.val⁻¹ := rfl

theorem normalizerActionKernelIsCentralizer (H : Subgroup G) :
    (normalizerConjugatesOnSubgroup H).ker = (centralizer (H : Set G)).subgroupOf (normalizer (H : Set G)) := by
  ext g
  change normalizerConjugatesOnSubgroup H g = 1 ↔ g.val ∈ centralizer (H : Set G)
  rw [Subgroup.mem_centralizer_iff]
  constructor
  · intro isOne x hx
    have same : g.val*x*g.val⁻¹ = x :=
      congrArg (fun f : MulAut H => (f ⟨x,hx⟩ : G)) isOne
    calc
      x*g.val = (g.val*x*g.val⁻¹)*g.val := by rw [same]
      _ = g.val*x := by group
  · intro comm
    apply MulEquiv.ext
    intro x
    apply Subtype.ext
    change g.val*x.val*g.val⁻¹ = x.val
    rw [← comm _ x.property,mul_assoc,mul_inv_cancel,mul_one]

theorem centralizerNormalInNormalizerByKernel (H : Subgroup G) :
    ((centralizer (H : Set G)).subgroupOf (normalizer (H : Set G))).Normal := by
  rw [← normalizerActionKernelIsCentralizer H]
  infer_instance

noncomputable def normalizerQuotientCentralizerIntoAuto (H : Subgroup G) :
    let _ := centralizerNormalInNormalizerByKernel H
    ↥(normalizer (H : Set G)) ⧸ (centralizer (H : Set G)).subgroupOf (normalizer (H : Set G)) ≃*
      (normalizerConjugatesOnSubgroup H).range := by
  intro norm
  exact (QuotientGroup.quotientMulEquivOfEq (normalizerActionKernelIsCentralizer H).symm).trans
    (firstIsoByChecking (normalizerConjugatesOnSubgroup H))

theorem globalNormalizerWhenNormal (H : Subgroup G) (h : H.Normal) :
    normalizer (H : Set G) = ⊤ := Subgroup.normalizer_eq_top_iff.mpr h

theorem centreIsWholeGroupCentralizer :
    centralizer ((⊤ : Subgroup G) : Set G) = center G := by
  ext x
  simp only [Subgroup.mem_centralizer_iff,Subgroup.mem_center_iff,Subgroup.mem_top,SetLike.mem_coe,true_implies]

def intersectionOfAllNormalizers (G : Type*) [Group G] : Subgroup G :=
  ⨅ L : Subgroup G, normalizer (L : Set G)

theorem surjectiveEndomorphismPreservesIntersectionOfNormalizers (f : G →* G)
    (onto : Function.Surjective f) :
    (intersectionOfAllNormalizers G).map f ≤ intersectionOfAllNormalizers G := by
  rintro _ ⟨g,hg,rfl⟩
  have stable : ∀ L : Subgroup G, g ∈ normalizer (L : Set G) :=
    (Subgroup.mem_iInf.mp hg)
  apply Subgroup.mem_iInf.mpr
  intro L
  apply Subgroup.mem_set_normalizer_iff.mpr
  intro y
  obtain ⟨x,rfl⟩ := onto y
  have cond := Subgroup.mem_set_normalizer_iff.mp (stable (L.comap f)) x
  change f x ∈ L ↔ f (g*x*g⁻¹) ∈ L at cond
  change f x ∈ L ↔ f g * f x * (f g)⁻¹ ∈ L
  simpa only [map_mul,map_inv] using cond

end NormalizerCentralizer

end

section

open Subgroup
open Arche.Lessons.Homomorphisms.Automorphisms
open Arche.Lessons.Homomorphisms.KernelsAndProjections
open Arche.Lessons.Homomorphisms.FirstIsomorphism

section CharacteristicCorollaries

variable {G : Type*} [Group G]

theorem centreCharacteristicByCommuting :
    characteristicByInclusion (center G) := fun f =>
  surjectiveEndomorphismPreservesCentreByCommuting f.toMonoidHom f.surjective

theorem intersectionOfAllNormalizersCharacteristic :
    characteristicByInclusion (intersectionOfAllNormalizers G) := fun f =>
  surjectiveEndomorphismPreservesIntersectionOfNormalizers f.toMonoidHom f.surjective

theorem characteristicPreservesIndividualConjugation (H : Subgroup G) :
    H.Normal ↔ ∀ g : G, H.map (conjugationAutomorphism g).toMonoidHom = H := by
  constructor
  · intro hn g
    exact normalFixedUnderConjugation H hn g
  · intro all
    constructor
    intro x hx g
    change conjugationAutomorphism g x ∈ H
    exact (congrArg (fun K : Subgroup G => conjugationAutomorphism g x ∈ K) (all g)).mp
      ⟨x,hx,rfl⟩

theorem powerRootsInAbelianFormSubgroup (A : Type*) [CommGroup A] (m : ℤ) :
    ∃ H : Subgroup A, ∀ x : A, x ∈ H ↔ x^m = 1 := by
  let f : A →* A :=
    { toFun := fun x => x^m
      map_one' := one_zpow _
      map_mul' := fun x y => (Commute.all x y).mul_zpow _ }
  exact ⟨f.ker,fun _ => Iff.rfl⟩

theorem powerGeneratedSubgroupCharacteristic (m : ℤ) :
    characteristicByInclusion (powerGeneratedSubgroup G m) :=
  fullyInvariantSubgroupsAreCharacteristic _ (powerGeneratedSubgroupFullyInvariant m)

theorem powerGeneratedSubgroupNormal (m : ℤ) : (powerGeneratedSubgroup G m).Normal :=
  characteristicImpliesNormalByConjugation _ (powerGeneratedSubgroupCharacteristic m)

private def trivialEndomorphism (G : Type*) [Group G] : G →* G := 1

theorem trivialEndomorphismShrinksEveryNontrivialSubgroup (H : Subgroup G) (nontrivial : H ≠ ⊥) :
    H.map (trivialEndomorphism G) ≠ H := by
  intro eq
  have trivial : H.map (trivialEndomorphism G) = ⊥ := by
    apply bot_unique
    rintro _ ⟨x,_,rfl⟩
    exact Subgroup.mem_bot.mpr rfl
  exact nontrivial (eq.symm.trans trivial)

-- normal-hall-characteristic, the quotient argument for any homomorphic image of coprime order.
theorem homFromSmallerOrderLandsInNormalHall {K : Type*} [Group K] [Finite K] [Finite G]
    (H : Subgroup G) [H.Normal] (cop : (Nat.card H).Coprime H.index)
    (divides : Nat.card K ∣ Nat.card H) (f : K →* G) :
    f.range ≤ H := by
  intro z hz
  obtain ⟨x,rfl⟩ := hz
  let c := (canonicalProjection H).comp f
  have dm : Nat.card c.range ∣ Nat.card H := (Subgroup.card_range_dvd c).trans divides
  have dn : Nat.card c.range ∣ H.index := c.range.card_subgroup_dvd_card
  have one : Nat.card c.range = 1 := Nat.dvd_one.mp (cop ▸ Nat.dvd_gcd dm dn)
  have no : c.range = ⊥ := Subgroup.eq_bot_of_card_eq c.range one
  have cz : c x ∈ c.range := ⟨x,rfl⟩
  rw [no] at cz
  have ker : f x ∈ (canonicalProjection H).ker := Subgroup.mem_bot.mp cz
  rwa [canonicalProjection_kernel] at ker

end CharacteristicCorollaries

end

section

open Subgroup
open Arche.Lessons.Homomorphisms.KernelsAndProjections
open Arche.Lessons.Homomorphisms.FirstIsomorphism

section CharacteristicQuotient

variable {G : Type*} [Group G]

private theorem quotientAfterAutomorphismKernel (H : Subgroup G) [H.Normal]
    (char : characteristicByInclusion H) (f : MulAut G) :
    ((canonicalProjection H).comp f.toMonoidHom).ker = H := by
  ext g
  change f g ∈ (canonicalProjection H).ker ↔ g ∈ H
  rw [canonicalProjection_kernel]
  constructor
  · intro fg
    have mem : f.symm (f g) ∈ H := char f.symm ⟨f g,fg,rfl⟩
    rwa [f.symm_apply_apply] at mem
  · intro hg
    exact char f ⟨g,hg,rfl⟩

-- x.grp.homs.characteristic-subgroups.13(a)
noncomputable def automorphismInducedOnCharacteristicQuotient (H : Subgroup G) [H.Normal]
    (char : characteristicByInclusion H) (f : MulAut G) : MulAut (G ⧸ H) :=
  (QuotientGroup.quotientMulEquivOfEq (quotientAfterAutomorphismKernel H char f).symm).trans
    (firstIsoOntoTarget ((canonicalProjection H).comp f.toMonoidHom)
      ((canonicalProjection_surjective H).comp f.surjective))

theorem automorphismInducedOnCharacteristicQuotient_apply (H : Subgroup G) [H.Normal]
    (char : characteristicByInclusion H) (f : MulAut G) (x : G) :
    automorphismInducedOnCharacteristicQuotient H char f (x : G ⧸ H) =
      (f x : G ⧸ H) := rfl

noncomputable def automorphismActionOnCharacteristicQuotient (H : Subgroup G) [H.Normal]
    (char : characteristicByInclusion H) : MulAut G →* MulAut (G ⧸ H) where
  toFun := automorphismInducedOnCharacteristicQuotient H char
  map_one' := MulEquiv.ext fun q => Quotient.inductionOn q fun _ => rfl
  map_mul' _f _g := MulEquiv.ext fun q => Quotient.inductionOn q fun _ => rfl

-- x.grp.homs.characteristic-subgroups.13(b)
theorem characteristicLiftFromCharacteristicQuotient (H K : Subgroup G) [H.Normal]
    (inc : H ≤ K) (charH : characteristicByInclusion H)
    (charQ : characteristicByInclusion (K.map (canonicalProjection H))) :
    characteristicByInclusion K := by
  intro f
  rintro _ ⟨k,hk,rfl⟩
  let fbar := automorphismInducedOnCharacteristicQuotient H charH f
  have quot : fbar (k : G ⧸ H) ∈ K.map (canonicalProjection H) :=
    charQ fbar ⟨k,⟨k,hk,rfl⟩,rfl⟩
  obtain ⟨k',hk',eq⟩ := quot
  change (k' : G ⧸ H) = (f k : G ⧸ H) at eq
  have belongs : k'⁻¹*f k ∈ H := QuotientGroup.eq.mp eq
  have multiplied := K.mul_mem hk' (inc belongs)
  rwa [mul_inv_cancel_left] at multiplied

end CharacteristicQuotient

end

section

open Subgroup
open Arche.Lessons.Homomorphisms.Automorphisms
open Arche.Lessons.Homomorphisms.KernelsAndProjections
open Arche.Lessons.Homomorphisms.FirstIsomorphism

section NormalAndCentral

variable {G : Type*} [Group G]

theorem surjectiveEndomorphismPreservesCentreByConjugation (f : G →* G)
    (onto : Function.Surjective f) : (center G).map f ≤ center G := by
  rintro _ ⟨z,hz,rfl⟩
  have move (x : G) : f (conjugationAutomorphism z x) =
      conjugationAutomorphism (f z) (f x) := by
    change f (z*x*z⁻¹) = f z*f x*(f z)⁻¹
    rw [map_mul,map_mul,map_inv]
  rw [← conjugationKernel] at hz ⊢
  have noAction : conjugationAutomorphism z = 1 := hz
  change conjugationAutomorphism (f z) = 1
  apply MulEquiv.ext
  intro y
  obtain ⟨x,rfl⟩ := onto y
  rw [← move,noAction]
  rfl

private def groupAsNormalizerOfNormal (H : Subgroup G) (normal : H.Normal) :
    G ≃* normalizer (H : Set G) :=
  ((MulEquiv.subgroupCongr (globalNormalizerWhenNormal H normal)).trans Subgroup.topEquiv).symm

noncomputable def conjugationActionOnNormalSubgroup (H : Subgroup G) (normal : H.Normal) :
    G →* MulAut H :=
  (normalizerConjugatesOnSubgroup H).comp (groupAsNormalizerOfNormal H normal).toMonoidHom

theorem conjugationActionOnNormalSubgroup_apply (H : Subgroup G) (normal : H.Normal) (g : G) (x : H) :
    (conjugationActionOnNormalSubgroup H normal g x : G) = g*x.val*g⁻¹ := rfl

theorem conjugationActionOnNormalSubgroup_kernel (H : Subgroup G) (normal : H.Normal) :
    (conjugationActionOnNormalSubgroup H normal).ker = centralizer (H : Set G) := by
  ext g
  let e := groupAsNormalizerOfNormal H normal
  change e g ∈ (normalizerConjugatesOnSubgroup H).ker ↔ g ∈ centralizer (H : Set G)
  rw [normalizerActionKernelIsCentralizer]
  rfl

theorem centralizerOfNormalSubgroupIsNormal (H : Subgroup G) (normal : H.Normal) :
    (centralizer (H : Set G)).Normal := by
  rw [← conjugationActionOnNormalSubgroup_kernel H normal]
  infer_instance

noncomputable def quotientCentralizerOfNormalIntoAuto (H : Subgroup G) (normal : H.Normal) :
    let _ := centralizerOfNormalSubgroupIsNormal H normal
    G ⧸ centralizer (H : Set G) ≃* (conjugationActionOnNormalSubgroup H normal).range := by
  intro norm
  exact (QuotientGroup.quotientMulEquivOfEq (conjugationActionOnNormalSubgroup_kernel H normal).symm).trans
    (firstIsoByChecking (conjugationActionOnNormalSubgroup H normal))

theorem normalHallFullyInvariantByImageOrder {G : Type*} [Group G] (H : Subgroup G) [H.Normal]
    (cop : (Nat.card H).Coprime H.index) : fullyInvariantByInclusion H :=
  fun f => hallContainsSmallerByImageOrder H (H.map f) cop (Subgroup.card_map_dvd H f)

end NormalAndCentral

end

section

section SmallCharacteristicModels

open Finset Subgroup
open Arche.Lessons.Homomorphisms.Automorphisms
open scoped Pointwise

private def charNamedSubgroup {G : Type*} [Group G] [DecidableEq G] (S : Finset G)
    (one : 1 ∈ S) (div : ∀ a ∈ S, ∀ b ∈ S, a / b ∈ S) : Subgroup G :=
  Subgroup.ofDiv S ⟨1,one⟩ (fun a ha b hb => by
    change a * b⁻¹ ∈ S
    simpa only [div_eq_mul_inv] using div a ha b hb)

private theorem charNamedCyclicSubgroup {G : Type*} [Group G] [DecidableEq G] {S : Finset G}
    (one : 1 ∈ S) (div : ∀ a ∈ S, ∀ b ∈ S, a / b ∈ S) (g : G) (hg : g ∈ S)
    (span : ∀ x ∈ S, ∃ k : ℕ, g^k = x) : zpowers g = charNamedSubgroup S one div := by
  apply le_antisymm
  · exact zpowers_le.mpr hg
  · intro x hx
    obtain ⟨k,rfl⟩ := span x hx
    exact npow_mem_zpowers _ _

private theorem charNamedCard {G : Type*} [Group G] [DecidableEq G] {S : Finset G}
    (one : 1 ∈ S) (div : ∀ a ∈ S, ∀ b ∈ S, a / b ∈ S) :
    Nat.card (charNamedSubgroup S one div) = S.card := by
  change Nat.card S = S.card
  rw [Nat.card_eq_fintype_card, Fintype.card_coe]

private theorem charNamedMapFinset {G : Type*} [Group G] [DecidableEq G]
    (f : G →* G) (S T : Finset G) (oS : 1 ∈ S) (oT : 1 ∈ T)
    (divS : ∀ a ∈ S, ∀ b ∈ S, a/b ∈ S) (divT : ∀ a ∈ T, ∀ b ∈ T, a/b ∈ T)
    (picture : S.image f = T) :
    (charNamedSubgroup S oS divS).map f = charNamedSubgroup T oT divT := by
  ext x
  change (∃ y, y ∈ S ∧ f y = x) ↔ x ∈ T
  rw [← picture,Finset.mem_image]

private theorem charNamedPowerRoots {G : Type*} [Group G] (H : Subgroup G)
    (k : ℕ) (roots : ∀ x : G, x ∈ H ↔ x^k=1) :
    ∀ f : G →* G, H.map f ≤ H := by
  intro f y hy
  obtain ⟨x,hx,rfl⟩ := Subgroup.mem_map.mp hy
  exact (roots _).mpr (by rw [← map_pow,(roots _).mp hx,map_one])

private abbrev ChD4 := AutomorphismsD4
private abbrev chDR := automorphismsD4r
private abbrev chDS := automorphismsD4s
private def chDRots : Finset ChD4 := {1,chDR,chDR^2,chDR^3}
private def chDCentre : Finset ChD4 := {1,chDR^2}
private def chDK₁ : Finset ChD4 := {1,chDR^2,chDS,chDR^2*chDS}
private def chDK₂ : Finset ChD4 := {1,chDR^2,chDR*chDS,chDR^3*chDS}
private def chDSmall : Finset ChD4 := {1,chDS}
private def chDShiftedSmall : Finset ChD4 := {1,chDR*chDS}
def characteristicD4Rotations : Subgroup ChD4 := charNamedSubgroup chDRots (by decide) (by decide)
def characteristicD4Centre : Subgroup ChD4 := charNamedSubgroup chDCentre (by decide) (by decide)
def characteristicD4K₁ : Subgroup ChD4 := charNamedSubgroup chDK₁ (by decide) (by decide)
def characteristicD4K₂ : Subgroup ChD4 := charNamedSubgroup chDK₂ (by decide) (by decide)
def characteristicD4Reflection : Subgroup ChD4 := charNamedSubgroup chDSmall (by decide) (by decide)
def characteristicD4ShiftedReflection : Subgroup ChD4 :=
  charNamedSubgroup chDShiftedSmall (by decide) (by decide)

private theorem chD4OrderFourFromSquares (x : ChD4) : orderOf x = 4 ↔ x = chDR ∨ x=chDR^3 := by
  have sq : x^2 ≠ 1 ↔ x=chDR ∨ x=chDR^3 :=
    (by decide : ∀ x : ChD4, x^2 ≠ 1 ↔ x=chDR ∨ x=chDR^3) x
  have four : x^4 = 1 := (by decide : ∀ x : ChD4, x^4=1) x
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨fun h => sq.mp (fun eq => ?_), fun h => ?_⟩
  · have d := orderOf_dvd_iff_pow_eq_one.mpr eq
    rw [h] at d
    exact (by decide : ¬ (4:ℕ) ∣ 2) d
  · exact orderOf_eq_prime_pow (p := 2) (n := 1) (sq.mpr h) four

theorem characteristicD4OpeningOrderTable :
    orderOf (1 : ChD4) = 1 ∧ orderOf chDR = 4 ∧ orderOf (chDR^3) = 4 ∧
    (∀ x : ChD4, x ≠ 1 → x ≠ chDR → x ≠ chDR^3 → orderOf x = 2) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact ⟨orderOf_one,(chD4OrderFourFromSquares _).mpr (.inl rfl),
    (chD4OrderFourFromSquares _).mpr (.inr rfl), fun x nonid nr nr3 =>
    orderOf_eq_prime ((by decide : ∀ x : ChD4, x≠chDR → x≠chDR^3 → x^2=1) x nr nr3) nonid⟩

private theorem chD4RotationsAsPowers : zpowers chDR = characteristicD4Rotations := by
  apply charNamedCyclicSubgroup _ _
  · decide
  · intro x hx
    obtain ⟨k,eq⟩ := (by decide : ∀ x : ChD4, x ∈ chDRots →
      ∃ k : Fin 4, chDR^k.val = x) x hx
    exact ⟨k.val,eq⟩

private theorem chD4RotationsAsPowersInverse : zpowers (chDR^3) = characteristicD4Rotations := by
  apply charNamedCyclicSubgroup _ _
  · decide
  · intro x hx
    obtain ⟨k,eq⟩ := (by decide : ∀ x : ChD4, x ∈ chDRots →
      ∃ k : Fin 4, (chDR^3)^k.val = x) x hx
    exact ⟨k.val,eq⟩

theorem characteristicD4UniqueCyclicFour (H : Subgroup ChD4) (cyclic : IsCyclic H)
    (size : Nat.card H=4) : H = characteristicD4Rotations := by
  obtain ⟨g,gen⟩ := isCyclic_iff_exists_zpowers_eq_top.mp cyclic
  have hOrder : orderOf (g : ChD4) = 4 := by
    rw [show orderOf (g : ChD4) = orderOf g from
      orderOf_injective H.subtype Subtype.coe_injective g,orderOf_eq_card_of_zpowers_eq_top gen,size]
  have span : zpowers (g : ChD4) = H := by
    change zpowers (H.subtype g) = H
    rw [← MonoidHom.map_zpowers,gen,Subgroup.map_top,range_subtype]
  rcases (chD4OrderFourFromSquares _).mp hOrder with e|e
  · rw [e,chD4RotationsAsPowers] at span
    exact span.symm
  · rw [e,chD4RotationsAsPowersInverse] at span
    exact span.symm

theorem characteristicD4RotationsCharacteristic : characteristicD4Rotations.Characteristic := by
  apply Subgroup.characteristic_iff_map_eq.mpr
  intro f
  rw [← chD4RotationsAsPowers,MonoidHom.map_zpowers]
  have h : orderOf (f chDR) = 4 := (f.orderOf_eq chDR).trans characteristicD4OpeningOrderTable.2.1
  rcases (chD4OrderFourFromSquares _).mp h with e|e
  · exact congrArg zpowers e
  · exact (congrArg zpowers e).trans (chD4RotationsAsPowersInverse.trans chD4RotationsAsPowers.symm)

theorem characteristicD4OuterShiftNamedSubgroups :
    characteristicD4Reflection.map automorphismsD4OuterShift.toMonoidHom =
      characteristicD4ShiftedReflection ∧
    characteristicD4K₁.map automorphismsD4OuterShift.toMonoidHom = characteristicD4K₂ ∧
    characteristicD4K₂.map automorphismsD4OuterShift.toMonoidHom = characteristicD4K₁ := by
  exact ⟨charNamedMapFinset _ _ _ _ _ _ _ (by decide),
    charNamedMapFinset _ _ _ _ _ _ _ (by decide),
    charNamedMapFinset _ _ _ _ _ _ _ (by decide)⟩

private theorem chD4IndexTwo (H : Subgroup ChD4) (h : Nat.card H = 4) : H.index = 2 := by
  have eq := H.card_mul_index
  rw [h, show Nat.card ChD4 = 8 by rw [Nat.card_eq_fintype_card]; decide] at eq
  omega

theorem characteristicD4K₁AndK₂NormalNotCharacteristic :
    characteristicD4K₁.index = 2 ∧ characteristicD4K₂.index = 2 ∧
    characteristicD4K₁.Normal ∧ characteristicD4K₂.Normal ∧
    ¬ characteristicD4K₁.Characteristic ∧ ¬ characteristicD4K₂.Characteristic := by
  have a : characteristicD4K₁.index = 2 := chD4IndexTwo _
    ((charNamedCard _ _).trans (by decide : chDK₁.card=4))
  have b : characteristicD4K₂.index = 2 := chD4IndexTwo _
    ((charNamedCard _ _).trans (by decide : chDK₂.card=4))
  have diff : characteristicD4K₁ ≠ characteristicD4K₂ := by
    intro e
    have mem : chDS ∈ characteristicD4K₁ := by change chDS ∈ chDK₁; decide
    rw [e] at mem
    exact (by decide : chDS ∉ chDK₂) mem
  refine ⟨a,b,normal_of_index_eq_two a,normal_of_index_eq_two b, ?_, ?_⟩
  · intro h
    exact diff ((characteristic_iff_map_eq.mp h _).symm.trans characteristicD4OuterShiftNamedSubgroups.2.1)
  · intro h
    exact diff.symm ((characteristic_iff_map_eq.mp h _).symm.trans characteristicD4OuterShiftNamedSubgroups.2.2)

end SmallCharacteristicModels

end

section

section SmallSymmetricModels

open Finset Subgroup
open Arche.Lessons.Homomorphisms.Automorphisms
open scoped Pointwise

private abbrev ChS3 := AutomorphismsS3
private abbrev chSx := automorphismsS3t12
private abbrev chSy := automorphismsS3t13
private abbrev chSz := automorphismsS3t23
private abbrev chSc := automorphismsS3cycle
private def chSA : Finset ChS3 := {1,chSc,chSc⁻¹}
private def chSX : Finset ChS3 := {1,chSx}
private def chSY : Finset ChS3 := {1,chSy}
private def chSZ : Finset ChS3 := {1,chSz}
def characteristicS3Alternating : Subgroup ChS3 :=
  charNamedSubgroup chSA (by decide) (by decide)
def characteristicS3Transposition : Subgroup ChS3 :=
  charNamedSubgroup chSX (by decide) (by decide)
private def chS3SecondTransposition : Subgroup ChS3 := charNamedSubgroup chSY (by decide) (by decide)
private def chS3ThirdTransposition : Subgroup ChS3 := charNamedSubgroup chSZ (by decide) (by decide)

theorem characteristicS3CubeRoots (x : ChS3) : x ∈ characteristicS3Alternating ↔ x^3=1 :=
  (by decide : ∀ x : ChS3, x ∈ chSA ↔ x^3=1) x

theorem characteristicS3CubesOpening :
    characteristicS3Alternating.Characteristic ∧
    (∀ f : ChS3 →* ChS3, characteristicS3Alternating.map f ≤ characteristicS3Alternating) ∧
    chSy*chSx*chSy = chSz ∧
    characteristicS3Transposition.map (conjugationAutomorphism chSy).toMonoidHom =
      chS3ThirdTransposition := by
  have invariant := charNamedPowerRoots characteristicS3Alternating 3 characteristicS3CubeRoots
  exact ⟨characteristic_iff_map_le.mpr (fun f => invariant f.toMonoidHom),invariant,by decide,
    charNamedMapFinset _ _ _ _ _ _ _ (by decide)⟩

theorem characteristicS3CoprimeIndexCounterexample :
    Nat.card characteristicS3Transposition = 2 ∧ characteristicS3Transposition.index = 3 ∧
    Nat.Coprime (Nat.card characteristicS3Transposition) characteristicS3Transposition.index ∧
    ¬ characteristicS3Transposition.Normal ∧ ¬ characteristicS3Transposition.Characteristic ∧
    Nat.card ((↑characteristicS3Transposition : Set ChS3) * (↑chS3SecondTransposition : Set ChS3)) = 4 ∧
    ¬ ∃ H : Subgroup ChS3,
      (↑H : Set ChS3) = (↑characteristicS3Transposition : Set ChS3) * (↑chS3SecondTransposition : Set ChS3) := by
  have count : Nat.card characteristicS3Transposition = 2 :=
    (charNamedCard _ _).trans (by decide : chSX.card = 2)
  have size : Nat.card ChS3 = 6 := by rw [Nat.card_eq_fintype_card]; decide
  have index : characteristicS3Transposition.index = 3 := by
    have d := characteristicS3Transposition.card_mul_index
    rw [count,size] at d
    omega
  have notNormal : ¬ characteristicS3Transposition.Normal := by
    intro normal
    have moved := normal.conj_mem chSx (show chSx ∈ chSX by decide) chSy
    exact (by decide : chSy * chSx * chSy⁻¹ ∉ chSX) moved
  have notChar : ¬ characteristicS3Transposition.Characteristic := fun h =>
    letI := h
    notNormal inferInstance
  have productCount : Nat.card ((↑characteristicS3Transposition : Set ChS3) * (↑chS3SecondTransposition : Set ChS3)) = 4 := by
    change Nat.card (↑chSX * ↑chSY : Set ChS3) = 4
    rw [← Finset.coe_mul]
    exact Nat.card_eq_fintype_card.trans (by decide)
  refine ⟨count,index,by rw [count,index]; decide,notNormal,notChar,productCount, ?_⟩
  rintro ⟨H,eq⟩
  have d := H.card_subgroup_dvd_card
  change Nat.card (↑H : Set ChS3) ∣ Nat.card ChS3 at d
  rw [eq,productCount,size] at d
  nomatch (by decide : ¬ (4:ℕ) ∣ 6) d

end SmallSymmetricModels

end

section

section SmallQuaternionModels

open Finset Subgroup
open Arche.Lessons.Homomorphisms.Automorphisms

private abbrev ChQ8 := QuaternionGroup 2
private def chQz : ChQ8 := QuaternionGroup.a 2
private def chQi : ChQ8 := QuaternionGroup.a 1
private def chQj : ChQ8 := QuaternionGroup.xa 0
private def chQk := chQi * chQj
private def chQcentr : Finset ChQ8 := {1,chQz}
private def chQaxis (x : ChQ8) : Finset ChQ8 := {1,chQz,x,chQz*x}
def characteristicQuaternionCentre : Subgroup ChQ8 := charNamedSubgroup chQcentr (by decide) (by decide)
def characteristicQuaternionI : Subgroup ChQ8 := charNamedSubgroup (chQaxis chQi) (by decide) (by decide)
def characteristicQuaternionJ : Subgroup ChQ8 := charNamedSubgroup (chQaxis chQj) (by decide) (by decide)
def characteristicQuaternionK : Subgroup ChQ8 := charNamedSubgroup (chQaxis chQk) (by decide) (by decide)

theorem characteristicQuaternionChangeGenerators :
    chQj^4=1 ∧ chQk^2=chQj^2 ∧ chQj^2=chQz ∧ chQk * chQj * chQk⁻¹ = chQj⁻¹ ∧
    chQk⁻¹=chQz*chQk ∧ chQk*chQj=chQz*chQi ∧ chQi*chQk=chQz*chQj ∧
    (∀ x : ChQ8, ∃ i j : Fin 4, chQj^i.val * chQk^j.val = x) := by
  exact ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩

theorem characteristicQuaternionCycleThreeAxes :
    automorphismsEx06QuaternionRotation chQi = chQj ∧
    automorphismsEx06QuaternionRotation chQj = chQk ∧
    automorphismsEx06QuaternionRotation chQk = chQi ∧
    characteristicQuaternionI.map automorphismsEx06QuaternionRotation.toMonoidHom = characteristicQuaternionJ ∧
    characteristicQuaternionJ.map automorphismsEx06QuaternionRotation.toMonoidHom = characteristicQuaternionK ∧
    characteristicQuaternionK.map automorphismsEx06QuaternionRotation.toMonoidHom = characteristicQuaternionI := by
  refine ⟨by decide,by decide,?_,charNamedMapFinset _ _ _ _ _ _ _ (by decide),
    charNamedMapFinset _ _ _ _ _ _ _ (by decide),charNamedMapFinset _ _ _ _ _ _ _ (by decide)⟩
  change automorphismsEx06QuaternionRotation (chQi * chQj) = chQi
  rw [map_mul, show automorphismsEx06QuaternionRotation chQi = chQj by decide,
    show automorphismsEx06QuaternionRotation chQj = chQk by decide]
  decide

theorem characteristicQuaternionAxesNormalNotCharacteristic :
    characteristicQuaternionI.index = 2 ∧ characteristicQuaternionJ.index = 2 ∧
    characteristicQuaternionK.index = 2 ∧ characteristicQuaternionI.Normal ∧
    characteristicQuaternionJ.Normal ∧ characteristicQuaternionK.Normal ∧
    ¬ characteristicQuaternionI.Characteristic ∧ ¬ characteristicQuaternionJ.Characteristic ∧
    ¬ characteristicQuaternionK.Characteristic := by
  have size : Nat.card ChQ8 = 8 := by rw [Nat.card_eq_fintype_card]; decide
  have idx (H : Subgroup ChQ8) (four : Nat.card H=4) : H.index=2 := by
    have d := H.card_mul_index
    rw [size,four] at d
    omega
  have ii : characteristicQuaternionI.index = 2 := idx _ ((charNamedCard _ _).trans (by decide))
  have ij : characteristicQuaternionJ.index = 2 := idx _ ((charNamedCard _ _).trans (by decide))
  have ik : characteristicQuaternionK.index = 2 := idx _ ((charNamedCard _ _).trans (by decide))
  have rules := characteristicQuaternionCycleThreeAxes.2.2.2
  have fail {H K : Subgroup ChQ8} (move : H.map automorphismsEx06QuaternionRotation.toMonoidHom = K)
      (x : ChQ8) (xin : x ∈ H) (xout : x ∉ K) : ¬ H.Characteristic := by
    intro h
    have eq := (characteristic_iff_map_eq.mp h _).symm.trans move
    exact xout (eq ▸ xin)
  exact ⟨ii,ij,ik,normal_of_index_eq_two ii,normal_of_index_eq_two ij,normal_of_index_eq_two ik,
    fail rules.1 chQi (show chQi ∈ chQaxis chQi by decide) (show chQi ∉ chQaxis chQj by decide),
    fail rules.2.1 chQj (show chQj ∈ chQaxis chQj by decide) (show chQj ∉ chQaxis chQk by decide),
    fail rules.2.2 chQk (show chQk ∈ chQaxis chQk by decide) (show chQk ∉ chQaxis chQi by decide)⟩

end SmallQuaternionModels

end

section

section SmallSubgroupTables

open Finset Subgroup
open Arche.Lessons.Homomorphisms.Automorphisms
open scoped Pointwise

private def chClosedLists (G : Type*) [Group G] [Fintype G] [DecidableEq G] : Finset (Finset G) :=
  Finset.univ.powerset.filter fun S => 1 ∈ S ∧ S*S ⊆ S ∧ S⁻¹ ⊆ S

private def chNormalLists (G : Type*) [Group G] [Fintype G] [DecidableEq G] : Finset (Finset G) :=
  (chClosedLists G).filter fun S => ∀ a ∈ S, ∀ b : G, b*a*b⁻¹ ∈ S

private theorem chClosedCarrier {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (H : Subgroup G) : ∃ S : Finset G, (H : Set G) = S ∧ S ∈ chClosedLists G ∧
      (H.Normal ↔ S ∈ chNormalLists G) := by
  classical
  let S := (Set.toFinite (H : Set G)).toFinset
  have rep : (H : Set G) = S := by simp [S]
  have equiv (a : G) : a ∈ H ↔ a ∈ S := by rw [← Finset.mem_coe,← rep]; rfl
  have closed : S ∈ chClosedLists G := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),(equiv _).mp H.one_mem,?_,?_⟩
    · intro a ha
      obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_mul.mp ha
      exact (equiv _).mp (H.mul_mem ((equiv _).mpr hx) ((equiv _).mpr hy))
    · intro a ha
      obtain ⟨x,hx,rfl⟩ := Finset.mem_inv.mp ha
      exact (equiv _).mp (H.inv_mem ((equiv _).mpr hx))
  refine ⟨S,rep,closed,?_⟩
  rw [chNormalLists,Finset.mem_filter]
  exact ⟨fun h => ⟨closed,fun a ha g => (equiv _).mp (h.conj_mem a ((equiv _).mpr ha) g)⟩,
    fun h => ⟨fun a ha g => (equiv _).mpr (h.2 a ((equiv _).mp ha) g)⟩⟩

private theorem chNormalFromCharacteristic {G : Type*} [Group G] {H : Subgroup G}
    (h : H.Characteristic) : H.Normal := by let _ := h; infer_instance

private theorem chCharacteristicFromFull {G : Type*} [Group G] {H : Subgroup G}
    (h : ∀ f : G →* G, H.map f ≤ H) : H.Characteristic :=
  characteristic_iff_map_le.mpr fun f => h f.toMonoidHom

private theorem chFullBothExtremes {G : Type*} [Group G] {H : Subgroup G}
    (eq : H = ⊥ ∨ H = ⊤) (f : G →* G) : H.map f ≤ H := by
  rcases eq with rfl|rfl
  · rw [Subgroup.map_bot]
  · exact le_top

private theorem chFullFromPowerValues {G : Type*} [Group G] (H : Subgroup G) (k : ℕ)
    (values : ∀ x : G, x ∈ H ↔ ∃ y : G, y^k=x) :
    ∀ f : G →* G, H.map f ≤ H := by
  intro f y hy
  obtain ⟨x,hx,rfl⟩ := Subgroup.mem_map.mp hy
  obtain ⟨a,rfl⟩ := (values _).mp hx
  exact (values _).mpr ⟨f a,(map_pow f a k).symm⟩

private abbrev ChV4 := AutomorphismsV4
private abbrev chVa := automorphismsV4a
private abbrev chVb := automorphismsV4b
private abbrev chVc := automorphismsV4c
private def chVSingle (x : ChV4) : Finset ChV4 := {1,x}
def characteristicV4FirstLine : Subgroup ChV4 := charNamedSubgroup (chVSingle chVa) (by decide) (by decide)

theorem characteristicV4MovingALine :
    characteristicV4FirstLine.Normal ∧ ¬ characteristicV4FirstLine.Characteristic ∧
    (characteristicV4FirstLine.comap characteristicV4FirstLine.subtype).Characteristic ∧
    Nat.card characteristicV4FirstLine = 2 ∧ characteristicV4FirstLine.index = 2 := by
  have size : Nat.card characteristicV4FirstLine = 2 := (charNamedCard _ _).trans (by decide)
  have idx : characteristicV4FirstLine.index = 2 := by
    have d := characteristicV4FirstLine.card_mul_index
    rw [size,show Nat.card ChV4=4 by rw [Nat.card_eq_fintype_card]; decide] at d
    omega
  have eq : characteristicV4FirstLine.comap characteristicV4FirstLine.subtype = ⊤ := by
    ext x; exact iff_of_true x.property trivial
  have fail : ¬ characteristicV4FirstLine.Characteristic := by
    intro h
    have move := characteristic_iff_le_comap.mp h automorphismsV4SwapAB
      (show chVa ∈ chVSingle chVa by decide)
    exact (by decide : automorphismsV4SwapAB chVa ∉ chVSingle chVa) move
  exact ⟨normal_of_index_eq_two idx,fail,eq.symm ▸ inferInstance,size,idx⟩

private theorem chExtremeFromCarrier {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (H : Subgroup G) (S : Finset G) (rep : (H : Set G) = S)
    (extreme : S = {1} ∨ S = Finset.univ) : H = ⊥ ∨ H = ⊤ := by
  rcases extreme with rfl|rfl
  · left
    apply SetLike.coe_injective
    simpa using rep
  · right
    apply SetLike.coe_injective
    simpa using rep

private theorem chV4Characteristic (H : Subgroup ChV4) : H.Characteristic ↔ H=⊥ ∨ H=⊤ := by
  refine ⟨fun h => ?_,fun eq => chCharacteristicFromFull (chFullBothExtremes eq)⟩
  obtain ⟨S,rep,closed,_⟩ := chClosedCarrier H
  have choices : ∀ S ∈ chClosedLists ChV4, S = {1} ∨ S = Finset.univ ∨
      S = chVSingle chVa ∨ S = chVSingle chVb ∨ S = chVSingle chVc := by decide
  have fail (f : MulAut ChV4) (x : ChV4) (a : x ∈ S) (b : f x ∉ S) : False := by
    have hx : x ∈ H := by change x ∈ (H : Set ChV4); rwa [rep,Finset.mem_coe]
    have m := characteristic_iff_le_comap.mp h f hx
    apply b
    change f x ∈ H at m
    change f x ∈ (H : Set ChV4) at m
    rwa [rep,Finset.mem_coe] at m
  rcases choices S closed with eq|eq|eq|eq|eq
  · exact chExtremeFromCarrier H S rep (.inl eq)
  · exact chExtremeFromCarrier H S rep (.inr eq)
  · exact (fail automorphismsV4SwapAB chVa (eq.symm ▸ (by decide : chVa ∈ chVSingle chVa))
      (eq.symm ▸ (by decide : automorphismsV4SwapAB chVa ∉ chVSingle chVa))).elim
  · exact (fail automorphismsV4SwapAB chVb (eq.symm ▸ (by decide : chVb ∈ chVSingle chVb))
      (eq.symm ▸ (by decide : automorphismsV4SwapAB chVb ∉ chVSingle chVb))).elim
  · exact (fail automorphismsV4SwapAC chVc (eq.symm ▸ (by decide : chVc ∈ chVSingle chVc))
      (eq.symm ▸ (by decide : automorphismsV4SwapAC chVc ∉ chVSingle chVc))).elim

private abbrev ChC4 := AutomorphismsCyclic 4
private def chC4mid : Finset ChC4 := {1, (automorphismsCyclicGenerator 4)^2}
def characteristicC4Middle : Subgroup ChC4 := charNamedSubgroup chC4mid (by decide) (by decide)

theorem characteristicC4MiddleAndAllSubgroups (H : Subgroup ChC4) :
    (H = ⊥ ∨ H = characteristicC4Middle ∨ H = ⊤) ∧ H.Characteristic ∧
    (∀ f : ChC4 →* ChC4, H.map f ≤ H) := by
  obtain ⟨S,rep,closed,_⟩ := chClosedCarrier H
  have list : ∀ S ∈ chClosedLists ChC4, S = {1} ∨ S = chC4mid ∨ S = Finset.univ := by decide
  have full : ∀ f : ChC4 →* ChC4, H.map f ≤ H := by
    rcases list S closed with eq|eq|eq
    · exact chFullBothExtremes (chExtremeFromCarrier H S rep (.inl eq))
    · have h : H = characteristicC4Middle := SetLike.coe_injective (rep.trans (congrArg _ eq))
      rw [h]
      exact charNamedPowerRoots characteristicC4Middle 2
        (by decide : ∀ x : ChC4, x ∈ chC4mid ↔ x^2=1)
    · exact chFullBothExtremes (chExtremeFromCarrier H S rep (.inr eq))
  refine ⟨?_, chCharacteristicFromFull full,full⟩
  rcases list S closed with eq|eq|eq
  · exact (chExtremeFromCarrier H S rep (.inl eq)).imp_right fun top => .inr top
  · exact .inr (.inl (SetLike.coe_injective (rep.trans (congrArg _ eq))))
  · exact (chExtremeFromCarrier H S rep (.inr eq)).imp_right fun top => .inr top

theorem characteristicS3Types (H : Subgroup ChS3) :
    (H.Normal ↔ H=⊥ ∨ H=characteristicS3Alternating ∨ H=⊤) ∧
    (H.Characteristic ↔ H=⊥ ∨ H=characteristicS3Alternating ∨ H=⊤) ∧
    ((∀ f : ChS3 →* ChS3, H.map f ≤ H) ↔ H=⊥ ∨ H=characteristicS3Alternating ∨ H=⊤) := by
  obtain ⟨S,rep,_,normal⟩ := chClosedCarrier H
  have ne : H.Normal → H=⊥ ∨ H=characteristicS3Alternating ∨ H=⊤ := by
    intro h
    have list : ∀ S ∈ chNormalLists ChS3, S = {1} ∨ S = chSA ∨ S = Finset.univ := by decide
    rcases list S (normal.mp h) with eq|eq|eq
    · exact (chExtremeFromCarrier H S rep (.inl eq)).imp_right fun top => .inr top
    · exact .inr (.inl (SetLike.coe_injective (rep.trans (congrArg _ eq))))
    · exact (chExtremeFromCarrier H S rep (.inr eq)).imp_right fun top => .inr top
  have full : (H=⊥ ∨ H=characteristicS3Alternating ∨ H=⊤) → ∀ f : ChS3 →* ChS3, H.map f ≤ H := by
    rintro (eq|rfl|eq)
    · exact chFullBothExtremes (.inl eq)
    · exact characteristicS3CubesOpening.2.1
    · exact chFullBothExtremes (.inr eq)
  exact ⟨⟨ne,fun h => chNormalFromCharacteristic (chCharacteristicFromFull (full h))⟩,
    ⟨fun h => ne (chNormalFromCharacteristic h),fun h => chCharacteristicFromFull (full h)⟩,
    ⟨fun h => ne (chNormalFromCharacteristic (chCharacteristicFromFull h)),full⟩⟩

end SmallSubgroupTables

end

section

section SmallDihedralNormalizer

open Finset Subgroup
open Arche.Lessons.Homomorphisms.Automorphisms

private theorem chD4CentresAsSquareValues :
    center ChD4 = characteristicD4Centre ∧
    ∀ x : ChD4, x ∈ characteristicD4Centre ↔ ∃ y : ChD4, y^2 = x := by
  refine ⟨SetLike.coe_injective automorphismsD4ConjugacyAndCentre.2.2.2.2.2,?_⟩
  exact (by decide : ∀ x : ChD4, x ∈ chDCentre ↔ ∃ y : ChD4, y^2=x)

private theorem chQ8CentresAsSquareValues :
    center ChQ8 = characteristicQuaternionCentre ∧
    ∀ x : ChQ8, x ∈ characteristicQuaternionCentre ↔ ∃ y : ChQ8, y^2 = x := by
  constructor
  · ext x
    rw [Subgroup.mem_center_iff]
    exact (by decide : ∀ x : ChQ8, (∀ a : ChQ8, a*x=x*a) ↔ x ∈ chQcentr) x
  · exact (by decide : ∀ x : ChQ8, x ∈ chQcentr ↔ ∃ y : ChQ8, y^2=x)

private theorem chD4CardRotations : Nat.card characteristicD4Rotations = 4 :=
  (charNamedCard _ _).trans (by decide)

private theorem chD4CardCentre : Nat.card characteristicD4Centre = 2 :=
  (charNamedCard _ _).trans (by decide)

private theorem chD4CardReflection : Nat.card characteristicD4Reflection = 2 :=
  (charNamedCard _ _).trans (by decide)

private theorem chD4CardK₁ : Nat.card characteristicD4K₁ = 4 :=
  (charNamedCard _ _).trans (by decide)

private theorem chD4Card : Nat.card ChD4 = 8 :=
  Nat.card_eq_fintype_card.trans (by decide)

private theorem chD4GenRots :
    IsCyclic characteristicD4Rotations := by
  let g : characteristicD4Rotations := ⟨chDR,show chDR ∈ chDRots by decide⟩
  refine isCyclic_iff_exists_zpowers_eq_top.mpr ⟨g,top_unique ?_⟩
  intro x _
  obtain ⟨k,eq⟩ := (by decide : ∀ x : ChD4, x ∈ chDRots →
      ∃ k : Fin 4, chDR^k.val = x) x.val x.property
  exact (show g^k.val=x from Subtype.ext eq) ▸ npow_mem_zpowers g k.val

private def chD4KleinValue (x : ChV4) : characteristicD4K₁ :=
  ⟨chDR^(2*x.toAdd.1.val) * chDS^x.toAdd.2.val, by
    exact (by decide : ∀ x : ChV4, chDR^(2*x.toAdd.1.val) * chDS^x.toAdd.2.val ∈ chDK₁) x⟩

private noncomputable def chD4KleinEquiv : ChV4 ≃* characteristicD4K₁ := by
  let f : ChV4 →* characteristicD4K₁ :=
    { toFun := chD4KleinValue
      map_one' := Subtype.ext (by decide)
      map_mul' := fun a b => Subtype.ext ((by decide : ∀ x y : ChV4,
        (chD4KleinValue (x*y) : ChD4) = chD4KleinValue x * chD4KleinValue y) a b) }
  apply MulEquiv.ofBijective f
  apply (Nat.bijective_iff_injective_and_card f).mpr
  exact ⟨fun a b eq => (by decide : ∀ x y : ChV4, (chD4KleinValue x : ChD4) =
    chD4KleinValue y → x=y) a b (congrArg Subtype.val eq),
    (Nat.card_eq_fintype_card.trans (by decide : Fintype.card ChV4=4)).trans chD4CardK₁.symm⟩

private theorem chD4RotationsNormaliser :
    normalizer (characteristicD4Rotations : Set ChD4) = ⊤ := by
  have normal := chNormalFromCharacteristic characteristicD4RotationsCharacteristic
  exact normalizer_eq_top_iff.mpr normal

private theorem chD4CentreNormaliser :
    normalizer (characteristicD4Centre : Set ChD4) = ⊤ := by
  rw [← chD4CentresAsSquareValues.1]
  exact normalizer_eq_top_iff.mpr inferInstance

private theorem chD4KleinNormaliser :
    normalizer (characteristicD4K₁ : Set ChD4) = ⊤ :=
  normalizer_eq_top_iff.mpr characteristicD4K₁AndK₂NormalNotCharacteristic.2.2.1

private theorem chD4ReflectionNormaliser :
    normalizer (characteristicD4Reflection : Set ChD4) = characteristicD4K₁ := by
  ext g
  rw [Subgroup.mem_normalizer_iff]
  exact (by decide : ∀ g : ChD4, (∀ h : ChD4, h ∈ chDSmall ↔ g*h*g⁻¹ ∈ chDSmall) ↔ g ∈ chDK₁) g

private theorem chD4RotationsCentraliser :
    centralizer (characteristicD4Rotations : Set ChD4) = characteristicD4Rotations := by
  ext g
  rw [Subgroup.mem_centralizer_iff]
  exact (by decide : ∀ g : ChD4, (∀ h ∈ chDRots, h*g=g*h) ↔ g ∈ chDRots) g

private theorem chD4ReflectionCentraliser :
    centralizer (characteristicD4Reflection : Set ChD4) = characteristicD4K₁ := by
  ext g
  rw [Subgroup.mem_centralizer_iff]
  exact (by decide : ∀ g : ChD4, (∀ h ∈ chDSmall, h*g=g*h) ↔ g ∈ chDK₁) g

private theorem chD4KleinCentraliser :
    centralizer (characteristicD4K₁ : Set ChD4) = characteristicD4K₁ := by
  ext g
  rw [Subgroup.mem_centralizer_iff]
  exact (by decide : ∀ g : ChD4, (∀ h ∈ chDK₁, h*g=g*h) ↔ g ∈ chDK₁) g

private theorem chD4CentreCentraliser :
    centralizer (characteristicD4Centre : Set ChD4) = ⊤ :=
  centralizer_eq_top_iff_subset.mpr (chD4CentresAsSquareValues.1 ▸ le_rfl)

private theorem chNCRelIndex {G : Type*} [Group G] (H : Subgroup G) :
    (centralizer (H : Set G)).relIndex (normalizer (H : Set G)) * Nat.card (centralizer (H : Set G)) =
      Nat.card (normalizer (H : Set G)) := by
  have e := (centralizer (H : Set G)).relIndex_mul_card (K := normalizer (H : Set G))
  rwa [inf_eq_left.mpr (centralizer_le_normalizer (H : Set G))] at e

private def chNCRow {G : Type*} [Group G] (H N C : Subgroup G) (q a : ℕ) : Prop :=
  normalizer (H : Set G) = N ∧ centralizer (H : Set G) = C ∧ C.relIndex N = q ∧
    Nat.card (MulAut H) = a

theorem characteristicD4NOverCTable :
    chNCRow characteristicD4Rotations ⊤ characteristicD4Rotations 2 2 ∧
    chNCRow characteristicD4Centre ⊤ ⊤ 1 1 ∧
    chNCRow characteristicD4Reflection characteristicD4K₁ characteristicD4K₁ 1 1 ∧
    chNCRow characteristicD4K₁ ⊤ characteristicD4K₁ 2 6 := by
  have twoAuto (H : Subgroup ChD4) (size : Nat.card H=2) : Nat.card (MulAut H)=1 := by
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let e : H ≃* AutomorphismsCyclic 2 := mulEquivOfPrimeCardEq size
      (show Nat.card (AutomorphismsCyclic 2)=2 from Nat.card_zmod 2)
    exact (Nat.card_congr (MulAut.congr e).toEquiv).trans automorphismsSmallCyclicCounts.1
  have c4 : Nat.card (MulAut characteristicD4Rotations)=2 := by
    let e : AutomorphismsCyclic 4 ≃* characteristicD4Rotations := by
      exact Eq.mp (congrArg (fun n => Multiplicative (ZMod n) ≃* characteristicD4Rotations)
        chD4CardRotations) (zmodCyclicMulEquiv chD4GenRots)
    exact (Nat.card_congr (MulAut.congr e.symm).toEquiv).trans automorphismsSmallCyclicCounts.2.2.1
  have v4 : Nat.card (MulAut characteristicD4K₁)=6 :=
    (Nat.card_congr (MulAut.congr chD4KleinEquiv.symm).toEquiv).trans automorphismsV4TableAndOrders.2.2.2.1
  refine ⟨⟨chD4RotationsNormaliser,chD4RotationsCentraliser,?_,c4⟩,
    ⟨chD4CentreNormaliser,chD4CentreCentraliser,?_,twoAuto _ chD4CardCentre⟩,
    ⟨chD4ReflectionNormaliser,chD4ReflectionCentraliser,?_,twoAuto _ chD4CardReflection⟩,
    ⟨chD4KleinNormaliser,chD4KleinCentraliser,?_,v4⟩⟩
  · have eq := chNCRelIndex characteristicD4Rotations
    rw [chD4RotationsNormaliser,chD4RotationsCentraliser,card_top,chD4CardRotations,chD4Card] at eq
    omega
  · exact relIndex_self _
  · exact relIndex_self _
  · have eq := chNCRelIndex characteristicD4K₁
    rw [chD4KleinNormaliser,chD4KleinCentraliser,card_top,chD4CardK₁,chD4Card] at eq
    omega

theorem characteristicD4NOverCInducedActions :
    chDS * chDR * chDS⁻¹ = chDR⁻¹ ∧
    chDR * chDR^2 * chDR⁻¹ = chDR^2 ∧
    chDR * chDS * chDR⁻¹ = chDR^2*chDS ∧
    chDR * (chDR^2 * chDS) * chDR⁻¹ = chDS ∧
    (∀ k : Fin 4, chDR * (chDR^k.val*chDS) = chDR^(k.val+1)*chDS ∧
      (chDR^k.val*chDS) * chDR ≠ chDR^(k.val+1)*chDS) := by
  exact ⟨by decide,by decide,by decide,by decide,by decide⟩

theorem characteristicD4NormalityNontransitive :
    (characteristicD4Reflection.subgroupOf characteristicD4K₁).Normal ∧
    characteristicD4K₁.Normal ∧ ¬ characteristicD4Reflection.Normal ∧
    ∀ (u v : characteristicD4K₁), u*v=v*u := by
  have comm : ∀ (u v : characteristicD4K₁), u*v=v*u := by
    intro u v
    exact Subtype.ext ((by decide : ∀ u v : ChD4, u ∈ chDK₁ → v ∈ chDK₁ → u*v=v*u)
      u.val v.val u.property v.property)
  refine ⟨⟨fun a ha g => ?_⟩,characteristicD4K₁AndK₂NormalNotCharacteristic.2.2.1,?_,comm⟩
  · simpa only [comm g a,mul_assoc,mul_inv_cancel,mul_one] using ha
  · intro hn
    exact (by decide : chDR*chDS*chDR⁻¹ ∉ chDSmall)
      (hn.conj_mem chDS (show chDS ∈ chDSmall by decide) chDR)

local instance : characteristicD4K₂.Normal :=
  characteristicD4K₁AndK₂NormalNotCharacteristic.2.2.2.1

private noncomputable def chD4QuotientToReflection :
    (ChD4 ⧸ characteristicD4K₂) ≃* characteristicD4Reflection := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact mulEquivOfPrimeCardEq characteristicD4K₁AndK₂NormalNotCharacteristic.2.1 chD4CardReflection

noncomputable def characteristicD4ShiftEndomorphism : ChD4 →* ChD4 :=
  characteristicD4Reflection.subtype.comp
    (chD4QuotientToReflection.toMonoidHom.comp (QuotientGroup.mk' characteristicD4K₂))

theorem characteristicD4CharacteristicNotFullyInvariant :
    characteristicD4ShiftEndomorphism.ker = characteristicD4K₂ ∧
    characteristicD4ShiftEndomorphism chDR = chDS ∧ characteristicD4ShiftEndomorphism chDS = chDS ∧
    characteristicD4Rotations.map characteristicD4ShiftEndomorphism = characteristicD4Reflection ∧
    ¬ characteristicD4Rotations.map characteristicD4ShiftEndomorphism ≤ characteristicD4Rotations := by
  have ker : characteristicD4ShiftEndomorphism.ker = characteristicD4K₂ := by
    ext x
    rw [MonoidHom.mem_ker]
    change ((chD4QuotientToReflection (QuotientGroup.mk x) : characteristicD4Reflection) : ChD4) = 1 ↔ _
    rw [show (1 : ChD4) = ((1 : characteristicD4Reflection) : ChD4) from rfl, Subtype.coe_inj]
    exact (show chD4QuotientToReflection (QuotientGroup.mk x) = 1 ↔ x ∈ characteristicD4K₂ by
      rw [map_eq_one_iff _ chD4QuotientToReflection.injective, QuotientGroup.eq_one_iff])
  have moves (x : ChD4) (h : x ∉ characteristicD4K₂) : characteristicD4ShiftEndomorphism x = chDS := by
    have inS : characteristicD4ShiftEndomorphism x ∈ chDSmall :=
      (chD4QuotientToReflection (QuotientGroup.mk x)).property
    rcases (Finset.mem_insert.mp inS) with id | other
    · exact (h (show x ∈ characteristicD4K₂ by
        rw [← ker]
        exact MonoidHom.mem_ker.mpr id)).elim
    · exact Finset.mem_singleton.mp other
  have gr := moves chDR (show chDR ∉ chDK₂ by decide)
  have gs := moves chDS (show chDS ∉ chDK₂ by decide)
  have span : zpowers chDS = characteristicD4Reflection := by
    apply charNamedCyclicSubgroup _ _
    · decide
    · intro x hx
      obtain ⟨k,hk⟩ := (by decide : ∀ x : ChD4, x ∈ chDSmall →
        ∃ k : Fin 2, chDS^k.val = x) x hx
      exact ⟨k.val,hk⟩
  have mapRot : characteristicD4Rotations.map characteristicD4ShiftEndomorphism = characteristicD4Reflection := by
    rw [← chD4RotationsAsPowers,MonoidHom.map_zpowers,gr,span]
  refine ⟨ker,gr,gs,mapRot,?_⟩
  rw [mapRot]
  exact fun sub => (by decide : chDS ∉ chDRots) (sub (show chDS ∈ chDSmall by decide))

end SmallDihedralNormalizer

end

section

section SmallAlternatingSubgroups

open Finset Subgroup
open Arche.Lessons.Homomorphisms.Automorphisms
open scoped Pointwise

private abbrev ChS4 := Equiv.Perm (Fin 4)
private abbrev ChA4 := alternatingGroup (Fin 4)
private abbrev chAt (i j : Fin 4) : ChS4 := Equiv.swap i j
private def chAa : ChA4 := ⟨chAt 0 1 * chAt 1 2, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
private def chAa' : ChA4 := ⟨chAt 0 1 * chAt 1 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
private def chAb : ChA4 := ⟨chAt 0 1 * chAt 2 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
private def chAd : ChA4 := ⟨chAt 0 2 * chAt 1 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
private def chAe : ChA4 := ⟨chAt 0 3 * chAt 1 2, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
private def chAV : Finset ChA4 := {1,chAb,chAd,chAe}
private def chACycles : Finset ChA4 := Finset.univ.filter fun x => x≠1 ∧ x^3=1
private def chADoubles : Finset ChA4 := Finset.univ.filter fun x => x≠1 ∧ x^2=1

def characteristicA4Klein : Subgroup ChA4 := charNamedSubgroup chAV (by decide) (by decide)
def characteristicA4FirstDoubleLine : Subgroup ChA4 :=
  charNamedSubgroup {1,chAb} (by decide) (by decide)
private def chA4ThirdDoubleLine : Subgroup ChA4 :=
  charNamedSubgroup {1,chAe} (by decide) (by decide)

private theorem chA4Card : Nat.card ChA4 = 12 :=
  Nat.card_eq_fintype_card.trans (by decide)

private theorem chA4CycleOrder (x : ChA4) : x ∈ chACycles ↔ orderOf x = 3 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  simp only [orderOf_eq_prime_iff, chACycles, Finset.mem_filter, Finset.mem_univ, true_and, and_comm]

private theorem chA4DoubleOrder (x : ChA4) : x ∈ chADoubles ↔ orderOf x = 2 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  simp only [orderOf_eq_prime_iff, chADoubles, Finset.mem_filter, Finset.mem_univ, true_and, and_comm]

theorem characteristicA4TypeCounts :
    chACycles.card = 8 ∧ chADoubles = {chAb,chAd,chAe} ∧ chADoubles.card = 3 ∧
    ∀ x : ChA4, x ∈ chAV ↔ x ∉ chACycles := by
  exact ⟨by decide,by decide,by decide,by decide⟩

private theorem chA4CardKlein : Nat.card characteristicA4Klein = 4 :=
  (charNamedCard _ _).trans (by decide)

theorem characteristicA4UniqueFour (H : Subgroup ChA4) (size : Nat.card H=4) :
    H = characteristicA4Klein := by
  have le : H ≤ characteristicA4Klein := by
    intro x hx
    apply (characteristicA4TypeCounts.2.2.2 x).mpr
    intro c
    have d := orderOf_dvd_natCard (⟨x,hx⟩ : H)
    rw [← orderOf_injective H.subtype Subtype.coe_injective, size] at d
    change orderOf x ∣ 4 at d
    rw [(chA4CycleOrder x).mp c] at d
    exact (by decide : ¬ (3:ℕ) ∣ 4) d
  exact Subgroup.eq_of_le_of_card_ge le (chA4CardKlein.trans size.symm).le

theorem characteristicA4NoSubgroupOfOrderSix (H : Subgroup ChA4) : Nat.card H ≠ 6 := by
  intro card
  have index : H.index = 2 := by
    have e := H.card_mul_index
    rw [chA4Card,card] at e
    omega
  let _ := normal_of_index_eq_two index
  have inSquare (x : ChA4) : x^2 ∈ H := by
    have order : Nat.card (ChA4 ⧸ H) = 2 := index
    have square : (QuotientGroup.mk' H x)^2=1 := order ▸ (pow_card_eq_one' (x := QuotientGroup.mk' H x))
    exact (QuotientGroup.eq_one_iff _).mp ((map_pow (QuotientGroup.mk' H) x 2).trans square)
  have incl : (chACycles : Set ChA4) ⊆ H := by
    intro x hx
    have mul := inSquare (x^2)
    have cub := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2.2
    have id : (x^2)^2 = x := by rw [← pow_mul, show 2*2=3+1 by decide, pow_succ,cub,one_mul]
    exact id ▸ mul
  have count := Set.ncard_le_ncard incl (Set.toFinite (H : Set ChA4))
  rw [Set.ncard_coe_finset,characteristicA4TypeCounts.1] at count
  change 8 ≤ Nat.card H at count
  omega

theorem characteristicA4KleinAndConjugation :
    characteristicA4Klein.Characteristic ∧
    (∀ f : ChA4 →* ChA4, characteristicA4Klein.map f ≤ characteristicA4Klein) ∧
    chAa*chAb*chAa⁻¹ = chAe ∧ chAa*chAe*chAa⁻¹ = chAd ∧ chAa*chAd*chAa⁻¹ = chAb ∧
    characteristicA4FirstDoubleLine.map (conjugationAutomorphism chAa).toMonoidHom =
      chA4ThirdDoubleLine ∧ centralizer (characteristicA4Klein : Set ChA4) = characteristicA4Klein := by
  have char : characteristicA4Klein.Characteristic := by
    apply characteristic_iff_map_eq.mpr
    intro f
    apply characteristicA4UniqueFour
    exact (Nat.card_congr (characteristicA4Klein.equivMapOfInjective f.toMonoidHom f.injective).symm.toEquiv).trans
      chA4CardKlein
  have full : ∀ f : ChA4 →* ChA4, characteristicA4Klein.map f ≤ characteristicA4Klein :=
    chFullFromPowerValues characteristicA4Klein 3
      (by decide : ∀ x : ChA4, x ∈ chAV ↔ ∃ y : ChA4, y^3=x)
  refine ⟨char,full,by decide,by decide,by decide,
    charNamedMapFinset _ _ _ _ _ _ _ (by decide),?_⟩
  ext g
  rw [Subgroup.mem_centralizer_iff]
  exact (by decide : ∀ g : ChA4, (∀ h ∈ chAV, h*g=g*h) ↔ g ∈ chAV) g

theorem characteristicA4NormalInsideCharacteristic :
    (characteristicA4FirstDoubleLine.subgroupOf characteristicA4Klein).Normal ∧
    characteristicA4Klein.Characteristic ∧ ¬ characteristicA4FirstDoubleLine.Normal := by
  have comm (u v : characteristicA4Klein) : u*v=v*u :=
    Subtype.ext ((by decide : ∀ u v : ChA4, u ∈ chAV → v ∈ chAV → u*v=v*u)
      u.val v.val u.property v.property)
  refine ⟨⟨fun a ha g => ?_⟩,characteristicA4KleinAndConjugation.1,?_⟩
  · simpa only [comm g a,mul_assoc,mul_inv_cancel,mul_one] using ha
  · intro hn
    exact (by decide : chAa*chAb*chAa⁻¹ ∉ ({1,chAb} : Finset ChA4))
      (hn.conj_mem chAb (show chAb ∈ ({1,chAb} : Finset ChA4) by decide) chAa)

private theorem chA4GenerationBySix : closure ({chAa,chAb} : Set ChA4) = ⊤ := by
  let H := closure ({chAa,chAb} : Set ChA4)
  have a : chAa ∈ H := subset_closure (by simp)
  have b : chAb ∈ H := subset_closure (by simp)
  have da := orderOf_dvd_natCard (⟨chAa,a⟩ : H)
  have db := orderOf_dvd_natCard (⟨chAb,b⟩ : H)
  rw [← orderOf_injective H.subtype Subtype.coe_injective] at da db
  change orderOf chAa ∣ Nat.card H at da
  change orderOf chAb ∣ Nat.card H at db
  rw [(chA4CycleOrder _).mp (by decide)] at da
  rw [(chA4DoubleOrder _).mp (by decide)] at db
  have six : 6 ∣ Nat.card H := (by decide : Nat.Coprime 3 2).mul_dvd_of_dvd_of_dvd da db
  have twelve := H.card_subgroup_dvd_card
  rw [chA4Card] at twelve
  have bound := Nat.le_of_dvd (by decide : 0<12) twelve
  have zero : Nat.card H ≠ 0 := Nat.card_pos.ne'
  have notSix := characteristicA4NoSubgroupOfOrderSix H
  have all : Nat.card H = Nat.card ChA4 := by rw [chA4Card]; omega
  exact Subgroup.eq_top_of_card_eq H all

theorem characteristicA4AmbientThreeCycleCentraliserByOrbit :
    centralizer ({(chAa : ChS4)} : Set ChS4) = zpowers (chAa : ChS4) ∧
    Nat.card (centralizer ({(chAa : ChS4)} : Set ChS4))=3 ∧
    (∀ g : ChS4, g ∈ centralizer ({(chAa : ChS4)} : Set ChS4) →
      g*(chAa' : ChS4)=(chAa' : ChS4)*g → g=1) := by
  let c := (chAa : ChS4)
  let orbit := Finset.univ.image fun g : ChS4 => g*c*g⁻¹
  have asSet : Set.range (fun g : ChS4 => g*c*g⁻¹) = (orbit : Set ChS4) := by
    ext x
    simp [orbit]
  have count : Nat.card (Set.range (fun g : ChS4 => g*c*g⁻¹)) = 8 := by
    rw [asSet]
    change Nat.card orbit = 8
    rw [Nat.card_eq_fintype_card,Fintype.card_coe]
    decide
  have n := (Arche.Lessons.Cosets.Conjugation.conjugationOrbitClassCardinalityDividesGroupOrder c).2.1
  rw [count,show Nat.card ChS4=24 by rw [Nat.card_eq_fintype_card]; decide] at n
  have size : Nat.card (centralizer ({c} : Set ChS4))=3 :=
    Nat.eq_of_mul_eq_mul_left (by decide : 0 < 8)
      (show 8 * Nat.card (centralizer ({c} : Set ChS4)) = 8 * 3 from n)
  have incl : zpowers c ≤ centralizer ({c} : Set ChS4) :=
    zpowers_le.mpr (mem_centralizer_singleton_iff.mpr (Commute.refl c))
  have cyc : Nat.card (zpowers c)=3 := by
    rw [Nat.card_zpowers]
    exact (orderOf_injective (alternatingGroup (Fin 4)).subtype Subtype.coe_injective chAa).trans
      ((chA4CycleOrder _).mp (by decide))
  refine ⟨(Subgroup.eq_of_le_of_card_ge incl (size.trans cyc.symm).le).symm,size,?_⟩
  intro g h comm
  have hc := (mem_centralizer_singleton_iff.mp h).eq
  exact (by decide : ∀ g : ChS4, g*(chAa : ChS4)=(chAa : ChS4)*g →
    g*(chAa' : ChS4)=(chAa' : ChS4)*g → g=1) g hc comm

theorem characteristicA4AutomorphismsByOrdersAndConjugation :
    Nat.card (MulAut ChA4) = 24 := by
  let images (f : MulAut ChA4) : chACycles × chADoubles :=
    (⟨f chAa,(chA4CycleOrder _).mpr ((f.orderOf_eq chAa).trans ((chA4CycleOrder _).mp (by decide)))⟩,
      ⟨f chAb,(chA4DoubleOrder _).mpr ((f.orderOf_eq chAb).trans ((chA4DoubleOrder _).mp (by decide)))⟩)
  have inj : Function.Injective images := by
    intro f g h
    have a : f chAa = g chAa := congrArg (fun r : chACycles × chADoubles => r.1.val) h
    have b : f chAb = g chAb := congrArg (fun r : chACycles × chADoubles => r.2.val) h
    have hom := MonoidHom.eq_of_eqOn_dense chA4GenerationBySix
      (f := f.toMonoidHom) (g := g.toMonoidHom) (by
        intro x hx
        simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
        rcases hx with rfl|rfl
        · exact a
        · exact b)
    exact MulEquiv.ext fun x => DFunLike.congr_fun hom x
  have bound := Nat.card_le_card_of_injective images inj
  have aCard : Nat.card chACycles = 8 := Nat.card_eq_fintype_card.trans (by decide)
  have bCard : Nat.card chADoubles = 3 := Nat.card_eq_fintype_card.trans (by decide)
  rw [Nat.card_prod,aCard,bCard] at bound
  let conj : ChS4 →* MulAut ChA4 := MulAut.conjNormal
  have conjInj : Function.Injective conj := by
    intro g h same
    have a : g * (chAa : ChS4) * g⁻¹ = h * (chAa : ChS4) * h⁻¹ :=
      congrArg (fun f : MulAut ChA4 => (f chAa : ChS4)) same
    have b : g * (chAa' : ChS4) * g⁻¹ = h * (chAa' : ChS4) * h⁻¹ :=
      congrArg (fun f : MulAut ChA4 => (f chAa' : ChS4)) same
    have comm (x : ChS4) (same : g*x*g⁻¹=h*x*h⁻¹) :
        (h⁻¹*g)*x=x*(h⁻¹*g) := by
      calc
        (h⁻¹*g)*x = h⁻¹*(g*x*g⁻¹)*g := by group
        _ = h⁻¹*(h*x*h⁻¹)*g := by rw [same]
        _ = x*(h⁻¹*g) := by group
    have mem : h⁻¹*g ∈ centralizer ({(chAa : ChS4)} : Set ChS4) :=
      mem_centralizer_singleton_iff.mpr (comm _ a)
    have one := characteristicA4AmbientThreeCycleCentraliserByOrbit.2.2 (h⁻¹*g) mem (comm _ b)
    have eq := congrArg (fun x : ChS4 => h*x) one
    simpa only [← mul_assoc,mul_inv_cancel,one_mul,mul_one] using eq
  have lower := Nat.card_le_card_of_injective conj conjInj
  rw [show Nat.card ChS4=24 by rw [Nat.card_eq_fintype_card]; decide] at lower
  omega

end SmallAlternatingSubgroups

end

section

section SmallCharacteristicCounterexamples

open Finset Subgroup
open Arche.Lessons.Homomorphisms.Automorphisms

/-- Doubling is invertible in \(\mathbf Q\), with inverse division by two. -/
def characteristicRationalDoubling : ℚ ≃+ ℚ where
  toFun x := 2*x
  invFun x := x/2
  left_inv x := by ring
  right_inv x := by ring
  map_add' x y := by ring

def characteristicIntegersInsideRationals : AddSubgroup ℚ := (Int.castAddHom ℚ).range

theorem characteristicRationalProperInclusion :
    characteristicIntegersInsideRationals.map characteristicRationalDoubling.toAddMonoidHom <
      characteristicIntegersInsideRationals ∧
    (1/2 : ℚ) ∈ characteristicIntegersInsideRationals.map
      characteristicRationalDoubling.symm.toAddMonoidHom ∧
    (1/2 : ℚ) ∉ characteristicIntegersInsideRationals := by
  have preserve : characteristicIntegersInsideRationals.map
      characteristicRationalDoubling.toAddMonoidHom ≤ characteristicIntegersInsideRationals := by
    rintro y ⟨x, ⟨z,rfl⟩, rfl⟩
    exact ⟨2*z, by simp [characteristicRationalDoubling]⟩
  have half : (1/2 : ℚ) ∉ characteristicIntegersInsideRationals := by
    rintro ⟨z,h⟩
    have d := congrArg Rat.den h
    change (z : ℚ).den = (1/2 : ℚ).den at d
    norm_num at d
  refine ⟨lt_of_le_of_ne preserve ?_, ⟨1,⟨1,by simp⟩,rfl⟩,half⟩
  intro eq
  have one : (1 : ℚ) ∈ characteristicIntegersInsideRationals := ⟨1,by simp⟩
  rw [← eq] at one
  obtain ⟨x,hx,he⟩ := AddSubgroup.mem_map.mp one
  change (2 : ℚ)*x = 1 at he
  exact half (show (1/2 : ℚ) ∈ characteristicIntegersInsideRationals from
    (by linarith : x = (1/2 : ℚ)) ▸ hx)

private abbrev ChC2 := AutomorphismsCyclic 2
private def chCt : ChC2 := automorphismsCyclicGenerator 2
private def chC2ToS3 (x : ChC2) : ChS3 := chSx^x.toAdd.val
private def chC2ToS3Hom : ChC2 →* ChS3 :=
  { toFun := chC2ToS3
    map_one' := by decide
    map_mul' := (by decide : ∀ x y : ChC2, chC2ToS3 (x*y) = chC2ToS3 x * chC2ToS3 y) }

def characteristicCentreProjectionEndomorphism : (ChC2 × ChS3) →* (ChC2 × ChS3) :=
  (1 : ChC2 × ChS3 →* ChC2).prod (chC2ToS3Hom.comp (MonoidHom.fst ChC2 ChS3))

theorem characteristicProductCentreEndomorphismWitness :
    center (ChC2 × ChS3) = (⊤ : Subgroup ChC2).prod (⊥ : Subgroup ChS3) ∧
    (chCt,1) ∈ center (ChC2 × ChS3) ∧
    characteristicCentreProjectionEndomorphism (chCt,1) = (1,chSx) ∧
    characteristicCentreProjectionEndomorphism (chCt,1) ∉ center (ChC2 × ChS3) ∧
    (∀ y : ChC2 × ChS3, y ∈ characteristicCentreProjectionEndomorphism.range ↔
      y = 1 ∨ y = (1,chSx)) ∧ (1,chSy) ∉ characteristicCentreProjectionEndomorphism.range := by
  have cen : center (ChC2 × ChS3) = (⊤ : Subgroup ChC2).prod (⊥ : Subgroup ChS3) := by
    rw [Arche.Lessons.Cosets.CentreAndCentralisers.centreEx11Product, automorphismsS3CentreTrivial,
      Subgroup.center_eq_top]
  have range : ∀ y : ChC2 × ChS3, y ∈ characteristicCentreProjectionEndomorphism.range ↔
      y = 1 ∨ y = (1,chSx) := by
    exact (by decide : ∀ y : ChC2 × ChS3,
      (∃ x : ChC2 × ChS3, characteristicCentreProjectionEndomorphism x = y) ↔
      y = 1 ∨ y = (1,chSx))
  refine ⟨cen, ?_, by decide,?_,range,?_⟩
  · rw [cen]
    exact ⟨trivial,Subgroup.one_mem _⟩
  · intro central
    have commute := Subgroup.mem_center_iff.mp central (1,chSy)
    exact (by decide : chSy*chSx ≠ chSx*chSy) (congrArg Prod.snd commute)
  · rw [range]
    decide

theorem characteristicV4NOverCProper :
    chNCRow (⊤ : Subgroup ChV4) ⊤ ⊤ 1 6 := by
  have ab : center ChV4 = ⊤ := Subgroup.center_eq_top
  refine ⟨normalizer_eq_top_iff.mpr inferInstance,?_,relIndex_self _,?_⟩
  · exact centralizer_eq_top_iff_subset.mpr (by rw [ab])
  · exact (Nat.card_congr (MulAut.congr (Subgroup.topEquiv : (⊤ : Subgroup ChV4) ≃* ChV4)).toEquiv).trans
      automorphismsV4TableAndOrders.2.2.2.1

theorem characteristicPrimeOrTrivialAllCharacteristic
    {G : Type*} [Group G] [Finite G] (size : Nat.card G ≤ 3) (H : Subgroup G) :
    H.Characteristic := by
  have d := H.card_subgroup_dvd_card
  have positive : 0 < Nat.card G := Nat.card_pos
  have positiveH : 0 < Nat.card H := Nat.card_pos
  have cases : Nat.card H = 1 ∨ Nat.card H = Nat.card G := by
    have h := Nat.le_of_dvd positive d
    have gCases : Nat.card G=1 ∨ Nat.card G=2 ∨ Nat.card G=3 := by omega
    rcases gCases with e|e|e
    · omega
    · rw [e] at d
      rcases (Nat.dvd_prime Nat.prime_two).mp d with q|q <;> omega
    · rw [e] at d
      rcases (Nat.dvd_prime Nat.prime_three).mp d with q|q <;> omega
  apply chCharacteristicFromFull
  rcases cases with bot|top
  · exact chFullBothExtremes (.inl ((Subgroup.eq_bot_iff_card H).mpr bot))
  · exact chFullBothExtremes (.inr (Subgroup.eq_top_of_card_eq H top))

end SmallCharacteristicCounterexamples

end

section

section SmallSubgroupsTableVerification

open Finset Subgroup
open Arche.Lessons.Homomorphisms.Automorphisms

set_option maxHeartbeats 1500000
set_option maxRecDepth 18000

private theorem chCarrierIdentifies {G : Type*} [Group G] {H K : Subgroup G} {S T : Set G}
    (h : (H : Set G) = S) (k : (K : Set G) = T) (eq : S = T) : H = K :=
  SetLike.coe_injective (h.trans (eq.trans k.symm))

theorem characteristicD4Types (H : Subgroup ChD4) :
    (H.Characteristic ↔ H=⊥ ∨ H=characteristicD4Centre ∨ H=characteristicD4Rotations ∨ H=⊤) ∧
    ((∀ f : ChD4 →* ChD4, H.map f ≤ H) ↔ H=⊥ ∨ H=characteristicD4Centre ∨ H=⊤) := by
  obtain ⟨S,rep,_,normal⟩ := chClosedCarrier H
  have asD4 : ∀ S ∈ chNormalLists ChD4, S = {1} ∨ S = chDCentre ∨ S = chDRots ∨
      S = chDK₁ ∨ S = chDK₂ ∨ S = Finset.univ := by decide
  have fullyC : ∀ f : ChD4 →* ChD4, characteristicD4Centre.map f ≤ characteristicD4Centre :=
    chFullFromPowerValues _ 2 chD4CentresAsSquareValues.2
  have charF : H.Characteristic → H=⊥ ∨ H=characteristicD4Centre ∨ H=characteristicD4Rotations ∨ H=⊤ := by
    intro h
    rcases asD4 S (normal.mp (chNormalFromCharacteristic h)) with z|c|r|k₁|k₂|g
    · exact (chExtremeFromCarrier H S rep (.inl z)).imp_right fun top => .inr (.inr top)
    · exact .inr (.inl (chCarrierIdentifies rep rfl (congrArg _ c)))
    · exact .inr (.inr (.inl (chCarrierIdentifies rep rfl (congrArg _ r))))
    · have eq : H=characteristicD4K₁ := chCarrierIdentifies rep rfl (congrArg _ k₁)
      exact (characteristicD4K₁AndK₂NormalNotCharacteristic.2.2.2.2.1 (eq ▸ h)).elim
    · have eq : H=characteristicD4K₂ := chCarrierIdentifies rep rfl (congrArg _ k₂)
      exact (characteristicD4K₁AndK₂NormalNotCharacteristic.2.2.2.2.2 (eq ▸ h)).elim
    · exact (chExtremeFromCarrier H S rep (.inr g)).imp_right fun top => .inr (.inr top)
  refine ⟨⟨charF,?_⟩,⟨?_,?_⟩⟩
  · rintro (z|rfl|rfl|g)
    · exact chCharacteristicFromFull (chFullBothExtremes (.inl z))
    · exact chCharacteristicFromFull fullyC
    · exact characteristicD4RotationsCharacteristic
    · exact chCharacteristicFromFull (chFullBothExtremes (.inr g))
  · intro full
    rcases charF (chCharacteristicFromFull full) with z|c|rfl|g
    · exact .inl z
    · exact .inr (.inl c)
    · exact (characteristicD4CharacteristicNotFullyInvariant.2.2.2.2
        (full characteristicD4ShiftEndomorphism)).elim
    · exact .inr (.inr g)
  · rintro (z|rfl|g)
    · exact chFullBothExtremes (.inl z)
    · exact fullyC
    · exact chFullBothExtremes (.inr g)

theorem characteristicQuaternionTypes (H : Subgroup ChQ8) :
    (H.Characteristic ↔ H=⊥ ∨ H=characteristicQuaternionCentre ∨ H=⊤) ∧
    ((∀ f : ChQ8 →* ChQ8, H.map f ≤ H) ↔ H=⊥ ∨ H=characteristicQuaternionCentre ∨ H=⊤) := by
  obtain ⟨S,rep,closed,_⟩ := chClosedCarrier H
  have list : ∀ S ∈ chClosedLists ChQ8, S = {1} ∨ S = chQcentr ∨ S = chQaxis chQi ∨
      S = chQaxis chQj ∨ S = chQaxis chQk ∨ S = Finset.univ := by decide
  have chars : H.Characteristic → H=⊥ ∨ H=characteristicQuaternionCentre ∨ H=⊤ := by
    intro h
    rcases list S closed with z|c|i|j|k|g
    · exact (chExtremeFromCarrier H S rep (.inl z)).imp_right fun top => .inr top
    · exact .inr (.inl (chCarrierIdentifies rep rfl (congrArg _ c)))
    · have e : H=characteristicQuaternionI := chCarrierIdentifies rep rfl (congrArg _ i)
      exact (characteristicQuaternionAxesNormalNotCharacteristic.2.2.2.2.2.2.1 (e ▸ h)).elim
    · have e : H=characteristicQuaternionJ := chCarrierIdentifies rep rfl (congrArg _ j)
      exact (characteristicQuaternionAxesNormalNotCharacteristic.2.2.2.2.2.2.2.1 (e ▸ h)).elim
    · have e : H=characteristicQuaternionK := chCarrierIdentifies rep rfl (congrArg _ k)
      exact (characteristicQuaternionAxesNormalNotCharacteristic.2.2.2.2.2.2.2.2 (e ▸ h)).elim
    · exact (chExtremeFromCarrier H S rep (.inr g)).imp_right fun top => .inr top
  have full : (H=⊥ ∨ H=characteristicQuaternionCentre ∨ H=⊤) → ∀ f : ChQ8 →* ChQ8, H.map f ≤ H := by
    rintro (z|rfl|g)
    · exact chFullBothExtremes (.inl z)
    · exact chFullFromPowerValues _ 2 chQ8CentresAsSquareValues.2
    · exact chFullBothExtremes (.inr g)
  exact ⟨⟨chars,fun h => chCharacteristicFromFull (full h)⟩,
    ⟨fun h => chars (chCharacteristicFromFull h),full⟩⟩

private theorem chA4SmallCyclicNotNormal (H : Subgroup ChA4) (hn : H.Normal)
    (size : Nat.card H=2 ∨ Nat.card H=3) : False := by
  have large : 1 < Nat.card H := by omega
  let _ := (Finite.one_lt_card_iff_nontrivial (α := H)).mp large
  obtain ⟨x,nx⟩ := exists_ne (1 : H)
  let orbit := Finset.univ.image fun g : ChA4 => g*x.val*g⁻¹
  have incl : (orbit : Set ChA4) ⊆ H := by
    intro y hy
    obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    exact hn.conj_mem _ x.property g
  have count := Set.ncard_le_ncard incl (Set.toFinite (H : Set ChA4))
  rw [Set.ncard_coe_finset] at count
  change orbit.card ≤ Nat.card H at count
  have d := orderOf_dvd_natCard x
  rcases size with two|three
  · rw [two] at d count
    rcases (Nat.dvd_prime Nat.prime_two).mp d with q|q
    · exact nx (orderOf_eq_one_iff.mp q)
    · have xOrder : orderOf (x : ChA4) = 2 := (orderOf_injective H.subtype Subtype.coe_injective x).trans q
      have nc := (by decide : ∀ a : ChA4, a ∈ chADoubles →
        (Finset.univ.image fun g : ChA4 => g*a*g⁻¹).card=3) x ((chA4DoubleOrder _).mpr xOrder)
      exact (by omega : ¬ 3 ≤ 2) (nc ▸ count)
  · rw [three] at d count
    rcases (Nat.dvd_prime Nat.prime_three).mp d with q|q
    · exact nx (orderOf_eq_one_iff.mp q)
    · have xOrder : orderOf (x : ChA4) = 3 := (orderOf_injective H.subtype Subtype.coe_injective x).trans q
      have nc := (by decide : ∀ a : ChA4, a ∈ chACycles →
        (Finset.univ.image fun g : ChA4 => g*a*g⁻¹).card=4) x ((chA4CycleOrder _).mpr xOrder)
      exact (by omega : ¬ 4 ≤ 3) (nc ▸ count)

private theorem chA4NormalCarrier (H : Subgroup ChA4) (hn : H.Normal) :
    H=⊥ ∨ H=characteristicA4Klein ∨ H=⊤ := by
  have d := H.card_subgroup_dvd_card
  rw [chA4Card] at d
  have pos : 0 < Nat.card H := Nat.card_pos
  have bound := Nat.le_of_dvd (by decide : 0<12) d
  have cases : Nat.card H=1 ∨ Nat.card H=2 ∨ Nat.card H=3 ∨ Nat.card H=4 ∨
      Nat.card H=6 ∨ Nat.card H=12 := by
    have test : ∀ k : Fin 13, k.val ∣ 12 →
        k.val=1 ∨ k.val=2 ∨ k.val=3 ∨ k.val=4 ∨ k.val=6 ∨ k.val=12 := by decide
    exact test ⟨Nat.card H,Nat.lt_succ_of_le bound⟩ d
  rcases cases with one|two|three|four|six|twelve
  · exact .inl ((Subgroup.eq_bot_iff_card H).mpr one)
  · exact (chA4SmallCyclicNotNormal H hn (.inl two)).elim
  · exact (chA4SmallCyclicNotNormal H hn (.inr three)).elim
  · exact .inr (.inl (characteristicA4UniqueFour H four))
  · exact (characteristicA4NoSubgroupOfOrderSix H six).elim
  · exact .inr (.inr (Subgroup.eq_top_of_card_eq H (twelve.trans chA4Card.symm)))

theorem characteristicA4Types (H : Subgroup ChA4) :
    (H.Normal ↔ H=⊥ ∨ H=characteristicA4Klein ∨ H=⊤) ∧
    (H.Characteristic ↔ H=⊥ ∨ H=characteristicA4Klein ∨ H=⊤) ∧
    ((∀ f : ChA4 →* ChA4, H.map f ≤ H) ↔ H=⊥ ∨ H=characteristicA4Klein ∨ H=⊤) := by
  have full : (H=⊥ ∨ H=characteristicA4Klein ∨ H=⊤) → ∀ f : ChA4 →* ChA4, H.map f ≤ H := by
    rintro (z|rfl|g)
    · exact chFullBothExtremes (.inl z)
    · exact characteristicA4KleinAndConjugation.2.1
    · exact chFullBothExtremes (.inr g)
  exact ⟨⟨chA4NormalCarrier H,fun h => chNormalFromCharacteristic (chCharacteristicFromFull (full h))⟩,
    ⟨fun h => chA4NormalCarrier H (chNormalFromCharacteristic h),
      fun h => chCharacteristicFromFull (full h)⟩,
    ⟨fun h => chA4NormalCarrier H (chNormalFromCharacteristic (chCharacteristicFromFull h)),full⟩⟩

theorem characteristicSmallClosedAndNormalCounts :
    ((chClosedLists ChV4).card=5 ∧ (chNormalLists ChV4).card=5) ∧
    ((chClosedLists ChC4).card=3 ∧ (chNormalLists ChC4).card=3) ∧
    ((chClosedLists ChS3).card=6 ∧ (chNormalLists ChS3).card=3) ∧
    ((chClosedLists ChD4).card=10 ∧ (chNormalLists ChD4).card=6) ∧
    ((chClosedLists ChQ8).card=6 ∧ (chNormalLists ChQ8).card=6) := by
  exact ⟨⟨by decide,by decide⟩,⟨by decide,by decide⟩,⟨by decide,by decide⟩,
    ⟨by decide,by decide⟩,⟨by decide,by decide⟩⟩

end SmallSubgroupsTableVerification

end

section

section SmallAlternatingSubgroupCounts

open Finset Subgroup
open scoped Pointwise

set_option maxRecDepth 18000
set_option maxHeartbeats 1500000

private theorem chSubgroupOfClosedCarrier {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (S : Finset G) (h : S ∈ chClosedLists G) :
    ∃ H : Subgroup G, (H : Set G) = S ∧ Nat.card H = S.card := by
  obtain ⟨_,one,mul,inv⟩ := Finset.mem_filter.mp h
  have div (a : G) (ha : a ∈ S) (b : G) (hb : b ∈ S) : a/b ∈ S := by
    rw [div_eq_mul_inv]
    exact mul (Finset.mem_mul.mpr ⟨a,ha,b⁻¹,inv (Finset.mem_inv.mpr ⟨b,hb,rfl⟩),rfl⟩)
  exact ⟨charNamedSubgroup S one div,rfl,charNamedCard one div⟩

private def chA4TwoCarriers : Finset (Finset ChA4) := {{1,chAb},{1,chAd},{1,chAe}}
private def chA4CycleCarriers : Finset (Finset ChA4) :=
  chACycles.image fun x => {1,x,x^2}
private def chA4FullCarriers : Finset (Finset ChA4) :=
  ({({1} : Finset ChA4),chAV, Finset.univ} : Finset (Finset ChA4)) ∪ chA4TwoCarriers ∪ chA4CycleCarriers

private theorem chA4PrimeCarrier (H : Subgroup ChA4) (S : Finset ChA4) (carrier : (H : Set ChA4) = S)
    {p : ℕ} (size : Nat.card H = p) (prime : Nat.Prime p) :
    ∃ x : ChA4, x ∈ S ∧ orderOf x=p ∧ ∀ y : ChA4, y ∈ S ↔ y ∈ zpowers x := by
  have nontriv : Nontrivial H := (Finite.one_lt_card_iff_nontrivial (α := H)).mp (size.symm ▸ prime.one_lt)
  let _ := nontriv
  obtain ⟨x,nx⟩ := exists_ne (1 : H)
  have d := orderOf_dvd_natCard x
  rw [size] at d
  have xorder : orderOf (x : ChA4) = p := by
    rw [show orderOf (x : ChA4) = orderOf x from orderOf_injective H.subtype Subtype.coe_injective x]
    rcases (Nat.dvd_prime prime).mp d with q|q
    · exact (nx (orderOf_eq_one_iff.mp q)).elim
    · exact q
  have span : zpowers (x : ChA4) = H := by
    apply Subgroup.eq_of_le_of_card_ge (zpowers_le.mpr x.property)
    rw [Nat.card_zpowers,xorder,size]
  have mem (y : ChA4) : y ∈ H ↔ y ∈ S := by
    change y ∈ (H : Set ChA4) ↔ _
    rw [carrier,Finset.mem_coe]
  exact ⟨x,(mem _).mp x.property,xorder,fun y => (mem y).symm.trans (span.symm ▸ Iff.rfl)⟩

theorem characteristicA4AllTenSubgroups :
    chClosedLists ChA4 = chA4FullCarriers ∧ chA4FullCarriers.card=10 ∧
    chA4TwoCarriers.card=3 ∧ chA4CycleCarriers.card=4 := by
  refine ⟨?_,by decide,by decide,by decide⟩
  apply Finset.Subset.antisymm
  · intro S closed
    obtain ⟨H,rep,card⟩ := chSubgroupOfClosedCarrier S closed
    have d := H.card_subgroup_dvd_card
    rw [chA4Card,card] at d
    have bound := Nat.le_of_dvd (by decide : 0<12) d
    have cases : S.card=1 ∨ S.card=2 ∨ S.card=3 ∨ S.card=4 ∨ S.card=6 ∨ S.card=12 :=
      (by decide : ∀ k : Fin 13, k.val ∣ 12 →
        k.val=1 ∨ k.val=2 ∨ k.val=3 ∨ k.val=4 ∨ k.val=6 ∨ k.val=12)
        ⟨S.card,Nat.lt_succ_of_le bound⟩ d
    have ofCarrier {T : Finset ChA4} (eq : (H : Set ChA4) = T) :
        S = T := Finset.coe_injective (rep.symm.trans eq)
    rcases cases with one|two|three|four|six|twelve
    · have h := (Subgroup.eq_bot_iff_card H).mpr (card.trans one)
      have e : S = {1} := ofCarrier (by rw [h]; simp)
      rw [e]
      decide
    · obtain ⟨x,_,ord,hspan⟩ := chA4PrimeCarrier H S rep (card.trans two) Nat.prime_two
      have xm := (chA4DoubleOrder x).mpr ord
      have cardP : ({1,x} : Finset ChA4).card=2 :=
        (by decide : ∀ a : ChA4, a ∈ chADoubles → ({1,a} : Finset ChA4).card=2) x xm
      have eq : S = {1,x} := by
        symm
        apply Finset.eq_of_subset_of_card_le ?_ (by rw [two,cardP])
        intro y hy
        apply (hspan y).mpr
        rcases Finset.mem_insert.mp hy with e|e
        · rw [e]; exact one_mem _
        · rw [Finset.mem_singleton.mp e]; exact mem_zpowers x
      rw [eq]
      exact (by decide : ∀ a : ChA4, a ∈ chADoubles → {1,a} ∈ chA4FullCarriers) x xm
    · obtain ⟨x,_,ord,hspan⟩ := chA4PrimeCarrier H S rep (card.trans three) Nat.prime_three
      have xm := (chA4CycleOrder x).mpr ord
      have cardP : ({1,x,x^2} : Finset ChA4).card=3 :=
        (by decide : ∀ a : ChA4, a ∈ chACycles → ({1,a,a^2} : Finset ChA4).card=3) x xm
      have eq : S = {1,x,x^2} := by
        symm
        apply Finset.eq_of_subset_of_card_le ?_ (by rw [three,cardP])
        intro y hy
        apply (hspan y).mpr
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with e|e|e
        · rw [e]; exact one_mem _
        · rw [e]; exact mem_zpowers x
        · rw [e]; exact npow_mem_zpowers x 2
      rw [eq]
      exact Finset.mem_union.mpr (.inr (Finset.mem_image.mpr ⟨x,xm,rfl⟩))
    · have h := characteristicA4UniqueFour H (card.trans four)
      rw [ofCarrier (by rw [h]; rfl : (H : Set ChA4) = chAV)]
      decide
    · exact (characteristicA4NoSubgroupOfOrderSix H (card.trans six)).elim
    · have h := Subgroup.eq_top_of_card_eq H ((card.trans twelve).trans chA4Card.symm)
      have e : S = Finset.univ := ofCarrier (by rw [h]; simp)
      rw [e]
      decide
  · intro S h
    have allClosed : ∀ S : chA4FullCarriers, 1 ∈ S.val ∧ S.val*S.val ⊆ S.val ∧ S.val⁻¹ ⊆ S.val := by decide
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),allClosed ⟨S,h⟩⟩

private def chA4NormalCarriers : Finset (Finset ChA4) := {{1}, chAV, Finset.univ}

theorem characteristicA4ExactlyThreeNormalCarriers :
    chNormalLists ChA4 = chA4NormalCarriers ∧ chA4NormalCarriers.card=3 := by
  refine ⟨Finset.Subset.antisymm ?_ ?_,by decide⟩
  · intro S hS
    obtain ⟨closed,_⟩ := Finset.mem_filter.mp hS
    obtain ⟨H,carrier,_⟩ := chSubgroupOfClosedCarrier S closed
    have hn : H.Normal := by
      refine ⟨fun a ha g => ?_⟩
      change g*a*g⁻¹ ∈ (H : Set ChA4)
      rw [carrier,Finset.mem_coe]
      have aS : a ∈ S := by
        change a ∈ (H : Set ChA4) at ha
        rwa [carrier,Finset.mem_coe] at ha
      exact (Finset.mem_filter.mp hS).2 a aS g
    have identify {T : Finset ChA4} (he : (H : Set ChA4) = T) : S=T :=
      Finset.coe_injective (carrier.symm.trans he)
    rcases (characteristicA4Types H).1.mp hn with bot|k|top
    · have eq : S = {1} := identify (by rw [bot]; simp)
      rw [eq]
      decide
    · have eq : S = chAV := identify (by rw [k]; rfl)
      rw [eq]
      decide
    · have eq : S = Finset.univ := identify (by rw [top]; simp)
      rw [eq]
      decide
  · intro S hs
    have incl : ∀ F : chA4NormalCarriers,
        F.val ∈ chA4FullCarriers ∧ ∀ a ∈ F.val, ∀ b : ChA4, b*a*b⁻¹ ∈ F.val := by decide
    obtain ⟨h,n⟩ := incl ⟨S,hs⟩
    exact Finset.mem_filter.mpr ⟨characteristicA4AllTenSubgroups.1.symm ▸ h,n⟩

end SmallAlternatingSubgroupCounts

end

section

section SmallCounterexampleMinimality

open Finset Subgroup
open Arche.Lessons.Homomorphisms.Automorphisms

private theorem chBelowPrimeOrder {G : Type*} [Group G] (H K : Subgroup G)
    (incl : H ≤ K) {p : ℕ} (size : Nat.card K=p) (prime : Nat.Prime p) :
    H=⊥ ∨ H=K := by
  let L := H.subgroupOf K
  have equ : Nat.card L = Nat.card H := Nat.card_congr (Subgroup.subgroupOfEquivOfLe incl).toEquiv
  have d := L.card_subgroup_dvd_card
  rw [equ,size] at d
  rcases (Nat.dvd_prime prime).mp d with q|q
  · exact .inl ((Subgroup.eq_bot_iff_card H).mpr q)
  · let _ : Finite K := (Nat.card_pos_iff.mp (size.symm ▸ prime.pos)).2
    exact .inr (Subgroup.eq_of_le_of_card_ge incl (size.trans q.symm).le)

private theorem chS3NormalityTransitive (H K : Subgroup ChS3) (inc : H ≤ K)
    (inner : (H.subgroupOf K).Normal) (outer : K.Normal) : H.Normal := by
  rcases (characteristicS3Types K).1.mp outer with b|rfl|rfl
  · have eq : H=⊥ := le_bot_iff.mp (b ▸ inc)
    exact eq.symm ▸ inferInstance
  · have size : Nat.card characteristicS3Alternating = 3 := (charNamedCard _ _).trans (by decide)
    rcases chBelowPrimeOrder H _ inc size Nat.prime_three with b|a
    · exact b.symm ▸ inferInstance
    · exact a.symm ▸ outer
  · constructor
    intro x hx g
    exact inner.conj_mem ⟨x,trivial⟩ hx ⟨g,trivial⟩

private theorem chD4BelowRotationsNormal (H : Subgroup ChD4) (inc : H ≤ characteristicD4Rotations) :
    H.Normal := by
  let L := H.subgroupOf characteristicD4Rotations
  have card : Nat.card L = Nat.card H := Nat.card_congr (Subgroup.subgroupOfEquivOfLe inc).toEquiv
  have d := L.card_subgroup_dvd_card
  rw [card,chD4CardRotations] at d
  have b := Nat.le_of_dvd (by decide : 0<4) d
  have alternatives : Nat.card H=1 ∨ Nat.card H=2 ∨ Nat.card H=4 :=
    (by decide : ∀ i : Fin 5, i.val ∣ 4 → i.val=1 ∨ i.val=2 ∨ i.val=4) ⟨_,Nat.lt_succ_of_le b⟩ d
  rcases alternatives with one|two|four
  · rw [(Subgroup.eq_bot_iff_card H).mpr one]; infer_instance
  · have le : H ≤ characteristicD4Centre := by
      intro x hx
      apply (by decide : ∀ y : ChD4, y ∈ chDRots → y^2=1 → y ∈ chDCentre) x (inc hx)
      have p := pow_card_eq_one' (x := (⟨x,hx⟩ : H))
      rw [two] at p
      exact congrArg Subtype.val p
    have eq := Subgroup.eq_of_le_of_card_ge le (chD4CardCentre.trans two.symm).le
    rw [eq,← chD4CentresAsSquareValues.1]
    infer_instance
  · have eq := Subgroup.eq_of_le_of_card_ge inc (chD4CardRotations.trans four.symm).le
    exact eq.symm ▸ chNormalFromCharacteristic characteristicD4RotationsCharacteristic

private abbrev ChD5 := DihedralGroup 5
private def chD5r : ChD5 := DihedralGroup.r 1
private def chD5s : ChD5 := DihedralGroup.sr 0
private def chD5rot : Finset ChD5 := {1,chD5r,chD5r^2,chD5r^3,chD5r^4}
private def chD5Rotations : Subgroup ChD5 := charNamedSubgroup chD5rot (by decide) (by decide)
private theorem chD5CardRotations : Nat.card chD5Rotations=5 :=
  (charNamedCard _ _).trans (by decide)

private theorem chD5RotationsNormal : chD5Rotations.Normal := by
  have idx : chD5Rotations.index=2 := by
    have eq := chD5Rotations.card_mul_index
    rw [chD5CardRotations,show Nat.card ChD5=10 by rw [Nat.card_eq_fintype_card]; decide] at eq
    omega
  exact normal_of_index_eq_two idx

private theorem chD5ProperNormalInsideRotations (K : Subgroup ChD5) (normal : K.Normal)
    (proper : K≠⊤) : K ≤ chD5Rotations := by
  intro x hx
  by_contra xrot
  have r2 : chD5r^2 ∈ K := by
    have conj := normal.conj_mem x hx chD5r
    have product := K.mul_mem conj (K.inv_mem hx)
    have eq := (by decide : ∀ y : ChD5, y ∉ chD5rot →
      (chD5r*y*chD5r⁻¹)*y⁻¹=chD5r^2) x xrot
    exact eq ▸ product
  have r : chD5r ∈ K :=
    (by decide : (chD5r^2)^3=chD5r) ▸ K.pow_mem r2 3
  apply proper
  apply top_unique
  intro y _
  obtain ⟨j,eq⟩ := (by decide : ∀ x : ChD5, x ∉ chD5rot → ∀ y : ChD5,
    ∃ j : Fin 5, chD5r^j.val=y ∨ chD5r^j.val*x=y) x xrot y
  rcases eq with e|e
  · exact e ▸ K.pow_mem r j.val
  · exact e ▸ K.mul_mem (K.pow_mem r j.val) hx

private theorem chD5CentreTrivial : center ChD5 = ⊥ := by
  ext x
  rw [Subgroup.mem_bot]
  constructor
  · intro central
    have all := Subgroup.mem_center_iff.mp central
    have rot := (by decide : ∀ x : ChD5, chD5r*x=x*chD5r → x ∈ chD5rot) x (all chD5r)
    exact (by decide : ∀ x : ChD5, x ∈ chD5rot → chD5s*x=x*chD5s → x=1) x rot (all chD5s)
  · rintro rfl
    exact one_mem _

private theorem chNormalInsideCharacteristicS3 (H K : Subgroup ChS3) (inc : H≤K)
    (inner : (H.subgroupOf K).Normal) (outer : K.Characteristic) : H.Normal :=
  chS3NormalityTransitive H K inc inner (chNormalFromCharacteristic outer)

private theorem chNormalInsideCharacteristicD4 (H K : Subgroup ChD4) (inc : H≤K)
    (inner : (H.subgroupOf K).Normal) (outer : K.Characteristic) : H.Normal := by
  rcases (characteristicD4Types K).1.mp outer with z|c|r|g
  · have eq : H=⊥ := le_bot_iff.mp (z ▸ inc)
    exact eq.symm ▸ inferInstance
  · rcases chBelowPrimeOrder H K inc (c ▸ chD4CardCentre) Nat.prime_two with b|eq
    · exact b.symm ▸ inferInstance
    · exact eq.symm ▸ chNormalFromCharacteristic outer
  · exact chD4BelowRotationsNormal H (r ▸ inc)
  · subst K
    exact ⟨fun x hx y => inner.conj_mem ⟨x,trivial⟩ hx ⟨y,trivial⟩⟩

private theorem chNormalInsideCharacteristicD5 (H K : Subgroup ChD5) (inc : H≤K)
    (inner : (H.subgroupOf K).Normal) (outer : K.Characteristic) : H.Normal := by
  by_cases k : K=⊤
  · subst K
    exact ⟨fun x hx y => inner.conj_mem ⟨x,trivial⟩ hx ⟨y,trivial⟩⟩
  have subK := chD5ProperNormalInsideRotations K (chNormalFromCharacteristic outer) k
  rcases chBelowPrimeOrder H _ (inc.trans subK) chD5CardRotations Nat.prime_five with b|r
  · exact b.symm ▸ inferInstance
  · exact r.symm ▸ chD5RotationsNormal

theorem characteristicSmallCentresFullInvariance :
    (∀ f : ChS3 →* ChS3, (center ChS3).map f ≤ center ChS3) ∧
    (∀ f : ChD4 →* ChD4, (center ChD4).map f ≤ center ChD4) ∧
    (∀ f : ChQ8 →* ChQ8, (center ChQ8).map f ≤ center ChQ8) ∧
    (∀ f : ChD5 →* ChD5, (center ChD5).map f ≤ center ChD5) := by
  exact ⟨chFullBothExtremes (.inl automorphismsS3CentreTrivial), chD4CentresAsSquareValues.1.symm ▸
    chFullFromPowerValues _ 2 chD4CentresAsSquareValues.2, chQ8CentresAsSquareValues.1.symm ▸
    chFullFromPowerValues _ 2 chQ8CentresAsSquareValues.2, chFullBothExtremes (.inl chD5CentreTrivial)⟩

theorem characteristicNormalityTransitiveSmallCases :
    (∀ H K : Subgroup ChS3, H≤K → (H.subgroupOf K).Normal → K.Normal → H.Normal) ∧
    (∀ H : Subgroup ChQ8, H.Normal) :=
  ⟨chS3NormalityTransitive, Arche.Lessons.Cosets.NormalSubgroups.exercise02QuaternionAllNormal⟩

theorem characteristicNormalInsideCharacteristicSmallCases :
    (∀ H K : Subgroup ChS3, H≤K → (H.subgroupOf K).Normal → K.Characteristic → H.Normal) ∧
    (∀ H K : Subgroup ChD4, H≤K → (H.subgroupOf K).Normal → K.Characteristic → H.Normal) ∧
    (∀ H : Subgroup ChQ8, H.Normal) ∧
    (∀ H K : Subgroup ChD5, H≤K → (H.subgroupOf K).Normal → K.Characteristic → H.Normal) :=
  ⟨chNormalInsideCharacteristicS3,chNormalInsideCharacteristicD4,
    Arche.Lessons.Cosets.NormalSubgroups.exercise02QuaternionAllNormal,chNormalInsideCharacteristicD5⟩

end SmallCounterexampleMinimality

end

section

section SmallCounterexamplesTransport

open Subgroup

private theorem chAllNormalOfCommuting {G : Type*} [Group G]
    (commute : ∀ a b : G, a*b=b*a) (H : Subgroup G) : H.Normal := by
  refine ⟨fun x hx g => ?_⟩
  simpa only [commute g x,mul_assoc,mul_inv_cancel,mul_one] using hx

private theorem chCharacteristicMapEquiv {G N : Type*} [Group G] [Group N]
    (e : G ≃* N) {K : Subgroup G} (h : K.Characteristic) : (K.map e.toMonoidHom).Characteristic := by
  apply characteristic_iff_map_le.mpr
  intro f _
  rintro ⟨y,⟨x,hx,rfl⟩,rfl⟩
  let transport : MulAut G := (e.trans f).trans e.symm
  have move := characteristic_iff_le_comap.mp h transport hx
  exact ⟨transport x,move,e.apply_symm_apply _⟩

private theorem chTransferNormalChain {G N : Type*} [Group G] [Group N]
    (e : G ≃* N) {H K : Subgroup G} (inc : H ≤ K) (hn : (H.subgroupOf K).Normal)
    (conclude : ((H.map e.toMonoidHom).subgroupOf (K.map e.toMonoidHom)).Normal →
      (H.map e.toMonoidHom).Normal)
    : H.Normal := by
  let A := H.map e.toMonoidHom
  let B := K.map e.toMonoidHom
  let restr := K.equivMapOfInjective e.toMonoidHom e.injective
  have map : (H.subgroupOf K).map restr.toMonoidHom = A.subgroupOf B := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y.val,hy,rfl⟩
    · rintro ⟨y,hy,eq⟩
      have hyK : y ∈ K := inc hy
      exact ⟨⟨y,hyK⟩,hy,Subtype.ext eq⟩
  have inner : (A.subgroupOf B).Normal := map ▸ hn.map restr.toMonoidHom restr.surjective
  have out := conclude inner
  have back : A.comap e.toMonoidHom = H := by
    ext x
    constructor
    · rintro ⟨y,hy,eq⟩
      exact e.injective eq ▸ hy
    · intro h
      exact ⟨x,h,rfl⟩
  exact back ▸ out.comap e.toMonoidHom

private theorem chCentreFullEquiv {G N : Type*} [Group G] [Group N]
    (e : G ≃* N) (full : ∀ f : N →* N, (center N).map f ≤ center N) :
    ∀ f : G →* G, (center G).map f ≤ center G := by
  intro f y hy
  obtain ⟨x,hx,rfl⟩ := Subgroup.mem_map.mp hy
  have cmp (a : G) : e a ∈ center N ↔ a ∈ center G := by
    simp only [Subgroup.mem_center_iff]
    constructor
    · intro h t
      apply e.injective
      simpa only [map_mul] using h (e t)
    · intro h t
      obtain ⟨u,rfl⟩ := e.surjective t
      simpa only [map_mul] using congrArg e (h u)
  let transport := e.toMonoidHom.comp (f.comp e.symm.toMonoidHom)
  have hy : e (f x) ∈ (center N).map transport :=
    ⟨e x,(cmp _).mpr hx,by simp [transport]⟩
  exact (cmp _).mp (full transport hy)

/-- The cases supplied by the classification of groups of order less than eight,
or order eight after excluding the square group. -/
theorem characteristicNormalityTransitiveUnderSmallClassification {G : Type*} [Group G]
    (classified : (∀ x y : G, x*y=y*x) ∨ Nonempty (G ≃* ChS3) ∨ Nonempty (G ≃* ChQ8))
    (H K : Subgroup G) (inc : H ≤ K) (inn : (H.subgroupOf K).Normal) (out : K.Normal) : H.Normal := by
  rcases classified with ab|iso|iso
  · exact chAllNormalOfCommuting ab H
  · obtain ⟨e⟩ := iso
    exact chTransferNormalChain e inc inn (fun inner =>
      chS3NormalityTransitive _ _ (map_mono inc) inner (out.map e.toMonoidHom e.surjective))
  · obtain ⟨e⟩ := iso
    exact chTransferNormalChain e inc inn (fun _ =>
      Arche.Lessons.Cosets.NormalSubgroups.exercise02QuaternionAllNormal _)

/-- The four nonabelian cases supplied by the classification below order twelve. -/
theorem characteristicNormalInsideCharacteristicUnderSmallClassification {G : Type*} [Group G]
    (classified : (∀ x y : G, x*y=y*x) ∨ Nonempty (G ≃* ChS3) ∨ Nonempty (G ≃* ChD4) ∨
      Nonempty (G ≃* ChQ8) ∨ Nonempty (G ≃* ChD5))
    (H K : Subgroup G) (inc : H ≤ K) (inn : (H.subgroupOf K).Normal) (out : K.Characteristic) : H.Normal := by
  rcases classified with ab|iso|iso|iso|iso
  · exact chAllNormalOfCommuting ab H
  · obtain ⟨e⟩ := iso
    exact chTransferNormalChain e inc inn (fun inner =>
      chNormalInsideCharacteristicS3 _ _ (map_mono inc) inner (chCharacteristicMapEquiv e out))
  · obtain ⟨e⟩ := iso
    exact chTransferNormalChain e inc inn (fun inner =>
      chNormalInsideCharacteristicD4 _ _ (map_mono inc) inner (chCharacteristicMapEquiv e out))
  · obtain ⟨e⟩ := iso
    exact chTransferNormalChain e inc inn (fun _ =>
      Arche.Lessons.Cosets.NormalSubgroups.exercise02QuaternionAllNormal _)
  · obtain ⟨e⟩ := iso
    exact chTransferNormalChain e inc inn (fun inner =>
      chNormalInsideCharacteristicD5 _ _ (map_mono inc) inner (chCharacteristicMapEquiv e out))

theorem characteristicCentreFullyInvariantUnderSmallClassification {G : Type*} [Group G]
    (classified : (∀ x y : G, x*y=y*x) ∨ Nonempty (G ≃* ChS3) ∨ Nonempty (G ≃* ChD4) ∨
      Nonempty (G ≃* ChQ8) ∨ Nonempty (G ≃* ChD5)) :
    ∀ f : G →* G, (center G).map f ≤ center G := by
  rcases classified with ab|iso|iso|iso|iso
  · have c : center G = ⊤ := by
      ext z
      simp only [Subgroup.mem_center_iff,Subgroup.mem_top,iff_true]
      exact fun a => ab a z
    exact chFullBothExtremes (.inr c)
  · obtain ⟨e⟩ := iso
    exact chCentreFullEquiv e characteristicSmallCentresFullInvariance.1
  · obtain ⟨e⟩ := iso
    exact chCentreFullEquiv e characteristicSmallCentresFullInvariance.2.1
  · obtain ⟨e⟩ := iso
    exact chCentreFullEquiv e characteristicSmallCentresFullInvariance.2.2.1
  · obtain ⟨e⟩ := iso
    exact chCentreFullEquiv e characteristicSmallCentresFullInvariance.2.2.2

end SmallCounterexamplesTransport

end

section

section SmallNormalizerImages

open Subgroup
open Arche.Lessons.Homomorphisms.Automorphisms

private def chA4KleinValue (x : ChV4) : characteristicA4Klein :=
  ⟨chAb^x.toAdd.1.val * chAd^x.toAdd.2.val, by
    exact (by decide : ∀ x : ChV4, chAb^x.toAdd.1.val * chAd^x.toAdd.2.val ∈ chAV) x⟩

private noncomputable def chA4KleinEquiv : ChV4 ≃* characteristicA4Klein := by
  let f : ChV4 →* characteristicA4Klein :=
    { toFun := chA4KleinValue
      map_one' := Subtype.ext (by decide)
      map_mul' := fun a b => Subtype.ext ((by decide : ∀ x y : ChV4,
        (chA4KleinValue (x*y) : ChA4) = chA4KleinValue x * chA4KleinValue y) a b) }
  apply MulEquiv.ofBijective f
  apply (Nat.bijective_iff_injective_and_card f).mpr
  exact ⟨fun a b eq => (by decide : ∀ x y : ChV4, (chA4KleinValue x : ChA4) =
    chA4KleinValue y → x=y) a b (congrArg Subtype.val eq),
    (Nat.card_eq_fintype_card.trans (by decide : Fintype.card ChV4=4)).trans chA4CardKlein.symm⟩

local instance : characteristicA4Klein.Normal :=
  chNormalFromCharacteristic characteristicA4KleinAndConjugation.1

private def chA4OnKlein : ChA4 →* MulAut characteristicA4Klein := MulAut.conjNormal

private theorem chA4OnKleinKernel : chA4OnKlein.ker = characteristicA4Klein := by
  refine Eq.trans ?_ characteristicA4KleinAndConjugation.2.2.2.2.2.2
  ext g
  rw [MonoidHom.mem_ker,Subgroup.mem_centralizer_iff]
  constructor
  · intro eq h hm
    have same := congrArg (fun f : MulAut characteristicA4Klein => (f ⟨h,hm⟩ : ChA4)) eq
    change g*h*g⁻¹=h at same
    have right := congrArg (fun x : ChA4 => x*g) same.symm
    simpa only [mul_assoc,inv_mul_cancel,mul_one] using right
  · intro comm
    apply MulEquiv.ext
    intro x
    apply Subtype.ext
    change g*x.val*g⁻¹=x.val
    rw [← comm _ x.property,mul_assoc,mul_inv_cancel,mul_one]

private noncomputable def chA4NCImageIntoS3 : (ChA4 ⧸ characteristicA4Klein) →* ChS3 :=
  let e := (QuotientGroup.quotientMulEquivOfEq chA4OnKleinKernel.symm).trans
    (QuotientGroup.quotientKerEquivRange chA4OnKlein)
  let intoAut := chA4OnKlein.range.subtype.comp e.toMonoidHom
  (automorphismsV4ByTable.toMonoidHom.comp (MulAut.congr chA4KleinEquiv.symm).toMonoidHom).comp intoAut

theorem characteristicA4NOverCImageOfOrderThree :
    Function.Injective chA4NCImageIntoS3 ∧ Nat.card chA4NCImageIntoS3.range=3 ∧
    chA4NCImageIntoS3.range = characteristicS3Alternating := by
  have inj : Function.Injective chA4NCImageIntoS3 :=
    (automorphismsV4ByTable.injective.comp (MulAut.congr chA4KleinEquiv.symm).injective).comp
      (Subtype.coe_injective.comp (MulEquiv.injective _))
  have card : Nat.card chA4NCImageIntoS3.range = 3 := by
    rw [← Nat.card_congr (MonoidHom.ofInjective inj).toEquiv]
    change characteristicA4Klein.index=3
    have m := characteristicA4Klein.card_mul_index
    rw [chA4CardKlein,chA4Card] at m
    omega
  have incl : chA4NCImageIntoS3.range ≤ characteristicS3Alternating := by
    intro x hx
    apply (characteristicS3CubeRoots x).mpr
    have pow := pow_card_eq_one' (x := (⟨x,hx⟩ : chA4NCImageIntoS3.range))
    rw [card] at pow
    exact congrArg Subtype.val pow
  have three : Nat.card characteristicS3Alternating = 3 := (charNamedCard _ _).trans (by decide)
  exact ⟨inj,card,Subgroup.eq_of_le_of_card_ge incl (three.trans card.symm).le⟩

private theorem chNormalizerImageOrder {G : Type*} [Group G] (H : Subgroup G) :
    Nat.card H.normalizerMonoidHom.range =
      (centralizer (H : Set G)).relIndex (normalizer (H : Set G)) := by
  rw [← Nat.card_congr (QuotientGroup.quotientKerEquivRange H.normalizerMonoidHom).toEquiv]
  unfold Subgroup.relIndex
  exact congrArg Subgroup.index H.normalizerMonoidHom_ker

theorem characteristicD4NOverCImageFillsRotationAutomorphisms :
    Function.Surjective characteristicD4Rotations.normalizerMonoidHom := by
  obtain ⟨normal,central,q,autos⟩ := characteristicD4NOverCTable.1
  have n : Nat.card characteristicD4Rotations.normalizerMonoidHom.range=2 :=
    (chNormalizerImageOrder characteristicD4Rotations).trans (by rw [normal,central,q])
  exact MonoidHom.range_eq_top.mp (Subgroup.eq_top_of_card_eq _ (n.trans autos.symm))

private def chD4ConjugationKleinGenerator : MulAut characteristicD4K₁ :=
  characteristicD4K₁.normalizerMonoidHom ⟨chDR,by rw [chD4KleinNormaliser]; trivial⟩

theorem characteristicD4NOverCImageGeneratedByRotating :
    characteristicD4K₁.normalizerMonoidHom.range = zpowers chD4ConjugationKleinGenerator ∧
    orderOf chD4ConjugationKleinGenerator=2 := by
  obtain ⟨normal,central,q,_⟩ := characteristicD4NOverCTable.2.2.2
  have n : Nat.card characteristicD4K₁.normalizerMonoidHom.range=2 :=
    (chNormalizerImageOrder characteristicD4K₁).trans (by rw [normal,central,q])
  have mem : chD4ConjugationKleinGenerator ∈ characteristicD4K₁.normalizerMonoidHom.range :=
    ⟨_,rfl⟩
  have nontriv : chD4ConjugationKleinGenerator ≠ 1 := by
    intro same
    have h := congrArg (fun f : MulAut characteristicD4K₁ =>
      (f ⟨chDS,show chDS ∈ chDK₁ by decide⟩ : ChD4)) same
    change chDR*chDS*chDR⁻¹=chDS at h
    exact (by decide : chDR*chDS*chDR⁻¹ ≠ chDS) h
  have eq := chBelowPrimeOrder (zpowers chD4ConjugationKleinGenerator)
    _ (zpowers_le.mpr mem) n Nat.prime_two
  rcases eq with bot|eq
  · exfalso
    exact nontriv (by rw [← mem_bot,← bot]; exact mem_zpowers _)
  · have size := congrArg (fun H : Subgroup (MulAut characteristicD4K₁) => Nat.card H) eq
    rw [Nat.card_zpowers,n] at size
    exact ⟨eq.symm,size⟩

end SmallNormalizerImages

end

section

private theorem charExPowerRootsFullyInvariant {G : Type*} [Group G] (H : Subgroup G)
    (n : ℕ) (desc : ∀ x, x ∈ H ↔ x ^ n = 1) (f : G →* G) :
    H.map f ≤ H := by
  rintro _ ⟨x, hx, rfl⟩
  apply (desc (f x)).mpr
  rw [← map_pow, (desc x).mp hx, map_one]

private theorem charExPowerRootsCharacteristic {G : Type*} [Group G] (H : Subgroup G)
    (n : ℕ) (desc : ∀ x, x ∈ H ↔ x ^ n = 1) : H.Characteristic :=
  Subgroup.characteristic_iff_map_le.mpr fun f => charExPowerRootsFullyInvariant H n desc f.toMonoidHom

-- Exercise 02(b), finite case: the image has the same order and is the unique subgroup of that order.
theorem characteristicEx02FiniteCyclicByUniqueSize {G : Type*} [Group G] [Finite G]
    [IsCyclic G] (H : Subgroup G) : H.Characteristic := by
  apply Subgroup.characteristic_iff_map_eq.mpr
  intro f
  apply IsCyclic.subgroup_eq_iff_card_eq.mpr
  exact (Nat.card_congr (f.subgroupMap H).toEquiv).symm

-- Exercise 02(b), infinite case: transport through the integers and use the two signs.
theorem characteristicEx02InfiniteCyclicBySigns {G : Type*} [Group G] [Infinite G]
    [IsCyclic G] (H : Subgroup G) : H.Characteristic := by
  let e : Multiplicative ℤ ≃* G := intCyclicMulEquiv
  let K := H.comap e.toMonoidHom
  obtain ⟨n, hn⟩ := (isCyclic_iff_exists_zpowers_eq_top.mp (inferInstance : IsCyclic K))
  have subinteger : K = Subgroup.zpowers (n : Multiplicative ℤ) := by
    ext x
    constructor
    · intro hx
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp
        (hn ▸ Subgroup.mem_top (⟨x,hx⟩ : K))
      exact Subgroup.mem_zpowers_iff.mpr ⟨k, congrArg Subtype.val hk⟩
    · rintro ⟨k, rfl⟩
      exact K.zpow_mem n.property k
  apply Subgroup.characteristic_iff_le_comap.mpr
  intro f x hx
  let fZ : MulAut (Multiplicative ℤ) := (e.trans f).trans e.symm
  have hxZ : e.symm x ∈ K := by
    change e (e.symm x) ∈ H
    simpa only [e.apply_symm_apply]
  have step : fZ (e.symm x) ∈ K := by
    rcases (Arche.Lessons.Homomorphisms.Automorphisms.automorphismsIntegersExactlySigns fZ).2.2 with hid | hneg
    · rw [hid]
      exact hxZ
    · have hInv : (Arche.Lessons.Homomorphisms.Automorphisms.automorphismsIntegerNeg
          (e.symm x)) = (e.symm x)⁻¹ := rfl
      rw [hneg, hInv]
      rw [subinteger] at hxZ ⊢
      exact (Subgroup.zpowers _).inv_mem hxZ
  change e (fZ (e.symm x)) ∈ H at step
  change f x ∈ H
  simpa only [fZ, MulEquiv.trans_apply, e.apply_symm_apply] using step

-- Exercise 02(d): injectivity matches the two preimages in the intersection.
theorem characteristicEx02IntersectionByEqualPreimages {G : Type*} [Group G]
    (H K : Subgroup G) (hH : H.Characteristic) (hK : K.Characteristic) :
    (H ⊓ K).Characteristic := by
  apply Subgroup.characteristic_iff_map_eq.mpr
  intro f
  have hh := Subgroup.characteristic_iff_map_eq.mp hH f
  have hk := Subgroup.characteristic_iff_map_eq.mp hK f
  calc
    (H ⊓ K).map f.toMonoidHom = H.map f.toMonoidHom ⊓ K.map f.toMonoidHom := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨x,hx.1,rfl⟩,⟨x,hx.2,rfl⟩⟩
      · rintro ⟨⟨x,hx,hxy⟩,⟨z,hz,hzy⟩⟩
        have eq : x = z := f.injective (hxy.trans hzy.symm)
        exact ⟨x,⟨hx,eq.symm ▸ hz⟩,hxy⟩
    _ = H ⊓ K := by rw [hh, hk]

open scoped Pointwise in
theorem characteristicEx02ProductByImages {G : Type*} [Group G]
    (H K : Subgroup G) (hH : H.Characteristic) (hK : K.Characteristic) :
    ((H ⊔ K).Characteristic ∧ (↑(H ⊔ K) : Set G) = (H : Set G) * (K : Set G)) := by
  let : K.Characteristic := hK
  let : K.Normal := inferInstance
  constructor
  · apply Subgroup.characteristic_iff_map_eq.mpr
    intro f
    rw [Subgroup.map_sup, Subgroup.characteristic_iff_map_eq.mp hH f,
      Subgroup.characteristic_iff_map_eq.mp hK f]
  · exact Subgroup.mul_normal H K

-- Exercise 05: a coset of the image has exactly the transformed representatives.
theorem characteristicEx05CosetEqualityChain {G : Type*} [Group G] (L : Subgroup G)
    (f : MulAut G) (g g' : G) :
    (g : G ⧸ L) = g' ↔
      (f g : G ⧸ L.map f.toMonoidHom) = f g' := by
  rw [QuotientGroup.eq, QuotientGroup.eq, ← map_inv, ← map_mul]
  constructor
  · intro hm
    exact ⟨_, hm, rfl⟩
  · rintro ⟨l, hl, he⟩
    exact f.injective he ▸ hl

noncomputable def characteristicEx05CosetsBijection {G : Type*} [Group G] (L : Subgroup G)
    (f : MulAut G) : G ⧸ L ≃ G ⧸ L.map f.toMonoidHom := by
  let φ : G ⧸ L → G ⧸ L.map f.toMonoidHom :=
    Quotient.lift (fun g : G => (f g : G ⧸ L.map f.toMonoidHom))
      (fun a b h => (characteristicEx05CosetEqualityChain L f a b).mp (Quotient.sound h))
  refine Equiv.ofBijective φ ⟨?_, ?_⟩
  · intro a b hab
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
    exact (characteristicEx05CosetEqualityChain L f x y).mpr hab
  · intro a
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨g, rfl⟩ := f.surjective x
    exact ⟨QuotientGroup.mk g,rfl⟩

theorem characteristicEx05IndexByCosets {G : Type*} [Group G] (L : Subgroup G)
    (f : MulAut G) : (L.map f.toMonoidHom).index = L.index :=
  (Nat.card_congr (characteristicEx05CosetsBijection L f)).symm

theorem characteristicEx05IndexIntersection {G : Type*} [Group G] (n : ℕ) :
    (sInf {L : Subgroup G | L.index = n}).Characteristic := by
  apply Subgroup.characteristic_iff_le_comap.mpr
  intro f x hx
  rw [Subgroup.mem_comap]
  rw [Subgroup.mem_sInf] at hx ⊢
  intro L hL
  let J := L.map f.symm.toMonoidHom
  have sameIndex : J.index = n := (characteristicEx05IndexByCosets L f.symm).trans hL
  have member : x ∈ J := hx J sameIndex
  obtain ⟨y, hy, eq⟩ := member
  have eq' := congrArg f eq
  change f (f.symm y) = f x at eq'
  rw [f.apply_symm_apply] at eq'
  exact eq' ▸ hy

private theorem charExTwoPoints {G : Type*} [Group G] (h : Nat.card G = 2) :
    ∃ n : G, n ≠ 1 ∧ ∀ x : G, x = 1 ∨ x = n := by
  have hc : (Set.univ : Set G).ncard = 2 := by rw [Set.ncard_univ, h]
  obtain ⟨a,b,hab,he⟩ := Set.ncard_eq_two.mp hc
  have cover (x : G) : x = a ∨ x = b := by
    have hm : x ∈ ({a,b} : Set G) := he ▸ Set.mem_univ x
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hm
  rcases cover 1 with ha | hb
  · exact ⟨b,fun h => hab (ha.symm.trans h.symm), fun x => (cover x).imp
      (fun hx => hx.trans ha.symm) id⟩
  · exact ⟨a,fun h => hab (h.trans hb), fun x => (cover x).symm.imp
      (fun hx => hx.trans hb.symm) id⟩

-- Exercise 06: conjugation stays in the subgroup, and cannot send the nonidentity point to one.
theorem characteristicEx06CentralByTwoElements {G : Type*} [Group G] (N : Subgroup G)
    [N.Normal] (h : Nat.card N = 2) : N ≤ Subgroup.center G := by
  obtain ⟨n, hn, cover⟩ := charExTwoPoints h
  intro x hx
  rcases cover ⟨x,hx⟩ with hi | hn'
  · have eq : x = 1 := congrArg Subtype.val hi
    rw [eq]
    exact (Subgroup.center G).one_mem
  · have eq : x = n.val := congrArg Subtype.val hn'
    rw [eq, Subgroup.mem_center_iff]
    intro g
    let m : N := ⟨g*n.val*g⁻¹, Subgroup.Normal.conj_mem n.val n.property g⟩
    have nonid : m ≠ 1 := by
      intro hm
      apply hn
      have hh := congrArg (fun y : N => g⁻¹ * y.val * g) hm
      apply Subtype.ext
      simpa only [m, Subgroup.coe_one, mul_assoc, inv_mul_cancel_left, mul_one, inv_mul_cancel] using hh
    have same := (cover m).resolve_left nonid
    have con : g*n.val*g⁻¹ = n.val := congrArg Subtype.val same
    exact (mul_inv_eq_iff_eq_mul.mp con)

theorem characteristicEx06CentralByTrivialAction {G : Type*} [Group G] (N : Subgroup G)
    [N.Normal] (h : Nat.card N = 2) : N ≤ Subgroup.center G := by
  obtain ⟨n, hn, cover⟩ := charExTwoPoints h
  have aut (f : MulAut N) : f = 1 := by
    apply MulEquiv.ext
    intro x
    rcases cover x with h1 | h2
    · rw [h1]
      exact map_one f
    · rw [h2]
      have hne : f n ≠ 1 := fun hv => hn (f.injective (hv.trans (map_one f).symm))
      exact (cover (f n)).resolve_left hne
  intro x hx
  rw [Subgroup.mem_center_iff]
  intro g
  have hact := congrArg (fun f : MulAut N => (f ⟨x,hx⟩ : G)) (aut (MulAut.conjNormal g))
  exact mul_inv_eq_iff_eq_mul.mp hact

private theorem charExCyclicAutCommute {G : Type*} [Group G] [IsCyclic G]
    (x y : MulAut G) : Commute x y := by
  obtain ⟨a, ha⟩ := isCyclic_iff_exists_zpowers_eq_top.mp ‹IsCyclic G›
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (ha ▸ Subgroup.mem_top (x a))
  obtain ⟨l, hl⟩ := Subgroup.mem_zpowers_iff.mp (ha ▸ Subgroup.mem_top (y a))
  apply MulEquiv.toMonoidHom_injective
  apply Arche.Lessons.Homomorphisms.MapsFromCyclic.homDeterminedByGenerator a ha
  change x (y a) = y (x a)
  rw [← hk, ← hl, map_zpow, map_zpow, ← hk, ← hl, ← zpow_mul, ← zpow_mul, mul_comm k l]

-- Exercise 08: the cyclic subgroup's conjugation image is abelian, killing the commutator.
theorem characteristicEx08CommutatorsByConjugation {G : Type*} [Group G]
    (N : Subgroup G) [N.Normal] [IsCyclic N] (x y : G) :
    x*y*x⁻¹*y⁻¹ ∈ Subgroup.centralizer (N : Set G) := by
  let φ : G →* MulAut N := MulAut.conjNormal
  have trivial : φ (x*y*x⁻¹*y⁻¹) = 1 := by
    rw [map_mul, map_mul, map_mul, map_inv, map_inv]
    rw [(charExCyclicAutCommute (φ x) (φ y)).eq]
    simp
  rw [Subgroup.mem_centralizer_iff]
  intro n hn
  have same := congrArg (fun f : MulAut N => (f ⟨n,hn⟩ : G)) trivial
  exact (mul_inv_eq_iff_eq_mul.mp same).symm


private def charExFiniteSubgroup {G : Type*} [Group G] [DecidableEq G] (S : Finset G)
    (idmem : 1 ∈ S) (divmem : ∀ a ∈ S, ∀ b ∈ S, a / b ∈ S) : Subgroup G :=
  Subgroup.ofDiv S ⟨1,idmem⟩ (fun a ha b hb => by
    change a * b⁻¹ ∈ S
    simpa only [div_eq_mul_inv] using divmem a ha b hb)

private theorem charExTableCard {G : Type*} [Group G] [DecidableEq G] (S : Finset G)
    (one : 1 ∈ S) (div : ∀ a ∈ S, ∀ b ∈ S, a / b ∈ S) :
    Nat.card (charExFiniteSubgroup S one div) = S.card := by
  change Nat.card { x // x ∈ S } = S.card
  rw [Nat.card_eq_fintype_card, Fintype.card_coe]

private abbrev CharExD4 := DihedralGroup 4
private abbrev charExR : CharExD4 := DihedralGroup.r 1
private abbrev charExS : CharExD4 := DihedralGroup.sr 0
private abbrev charExQ8 := QuaternionGroup 2
private abbrev charExMinusOne : charExQ8 := QuaternionGroup.a 2

private def charExD4SquareFinset : Finset CharExD4 :=
  {1,charExR^2,charExS,charExR*charExS,charExR^2*charExS,charExR^3*charExS}

theorem characteristicEx01DihedralSquares (x : CharExD4) :
    x ^ 2 = 1 ↔ x ∈ charExD4SquareFinset := by decide +revert

theorem characteristicEx01DihedralNotSubgroup :
    (¬ ∃ H : Subgroup CharExD4, ∀ x, x ∈ H ↔ x ^ 2 = 1) ∧
    (charExR*charExS)*charExS = charExR ∧ charExR^2 ≠ 1 := by
  refine ⟨?_, by decide, by decide⟩
  rintro ⟨H, desc⟩
  have eq : (H : Set CharExD4) = (charExD4SquareFinset : Set CharExD4) := by
    ext x
    exact (desc x).trans (characteristicEx01DihedralSquares x)
  have size : Nat.card H = 6 := by
    change Nat.card (H : Set CharExD4) = 6
    rw [eq]
    change Nat.card {x // x ∈ charExD4SquareFinset} = 6
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    decide
  have dvd := H.card_subgroup_dvd_card
  have groupCard : Nat.card CharExD4 = 8 := by rw [Nat.card_eq_fintype_card]; decide
  rw [size, groupCard] at dvd
  exact (by decide : ¬ (6 : ℕ) ∣ 8) dvd

private def charExQ8SquareFinset : Finset charExQ8 := {1,charExMinusOne}
private def charExQ8Roots : Subgroup charExQ8 :=
  charExFiniteSubgroup charExQ8SquareFinset (by decide) (by decide)

theorem characteristicEx01QuaternionSquareTable (x : charExQ8) :
    (x ^ 2 = 1 ↔ x = 1 ∨ x = charExMinusOne) ∧
      (x ≠ 1 → x ≠ charExMinusOne → x ^ 2 = charExMinusOne) := by decide +revert

theorem characteristicEx01QuaternionRootsFullyInvariant :
    charExQ8Roots.Characteristic ∧ (∀ f : charExQ8 →* charExQ8, charExQ8Roots.map f ≤ charExQ8Roots) := by
  have desc : ∀ x, x ∈ charExQ8Roots ↔ x ^ 2 = 1 := by
    change ∀ x, x ∈ charExQ8SquareFinset ↔ x ^ 2 = 1
    decide
  exact ⟨charExPowerRootsCharacteristic _ _ desc, charExPowerRootsFullyInvariant _ _ desc⟩

private abbrev CharExC2 := Multiplicative (ZMod 2)
private abbrev CharExC4 := Multiplicative (ZMod 4)
private abbrev CharExProd := CharExC2 × CharExC4
private abbrev charExA : CharExProd := (Multiplicative.ofAdd 1,1)
private abbrev charExB : CharExProd := (1,Multiplicative.ofAdd 1)
private def charExOmegaFinset : Finset CharExProd := {1,charExA,charExB^2,charExA*charExB^2}
private def charExOmega : Subgroup CharExProd :=
  charExFiniteSubgroup charExOmegaFinset (by decide) (by decide)

theorem characteristicEx01ProductSquares (x : CharExProd) :
    x ^ 2 = charExB ^ (2*x.2.toAdd.val) ∧
      (x ∈ charExOmega ↔ x^2 = 1) := by
  change _ ∧ (x ∈ charExOmegaFinset ↔ x^2 = 1)
  decide +revert

theorem characteristicEx01ProductRootsFullyInvariant :
    charExOmega.Characteristic ∧ (∀ f : CharExProd →* CharExProd, charExOmega.map f ≤ charExOmega) := by
  have desc := fun x => (characteristicEx01ProductSquares x).2
  exact ⟨charExPowerRootsCharacteristic _ _ desc, charExPowerRootsFullyInvariant _ _ desc⟩

-- Exercise 02(a): swap the two coordinates of the Klein four-group.
theorem characteristicEx02KleinAxisMoves :
    ¬ (Subgroup.zpowers ((Multiplicative.ofAdd 1,1) : CharExC2 × CharExC2)).Characteristic := by
  intro hc
  let a : CharExC2 × CharExC2 := (Multiplicative.ofAdd 1,1)
  let f : MulAut (CharExC2 × CharExC2) := MulEquiv.prodComm
  have bad : f a ∈ Subgroup.zpowers a :=
    Subgroup.characteristic_iff_le_comap.mp hc f (Subgroup.mem_zpowers a)
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp bad
  have eq := congrArg Prod.snd hk
  change (MonoidHom.snd CharExC2 CharExC2) (a^k) = (f a).2 at eq
  rw [map_zpow] at eq
  change (1 : CharExC2)^k = Multiplicative.ofAdd 1 at eq
  rw [one_zpow] at eq
  exact (by decide : (1 : CharExC2) ≠ Multiplicative.ofAdd 1) eq

private def charExKleinD4Finset : Finset CharExD4 := {1,charExR^2,charExS,charExR^2*charExS}
private def charExKleinD4 : Subgroup CharExD4 :=
  charExFiniteSubgroup charExKleinD4Finset (by decide) (by decide)

private def charExKleinD4Swap (x : CharExD4) : CharExD4 :=
  if x = charExR^2 then charExS else if x = charExS then charExR^2 else x

private def charExKleinD4Aut : MulAut charExKleinD4 where
  toFun x := ⟨charExKleinD4Swap x.val, (by decide :
    ∀ x ∈ charExKleinD4Finset, charExKleinD4Swap x ∈ charExKleinD4Finset) x.val x.property⟩
  invFun x := ⟨charExKleinD4Swap x.val, (by decide :
    ∀ x ∈ charExKleinD4Finset, charExKleinD4Swap x ∈ charExKleinD4Finset) x.val x.property⟩
  left_inv x := Subtype.ext ((by decide : ∀ x : CharExD4,
    charExKleinD4Swap (charExKleinD4Swap x) = x) x.val)
  right_inv x := Subtype.ext ((by decide : ∀ x : CharExD4,
    charExKleinD4Swap (charExKleinD4Swap x) = x) x.val)
  map_mul' x y := Subtype.ext ((by decide : ∀ x ∈ charExKleinD4Finset, ∀ y ∈ charExKleinD4Finset,
    charExKleinD4Swap (x*y) = charExKleinD4Swap x * charExKleinD4Swap y)
    x.val x.property y.val y.property)

theorem characteristicEx02DihedralCentreIntersection :
    Subgroup.center CharExD4 ≤ charExKleinD4 ∧ (Subgroup.center CharExD4).Characteristic ∧
      ¬ ((Subgroup.center CharExD4).subgroupOf charExKleinD4).Characteristic ∧
      ¬ ∃ f : MulAut CharExD4, ∀ x : charExKleinD4, f x.val = (charExKleinD4Aut x).val := by
  let t : charExKleinD4 := ⟨charExR^2, show charExR^2 ∈ charExKleinD4Finset by decide⟩
  have hcentre : ∀ x : CharExD4, x ∈ Subgroup.center CharExD4 ↔ x = 1 ∨ x = charExR^2 := by
    intro x
    rw [Subgroup.mem_center_iff]
    exact (by decide : ∀ x : CharExD4, (∀ y : CharExD4, y*x = x*y) ↔ x=1 ∨ x=charExR^2) x
  have ht : t.val ∈ Subgroup.center CharExD4 := (hcentre _).mpr (Or.inr rfl)
  have hs : charExS ∉ Subgroup.center CharExD4 := by
    rw [hcentre]
    decide
  have moves : (charExKleinD4Aut t : CharExD4) = charExS := by decide
  refine ⟨?_,inferInstance,?_,?_⟩
  · intro x hx
    change x ∈ charExKleinD4Finset
    rcases (hcentre x).mp hx with rfl | rfl <;> decide
  · intro hc
    have hm := Subgroup.characteristic_iff_le_comap.mp hc charExKleinD4Aut
      (show t ∈ (Subgroup.center CharExD4).subgroupOf charExKleinD4 from ht)
    change (charExKleinD4Aut t : CharExD4) ∈ Subgroup.center CharExD4 at hm
    exact hs (moves ▸ hm)
  · rintro ⟨f, hf⟩
    have hm := Subgroup.characteristic_iff_le_comap.mp
      (inferInstance : (Subgroup.center CharExD4).Characteristic) f ht
    change f t.val ∈ Subgroup.center CharExD4 at hm
    rw [hf t, moves] at hm
    exact hs hm


private theorem charExZpowersFromList {G : Type*} [Group G] (H : Subgroup G) (a : G)
    (ha : a ∈ H) (cover : ∀ x : G, x ∈ H → ∃ k : ℕ, a^k = x) : Subgroup.zpowers a = H := by
  apply le_antisymm (Subgroup.zpowers_le.mpr ha)
  intro x hx
  obtain ⟨k, rfl⟩ := cover x hx
  exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _

private abbrev CharExS3 := Equiv.Perm (Fin 3)
private abbrev charEx12 : CharExS3 := Equiv.swap 0 1
private abbrev charEx13 : CharExS3 := Equiv.swap 0 2
private abbrev charEx23 : CharExS3 := Equiv.swap 1 2
private def charExS3TransFinset : Finset CharExS3 := {1,charEx12}
private def charExS3Trans : Subgroup CharExS3 :=
  charExFiniteSubgroup charExS3TransFinset (by decide) (by decide)

theorem characteristicEx03AlternatingByCubes :
    (alternatingGroup (Fin 3)).Characteristic ∧ (∀ x : CharExS3,
      x ∈ alternatingGroup (Fin 3) ↔ x^3 = 1) := by
  have hc : ∀ x : CharExS3, x ∈ alternatingGroup (Fin 3) ↔ x^3 = 1 := by
    simp only [Equiv.Perm.mem_alternatingGroup]
    decide
  exact ⟨charExPowerRootsCharacteristic _ _ hc, hc⟩

theorem characteristicEx03TranspositionByConjugation :
    charEx13 * charEx12 * charEx13⁻¹ = charEx23 ∧
      ¬ (Subgroup.zpowers charEx12).Normal ∧ ¬ (Subgroup.zpowers charEx12).Characteristic := by
  have hz : Subgroup.zpowers charEx12 = charExS3Trans := by
    refine charExZpowersFromList _ _ (show charEx12 ∈ charExS3TransFinset by decide) ?_
    have cover : ∀ x ∈ charExS3TransFinset, ∃ k : Fin 2, charEx12^k.val = x := by decide
    intro x hx
    obtain ⟨k, hk⟩ := cover x hx
    exact ⟨k.val,hk⟩
  have he : charEx13 * charEx12 * charEx13⁻¹ = charEx23 := by decide
  have notnormal : ¬ (Subgroup.zpowers charEx12).Normal := by
    rw [hz]
    intro h
    have hm := h.conj_mem charEx12 (show charEx12 ∈ charExS3TransFinset by decide) charEx13
    rw [he] at hm
    exact (by decide : charEx23 ∉ charExS3TransFinset) hm
  exact ⟨he,notnormal,fun h => by let : (Subgroup.zpowers charEx12).Characteristic := h; exact notnormal inferInstance⟩

private def charExPositiveReals : Subgroup ℝˣ where
  carrier := {u | 0 < (u : ℝ)}
  one_mem' := by norm_num
  mul_mem' {x y} hx hy := by
    change 0 < (x : ℝ) * (y : ℝ)
    exact mul_pos hx hy
  inv_mem' {x} hx := by
    change 0 < (↑x⁻¹ : ℝ)
    rw [Units.val_inv_eq_inv_val]
    exact inv_pos.mpr hx

theorem characteristicEx03PositiveIffSquare (x : ℝˣ) :
    x ∈ charExPositiveReals ↔ ∃ y : ℝˣ, y^2 = x := by
  constructor
  · intro hx
    change 0 < (x : ℝ) at hx
    let y := Units.mk0 (Real.sqrt x) (Real.sqrt_pos.mpr hx).ne'
    refine ⟨y,Units.ext ?_⟩
    change (Real.sqrt (x : ℝ))^2 = (x : ℝ)
    exact Real.sq_sqrt hx.le
  · rintro ⟨y, rfl⟩
    change 0 < (y : ℝ)^2
    exact sq_pos_of_ne_zero (Units.ne_zero y)

theorem characteristicEx03PositiveRealsBySquares :
    charExPositiveReals.Characteristic := by
  apply Subgroup.characteristic_iff_le_comap.mpr
  intro f x hx
  obtain ⟨y,rfl⟩ := (characteristicEx03PositiveIffSquare x).mp hx
  exact (characteristicEx03PositiveIffSquare (f (y^2))).mpr ⟨f y,(map_pow f y 2).symm⟩

private def charExRationalHalving : AddAut ℚ where
  toFun x := x/2
  invFun x := 2*x
  left_inv x := by ring
  right_inv x := by ring
  map_add' x y := by ring

theorem characteristicEx03IntegerRationalsByHalving :
    ¬ (AddSubgroup.zmultiples (1 : ℚ)).Characteristic := by
  intro hc
  have hm := AddSubgroup.characteristic_iff_le_comap.mp hc charExRationalHalving
    (AddSubgroup.mem_zmultiples (1 : ℚ))
  change (1/2 : ℚ) ∈ AddSubgroup.zmultiples 1 at hm
  obtain ⟨k,hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hm
  have h : (k : ℚ) * 2 = 1 := by rw [zsmul_eq_mul, mul_one] at hk; linarith
  have hi : k*2 = 1 := by exact_mod_cast h
  omega

private def charExDihedralRotations (n : ℕ) : Subgroup (DihedralGroup n) :=
  Subgroup.zpowers (DihedralGroup.r 1)

theorem characteristicEx03RotationsByGeneratorOrder (n : ℕ) [NeZero n] (hn : 3 ≤ n) :
    (charExDihedralRotations n).Characteristic := by
  apply Subgroup.characteristic_iff_map_le.mpr
  intro f
  change (Subgroup.zpowers (DihedralGroup.r 1)).map f.toMonoidHom ≤ Subgroup.zpowers (DihedralGroup.r 1)
  rw [MonoidHom.map_zpowers, Subgroup.zpowers_le]
  change f (DihedralGroup.r 1) ∈ Subgroup.zpowers (DihedralGroup.r 1)
  have ord : orderOf (f (DihedralGroup.r 1)) = n :=
    (orderOf_injective f.toMonoidHom f.injective (DihedralGroup.r 1)).trans DihedralGroup.orderOf_r_one
  cases eq : f (DihedralGroup.r 1) with
  | r j =>
    have h : ((DihedralGroup.r 1 : DihedralGroup n)^j.val) = DihedralGroup.r j := by
      rw [DihedralGroup.r_one_pow, ZMod.natCast_zmod_val]
    rw [← h]
    exact (Subgroup.zpowers (DihedralGroup.r 1)).pow_mem (Subgroup.mem_zpowers _) _
  | sr j =>
    rw [eq, DihedralGroup.orderOf_sr] at ord
    omega

theorem characteristicEx03TwoRotationsMove :
    ¬ (charExDihedralRotations 2).Characteristic := by
  intro hc
  let f := Arche.Lessons.Homomorphisms.Automorphisms.dihedralTwoMovesRotation
  have hm := Subgroup.characteristic_iff_le_comap.mp hc f (Subgroup.mem_zpowers (DihedralGroup.r 1))
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hm
  rw [DihedralGroup.r_zpow, one_mul] at hk
  exact Arche.Lessons.Homomorphisms.Automorphisms.dihedralTwoException.2.2.2.2 _ hk.symm


private abbrev charExAB : CharExProd := charExA * charExB
private abbrev charExAB2 : CharExProd := charExA * charExB^2

private def charExOrderTwoFinset (x : CharExProd) : Finset CharExProd := {1,x}
private def charExOrderFourFinset (x : CharExProd) : Finset CharExProd := {1,x,x^2,x^3}
private def charExAxisA : Subgroup CharExProd :=
  charExFiniteSubgroup (charExOrderTwoFinset charExA) (by decide) (by decide)
private def charExAxisB2 : Subgroup CharExProd :=
  charExFiniteSubgroup (charExOrderTwoFinset (charExB^2)) (by decide) (by decide)
private def charExAxisAB2 : Subgroup CharExProd :=
  charExFiniteSubgroup (charExOrderTwoFinset charExAB2) (by decide) (by decide)
private def charExAxisB : Subgroup CharExProd :=
  charExFiniteSubgroup (charExOrderFourFinset charExB) (by decide) (by decide)
private def charExAxisAB : Subgroup CharExProd :=
  charExFiniteSubgroup (charExOrderFourFinset charExAB) (by decide) (by decide)

private theorem charExPowerListTwo (x : CharExProd) (H : Subgroup CharExProd)
    (desc : ∀ a, a ∈ H ↔ a ∈ charExOrderTwoFinset x) : Subgroup.zpowers x = H := by
  refine charExZpowersFromList H x ((desc _).mpr (by simp [charExOrderTwoFinset])) ?_
  intro a ha
  have hm := (desc _).mp ha
  simp only [charExOrderTwoFinset, Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with h | h
  · exact ⟨0,(pow_zero x).trans h.symm⟩
  · exact ⟨1,(pow_one x).trans h.symm⟩

private theorem charExPowerListFour (x : CharExProd) (H : Subgroup CharExProd)
    (desc : ∀ a, a ∈ H ↔ a ∈ charExOrderFourFinset x) : Subgroup.zpowers x = H := by
  refine charExZpowersFromList H x ((desc _).mpr (by simp [charExOrderFourFinset])) ?_
  intro a ha
  have hm := (desc _).mp ha
  simp only [charExOrderFourFinset, Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with h | h | h | h
  · exact ⟨0,(pow_zero x).trans h.symm⟩
  · exact ⟨1,(pow_one x).trans h.symm⟩
  · exact ⟨2,h.symm⟩
  · exact ⟨3,h.symm⟩

private theorem charExAxesPowers :
    Subgroup.zpowers charExA = charExAxisA ∧
    Subgroup.zpowers (charExB^2) = charExAxisB2 ∧
    Subgroup.zpowers charExAB2 = charExAxisAB2 ∧
    Subgroup.zpowers charExB = charExAxisB ∧
    Subgroup.zpowers charExAB = charExAxisAB :=
  ⟨charExPowerListTwo _ _ (fun _ => Iff.rfl),
   charExPowerListTwo _ _ (fun _ => Iff.rfl),
   charExPowerListTwo _ _ (fun _ => Iff.rfl),
   charExPowerListFour _ _ (fun _ => Iff.rfl),
   charExPowerListFour _ _ (fun _ => Iff.rfl)⟩

private theorem charExABCard : Nat.card charExAxisAB = 4 := (charExTableCard _ _ _).trans (by decide)
private theorem charExBCard : Nat.card charExAxisB = 4 := (charExTableCard _ _ _).trans (by decide)
private theorem charExOmegaCard : Nat.card charExOmega = 4 := (charExTableCard _ _ _).trans (by decide)
private theorem charExProductCard : Nat.card CharExProd = 8 := by rw [Nat.card_eq_fintype_card]; decide

-- Exercise 04: the order-four elements give two cyclic subgroups, and otherwise every element is in Ω.
theorem characteristicEx04SubgroupList (H : Subgroup CharExProd) :
    H = ⊥ ∨ H = charExAxisA ∨ H = charExAxisB2 ∨ H = charExAxisAB2 ∨
      H = charExAxisB ∨ H = charExAxisAB ∨ H = charExOmega ∨ H = ⊤ := by
  have hdvd := H.card_subgroup_dvd_card
  rw [charExProductCard] at hdvd
  have hcase : Nat.card H = 1 ∨ Nat.card H = 2 ∨ Nat.card H = 4 ∨ Nat.card H = 8 := by
    have pos := Nat.pos_of_dvd_of_pos hdvd (by decide)
    have le := Nat.le_of_dvd (by decide) hdvd
    generalize Nat.card H = k at *
    interval_cases k <;> first | decide | norm_num at hdvd
  rcases hcase with h | h | h | h
  · exact Or.inl (H.eq_bot_of_card_eq h)
  · obtain ⟨x, nonid, covers⟩ := charExTwoPoints h
    have xsq : x.val^2 = 1 := by
      have div := orderOf_dvd_natCard x
      rw [h] at div
      exact congrArg Subtype.val (orderOf_dvd_iff_pow_eq_one.mp div)
    have eH : Subgroup.zpowers x.val = H := by
      refine charExZpowersFromList H x.val x.property ?_
      intro a ha
      rcases covers ⟨a,ha⟩ with hi | hx
      · exact ⟨0,(pow_zero _).trans (congrArg Subtype.val hi).symm⟩
      · exact ⟨1,(pow_one _).trans (congrArg Subtype.val hx).symm⟩
    have root := (characteristicEx01ProductSquares x.val).2.mpr xsq
    change x.val ∈ charExOmegaFinset at root
    simp only [charExOmegaFinset, Finset.mem_insert, Finset.mem_singleton] at root
    rcases root with ea | ea | eb | ec
    · exact False.elim (nonid (Subtype.ext ea))
    · exact Or.inr (Or.inl (eH.symm.trans ((congrArg Subgroup.zpowers ea).trans charExAxesPowers.1)))
    · exact Or.inr (Or.inr (Or.inl (eH.symm.trans ((congrArg Subgroup.zpowers eb).trans charExAxesPowers.2.1))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (eH.symm.trans ((congrArg Subgroup.zpowers ec).trans charExAxesPowers.2.2.1)))))
  · by_cases hb : charExB ∈ H
    · have hle : charExAxisB ≤ H := charExAxesPowers.2.2.2.1 ▸ Subgroup.zpowers_le.mpr hb
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (Subgroup.eq_of_le_of_card_ge hle (h.trans charExBCard.symm).le).symm))))
    · by_cases hab : charExAB ∈ H
      · have hle : charExAxisAB ≤ H := charExAxesPowers.2.2.2.2 ▸ Subgroup.zpowers_le.mpr hab
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          (Subgroup.eq_of_le_of_card_ge hle (h.trans charExABCard.symm).le).symm)))))
      · have hle : H ≤ charExOmega := by
          intro x hx
          have cases : x ∈ charExOmegaFinset ∨ x = charExB ∨ x⁻¹ = charExB ∨
              x = charExAB ∨ x⁻¹ = charExAB :=
            (by decide : ∀ x : CharExProd, x ∈ charExOmegaFinset ∨ x = charExB ∨ x⁻¹ = charExB ∨
              x = charExAB ∨ x⁻¹ = charExAB) x
          rcases cases with ho | e | e | e | e
          · exact ho
          · exact False.elim (hb (e ▸ hx))
          · exact False.elim (hb (e ▸ H.inv_mem hx))
          · exact False.elim (hab (e ▸ hx))
          · exact False.elim (hab (e ▸ H.inv_mem hx))
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          (Subgroup.eq_of_le_of_card_ge hle (charExOmegaCard.trans h.symm).le)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (H.eq_top_of_card_eq (h.trans charExProductCard.symm))))))))

private theorem charExWords (x : CharExProd) : x = charExA^x.1.toAdd.val * charExB^x.2.toAdd.val :=
  (by decide : ∀ x : CharExProd, x = charExA^x.1.toAdd.val * charExB^x.2.toAdd.val) x

private def charExTwistBHom : CharExProd →* CharExProd where
  toFun x := charExA^x.1.toAdd.val * charExAB^x.2.toAdd.val
  map_one' := by decide
  map_mul' := by decide

private def charExTwistAHom : CharExProd →* CharExProd where
  toFun x := charExAB2^x.1.toAdd.val * charExB^x.2.toAdd.val
  map_one' := by decide
  map_mul' := by decide

private theorem charExOntoByGenerators (f : CharExProd →* CharExProd)
    (a : charExA ∈ f.range) (b : charExB ∈ f.range) : Function.Surjective f :=
  (MonoidHom.range_eq_top.mp (top_unique fun x _ => by
    rw [charExWords x]
    exact f.range.mul_mem (f.range.pow_mem a _) (f.range.pow_mem b _)))

private noncomputable def charExTwistB : MulAut CharExProd := by
  have hi : Function.Surjective charExTwistBHom :=
    charExOntoByGenerators _ ⟨charExA,by decide⟩ ⟨charExAB,by decide⟩
  exact MulEquiv.ofBijective _ ⟨Finite.injective_iff_surjective.mpr hi,hi⟩

private noncomputable def charExTwistA : MulAut CharExProd := by
  have hi : Function.Surjective charExTwistAHom :=
    charExOntoByGenerators _ ⟨charExAB2,by decide⟩ ⟨charExB,by decide⟩
  exact MulEquiv.ofBijective _ ⟨Finite.injective_iff_surjective.mpr hi,hi⟩

private theorem charExAxisB2Squares (x : CharExProd) :
    x ∈ charExAxisB2 ↔ ∃ y : CharExProd, y^2 = x := by
  change x ∈ charExOrderTwoFinset (charExB^2) ↔ _
  decide +revert

theorem characteristicEx04FullyInvariantByPowers :
    (∀ f : CharExProd →* CharExProd, charExAxisB2.map f ≤ charExAxisB2) ∧
    (∀ f : CharExProd →* CharExProd, charExOmega.map f ≤ charExOmega) := by
  refine ⟨?_,characteristicEx01ProductRootsFullyInvariant.2⟩
  intro f z hz
  obtain ⟨x,hx,rfl⟩ := hz
  obtain ⟨y,rfl⟩ := (charExAxisB2Squares x).mp hx
  exact (charExAxisB2Squares _).mpr ⟨f y,(map_pow f y 2).symm⟩

theorem characteristicEx04SwapsPairs :
    charExAxisB.map charExTwistB.toMonoidHom = charExAxisAB ∧
    charExAxisAB.map charExTwistB.toMonoidHom = charExAxisB ∧
    charExAxisA.map charExTwistA.toMonoidHom = charExAxisAB2 ∧
    charExAxisAB2.map charExTwistA.toMonoidHom = charExAxisA := by
  obtain ⟨ea,e2,e3,e4,e5⟩ := charExAxesPowers
  rw [← ea, ← e3, ← e4, ← e5]
  simp only [MonoidHom.map_zpowers]
  have hb : charExTwistB charExB = charExAB := by change charExTwistBHom charExB = _; decide
  have hab : charExTwistB charExAB = charExB := by change charExTwistBHom charExAB = _; decide
  have ha : charExTwistA charExA = charExAB2 := by change charExTwistAHom charExA = _; decide
  have hab2 : charExTwistA charExAB2 = charExA := by change charExTwistAHom charExAB2 = _; decide
  simp only [MulEquiv.coe_toMonoidHom, hb, hab, ha, hab2, and_self]

theorem characteristicEx04ExactlyFour (H : Subgroup CharExProd) :
    H.Characteristic ↔ H = ⊥ ∨ H = charExAxisB2 ∨ H = charExOmega ∨ H = ⊤ := by
  have hBa : charExAxisB ≠ charExAxisAB := by
    intro eq
    have h : charExB ∈ charExAxisAB := eq ▸ (show charExB ∈ charExAxisB from
      (by decide : charExB ∈ charExOrderFourFinset charExB))
    exact (by decide : charExB ∉ charExOrderFourFinset charExAB) h
  have hAa : charExAxisA ≠ charExAxisAB2 := by
    intro eq
    have h : charExA ∈ charExAxisAB2 := eq ▸ (show charExA ∈ charExAxisA from
      (by decide : charExA ∈ charExOrderTwoFinset charExA))
    exact (by decide : charExA ∉ charExOrderTwoFinset charExAB2) h
  obtain ⟨hb,hab,ha,hab2⟩ := characteristicEx04SwapsPairs
  constructor
  · intro hc
    rcases characteristicEx04SubgroupList H with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact Or.inl rfl
    · exact False.elim (hAa ((Subgroup.characteristic_iff_map_eq.mp hc _).symm.trans ha))
    · exact Or.inr (Or.inl rfl)
    · exact False.elim (hAa.symm ((Subgroup.characteristic_iff_map_eq.mp hc _).symm.trans hab2))
    · exact False.elim (hBa ((Subgroup.characteristic_iff_map_eq.mp hc _).symm.trans hb))
    · exact False.elim (hBa.symm ((Subgroup.characteristic_iff_map_eq.mp hc _).symm.trans hab))
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  · rintro (rfl|rfl|rfl|rfl)
    · infer_instance
    · exact Subgroup.characteristic_iff_map_le.mpr fun f => characteristicEx04FullyInvariantByPowers.1 f.toMonoidHom
    · exact characteristicEx01ProductRootsFullyInvariant.1
    · infer_instance


section S4Exercises

open scoped Pointwise

private abbrev CharExS4 := Equiv.Perm (Fin 4)
private abbrev charExS4t12 : CharExS4 := Equiv.swap 0 1
private abbrev charExS4t13 : CharExS4 := Equiv.swap 0 2
private abbrev charExS4d1 : CharExS4 := Equiv.swap 0 1 * Equiv.swap 2 3
private abbrev charExS4d2 : CharExS4 := Equiv.swap 0 2 * Equiv.swap 1 3
private abbrev charExS4d3 : CharExS4 := Equiv.swap 0 3 * Equiv.swap 1 2
private abbrev charExS4r3 : CharExS4 := Equiv.swap 0 1 * Equiv.swap 1 2
private abbrev charExS4r4 : CharExS4 := charExS4r3 * Equiv.swap 2 3
private def charExS4Doubles : Finset CharExS4 := {charExS4d1,charExS4d2,charExS4d3}
private def charExS4VTable : Finset CharExS4 := insert 1 charExS4Doubles
private def charExS4TripleTable : Finset CharExS4 := {1,charExS4r3,charExS4r3^2}
private def charExS4QuadTable : Finset CharExS4 := {1,charExS4r4,charExS4r4^2,charExS4r4^3}
private def charExS4V : Subgroup CharExS4 := charExFiniteSubgroup charExS4VTable (by decide) (by decide)
private def charExS4Triple : Subgroup CharExS4 := charExFiniteSubgroup charExS4TripleTable (by decide) (by decide)
private def charExS4Quad : Subgroup CharExS4 := charExFiniteSubgroup charExS4QuadTable (by decide) (by decide)

private theorem charExS4TriplePowers : Subgroup.zpowers charExS4r3 = charExS4Triple := by
  refine charExZpowersFromList _ _ (show charExS4r3 ∈ charExS4TripleTable by decide) ?_
  have cover : ∀ x ∈ charExS4TripleTable, ∃ k : Fin 3, charExS4r3^k.val = x := by decide
  intro x hx
  obtain ⟨k,hk⟩ := cover x hx
  exact ⟨k.val,hk⟩

private theorem charExS4QuadPowers : Subgroup.zpowers charExS4r4 = charExS4Quad := by
  refine charExZpowersFromList _ _ (show charExS4r4 ∈ charExS4QuadTable by decide) ?_
  have cover : ∀ x ∈ charExS4QuadTable, ∃ k : Fin 4, charExS4r4^k.val = x := by decide
  intro x hx
  obtain ⟨k,hk⟩ := cover x hx
  exact ⟨k.val,hk⟩

private theorem charExS4Card : Nat.card CharExS4 = 24 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  decide

private def charExS4TableOrbit (S : Finset CharExS4) : Finset (Finset CharExS4) :=
  Finset.univ.image fun g : CharExS4 => S.image (fun x => g*x*g⁻¹)

private theorem charExS4TableOrbitEq (S : Finset CharExS4) :
    MulAction.orbit (ConjAct CharExS4) S = (charExS4TableOrbit S : Set (Finset CharExS4)) := by
  ext T
  simp only [MulAction.mem_orbit_iff, Finset.mem_coe, charExS4TableOrbit, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨g,rfl⟩
    exact ⟨ConjAct.ofConjAct g,rfl⟩
  · rintro ⟨g,rfl⟩
    exact ⟨ConjAct.toConjAct g,rfl⟩

private theorem charExS4TableStabilizer (S : Finset CharExS4)
    (one : 1 ∈ S) (div : ∀ a ∈ S, ∀ b ∈ S, a / b ∈ S) :
    Nat.card (MulAction.stabilizer (ConjAct CharExS4) S) =
      Nat.card (Subgroup.normalizer (charExFiniteSubgroup S one div : Set CharExS4)) := by
  apply Nat.card_congr
  apply Equiv.subtypeEquiv ConjAct.toConjAct.symm.toEquiv
  intro g
  rw [MulAction.mem_stabilizer_iff, Subgroup.mem_normalizer_iff_conj_image_eq]
  rw [← Finset.coe_inj, Finset.coe_smul_finset]
  rfl

private theorem charExS4NormalizerByOrbit (S : Finset CharExS4)
    (one : 1 ∈ S) (div : ∀ a ∈ S, ∀ b ∈ S, a / b ∈ S) :
    (charExS4TableOrbit S).card *
      Nat.card (Subgroup.normalizer (charExFiniteSubgroup S one div : Set CharExS4)) = 24 := by
  have h := Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup (ConjAct CharExS4) S)
  rw [Nat.card_prod, charExS4TableStabilizer S one div, charExS4TableOrbitEq] at h
  change Nat.card {x // x ∈ charExS4TableOrbit S} *
    Nat.card (Subgroup.normalizer (charExFiniteSubgroup S one div : Set CharExS4)) = Nat.card CharExS4 at h
  rwa [Nat.card_eq_fintype_card, Fintype.card_coe, charExS4Card] at h

private def charExS4ElementOrbit (x : CharExS4) : Finset CharExS4 :=
  Finset.univ.image fun g : CharExS4 => g*x*g⁻¹

private theorem charExS4ElementOrbitEq (x : CharExS4) :
    MulAction.orbit (ConjAct CharExS4) x = (charExS4ElementOrbit x : Set CharExS4) := by
  ext y
  simp only [MulAction.mem_orbit_iff, Finset.mem_coe, charExS4ElementOrbit, Finset.mem_image,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨g,rfl⟩
    exact ⟨ConjAct.ofConjAct g,rfl⟩
  · rintro ⟨g,rfl⟩
    exact ⟨ConjAct.toConjAct g,rfl⟩

private theorem charExS4CentralizerByOrbit (x : CharExS4) :
    (charExS4ElementOrbit x).card * Nat.card (Subgroup.centralizer ({x} : Set CharExS4)) = 24 := by
  have h := Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup (ConjAct CharExS4) x)
  rw [Nat.card_prod, charExS4ElementOrbitEq] at h
  have he : Nat.card (MulAction.stabilizer (ConjAct CharExS4) x) =
      Nat.card (Subgroup.centralizer ({x} : Set CharExS4)) := by
    rw [Subgroup.centralizer_eq_comap_stabilizer]
    exact Nat.card_congr (Equiv.subtypeEquiv
      (ConjAct.toConjAct (G := CharExS4)).symm.toEquiv (fun _ => Iff.rfl))
  change Nat.card {y // y ∈ charExS4ElementOrbit x} *
    Nat.card (MulAction.stabilizer (ConjAct CharExS4) x) = Nat.card CharExS4 at h
  rwa [Nat.card_eq_fintype_card, Fintype.card_coe, he, charExS4Card] at h

private theorem charExCentralizerPowers {G : Type*} [Group G] (x : G) :
    Subgroup.centralizer (Subgroup.zpowers x : Set G) = Subgroup.centralizer ({x} : Set G) := by
  ext g
  rw [Subgroup.mem_centralizer_iff, Subgroup.mem_centralizer_iff]
  constructor
  · intro h y hy
    rw [Set.mem_singleton_iff.mp hy]
    exact h x (Subgroup.mem_zpowers x)
  · intro h y hy
    obtain ⟨k,rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
    exact (show Commute x g from h x rfl).zpow_left k

private theorem charExS4TripleNormalizerSize :
    Nat.card (Subgroup.normalizer (charExS4Triple : Set CharExS4)) = 6 := by
  have h := charExS4NormalizerByOrbit charExS4TripleTable (by decide) (by decide)
  rw [show (charExS4TableOrbit charExS4TripleTable).card = 4 by decide] at h
  change 4 * Nat.card (Subgroup.normalizer (charExS4Triple : Set CharExS4)) = 24 at h
  omega

private theorem charExS4QuadNormalizerSize :
    Nat.card (Subgroup.normalizer (charExS4Quad : Set CharExS4)) = 8 := by
  have h := charExS4NormalizerByOrbit charExS4QuadTable (by decide) (by decide)
  rw [show (charExS4TableOrbit charExS4QuadTable).card = 3 by decide] at h
  change 3 * Nat.card (Subgroup.normalizer (charExS4Quad : Set CharExS4)) = 24 at h
  omega

private theorem charExS4TripleCentralizerSize :
    Nat.card (Subgroup.centralizer (charExS4Triple : Set CharExS4)) = 3 := by
  rw [← charExS4TriplePowers, charExCentralizerPowers]
  have h := charExS4CentralizerByOrbit charExS4r3
  rw [show (charExS4ElementOrbit charExS4r3).card = 8 by decide] at h
  omega

private theorem charExS4QuadCentralizerSize :
    Nat.card (Subgroup.centralizer (charExS4Quad : Set CharExS4)) = 4 := by
  rw [← charExS4QuadPowers, charExCentralizerPowers]
  have h := charExS4CentralizerByOrbit charExS4r4
  rw [show (charExS4ElementOrbit charExS4r4).card = 6 by decide] at h
  omega

private theorem charExS4NormalizerContainsOfConj {G : Type*} [Group G] [Finite G]
    (x g : G) (hg : g*x*g⁻¹ ∈ Subgroup.zpowers x) :
    g ∈ Subgroup.normalizer (Subgroup.zpowers x : Set G) := by
  rw [Subgroup.mem_normalizer_iff_map_conj_eq]
  apply Subgroup.eq_of_le_of_card_ge
  · rw [MonoidHom.map_zpowers, Subgroup.zpowers_le]
    exact hg
  · exact (Nat.card_congr ((MulAut.conj g).subgroupMap (Subgroup.zpowers x)).toEquiv).le

-- Exercise 07(b): the three conjugate subgroups give normalizer order eight.
theorem characteristicEx07FourCycle :
    (Subgroup.normalizer (charExS4Quad : Set CharExS4)) = Subgroup.closure ({charExS4r4,charExS4t13} : Set CharExS4) ∧
    Subgroup.centralizer (charExS4Quad : Set CharExS4) = charExS4Quad ∧
    Nat.card (Subgroup.normalizer (charExS4Quad : Set CharExS4)) = 8 ∧
    charExS4t13 * charExS4r4 * charExS4t13⁻¹ = charExS4r4⁻¹ := by
  have conj : charExS4t13 * charExS4r4 * charExS4t13⁻¹ = charExS4r4⁻¹ := by decide
  let K := Subgroup.closure ({charExS4r4,charExS4t13} : Set CharExS4)
  have incl : K ≤ Subgroup.normalizer (charExS4Quad : Set CharExS4) := by
    change Subgroup.closure ({charExS4r4,charExS4t13} : Set CharExS4) ≤ _
    rw [Subgroup.closure_le]
    intro x hx
    rcases (show x=charExS4r4 ∨ x=charExS4t13 from hx) with rfl | rfl
    · exact Subgroup.le_normalizer (show charExS4r4 ∈ charExS4QuadTable by decide)
    · rw [← charExS4QuadPowers]
      apply charExS4NormalizerContainsOfConj
      rw [conj]
      exact (Subgroup.zpowers _).inv_mem (Subgroup.mem_zpowers _)
  have small : charExS4Quad ≤ K := by
    rw [← charExS4QuadPowers, Subgroup.zpowers_le]
    exact Subgroup.subset_closure (by simp)
  have notSmall : K ≠ charExS4Quad := by
    intro h
    have mem : charExS4t13 ∈ K := Subgroup.subset_closure (by simp)
    rw [h] at mem
    exact (by decide : charExS4t13 ∉ charExS4QuadTable) mem
  have four : Nat.card charExS4Quad = 4 := (charExTableCard _ _ _).trans (by decide)
  have gt : 4 < Nat.card K := by
    by_contra! h
    exact notSmall (Subgroup.eq_of_le_of_card_ge small (h.trans four.symm.le)).symm
  have dvd := Subgroup.card_dvd_of_le incl
  rw [charExS4QuadNormalizerSize] at dvd
  have size : Nat.card K = 8 := by
    have ub := Nat.le_of_dvd (by decide : 0 < 8) dvd
    generalize Nat.card K = k at *
    interval_cases k <;> first | decide | norm_num at dvd
  have centre : Subgroup.centralizer (charExS4Quad : Set CharExS4) = charExS4Quad := by
    apply Eq.symm
    apply Subgroup.eq_of_le_of_card_ge
    · rw [← charExS4QuadPowers, charExCentralizerPowers]
      exact Subgroup.zpowers_le_centralizer_singleton _
    · rw [charExS4QuadCentralizerSize, four]
  exact ⟨(Subgroup.eq_of_le_of_card_ge incl (charExS4QuadNormalizerSize.trans size.symm).le).symm,
    centre,charExS4QuadNormalizerSize,conj⟩

-- Exercise 07(c): the normalizer consists of exactly the permutations fixing the fourth point.
theorem characteristicEx07ThreeCycle :
    Subgroup.normalizer (charExS4Triple : Set CharExS4) = MulAction.stabilizer CharExS4 (3 : Fin 4) ∧
    Subgroup.centralizer (charExS4Triple : Set CharExS4) = charExS4Triple ∧
    Nat.card (Subgroup.normalizer (charExS4Triple : Set CharExS4)) = 6 := by
  have incl : MulAction.stabilizer CharExS4 (3 : Fin 4) ≤
      Subgroup.normalizer (charExS4Triple : Set CharExS4) := by
    intro x hx
    rw [← charExS4TriplePowers]
    apply charExS4NormalizerContainsOfConj
    rw [charExS4TriplePowers]
    exact (by decide : ∀ g : CharExS4, g 3 = 3 →
      g*charExS4r3*g⁻¹ ∈ charExS4TripleTable) x hx
  have size : Nat.card (MulAction.stabilizer CharExS4 (3 : Fin 4)) = 6 := by
    let : DecidablePred fun g : CharExS4 => g ∈ MulAction.stabilizer CharExS4 (3 : Fin 4) :=
      fun g => inferInstanceAs (Decidable (g 3 = 3))
    rw [Nat.card_eq_fintype_card]
    decide
  have three : Nat.card charExS4Triple = 3 := (charExTableCard _ _ _).trans (by decide)
  have centre : Subgroup.centralizer (charExS4Triple : Set CharExS4) = charExS4Triple := by
    apply Eq.symm
    apply Subgroup.eq_of_le_of_card_ge
    · rw [← charExS4TriplePowers, charExCentralizerPowers]
      exact Subgroup.zpowers_le_centralizer_singleton _
    · rw [charExS4TripleCentralizerSize, three]
  exact ⟨(Subgroup.eq_of_le_of_card_ge incl (charExS4TripleNormalizerSize.trans size.symm).le).symm,
    centre,charExS4TripleNormalizerSize⟩

end S4Exercises


section S4KleinExercises

private abbrev charExS4DoubleCarrier := {x : CharExS4 // x ∈ charExS4Doubles}

private theorem charExS4DoubleClosed (g x : CharExS4) (hx : x ∈ charExS4Doubles) :
    g*x*g⁻¹ ∈ charExS4Doubles :=
  (by decide : ∀ g x : CharExS4, x ∈ charExS4Doubles → g*x*g⁻¹ ∈ charExS4Doubles) g x hx

private def charExS4DoubleAction (g : CharExS4) : Equiv.Perm charExS4DoubleCarrier where
  toFun x := ⟨g*x.val*g⁻¹,charExS4DoubleClosed g x.val x.property⟩
  invFun x := ⟨g⁻¹*x.val*(g⁻¹)⁻¹,charExS4DoubleClosed g⁻¹ x.val x.property⟩
  left_inv x := Subtype.ext (by change g⁻¹*(g*x.val*g⁻¹)*(g⁻¹)⁻¹ = x.val; group)
  right_inv x := Subtype.ext (by change g*(g⁻¹*x.val*(g⁻¹)⁻¹)*g⁻¹ = x.val; group)

private def charExS4ActionHom : CharExS4 →* Equiv.Perm charExS4DoubleCarrier where
  toFun := charExS4DoubleAction
  map_one' := Equiv.ext fun x => Subtype.ext (by change 1*x.val*(1 : CharExS4)⁻¹ = x.val; group)
  map_mul' g h := Equiv.ext fun x => Subtype.ext (by
    change (g*h)*x.val*(g*h)⁻¹ = g*(h*x.val*h⁻¹)*g⁻¹
    group)

private theorem charExS4CycleAction :
    charExS4r3*charExS4d1*charExS4r3⁻¹ = charExS4d3 ∧
    charExS4r3*charExS4d3*charExS4r3⁻¹ = charExS4d2 ∧
    charExS4r3*charExS4d2*charExS4r3⁻¹ = charExS4d1 := by decide

private theorem charExS4TranspositionAction :
    charExS4t12*charExS4d1*charExS4t12⁻¹ = charExS4d1 ∧
    charExS4t12*charExS4d2*charExS4t12⁻¹ = charExS4d3 ∧
    charExS4t12*charExS4d3*charExS4t12⁻¹ = charExS4d2 := by decide

private theorem charExS4ActionHasPrimeOrderDvd {p : ℕ} [Fact p.Prime] (g : CharExS4)
    (period : g ^ p = 1) (moved : charExS4ActionHom g ≠ 1) :
    p ∣ Nat.card charExS4ActionHom.range := by
  let image : charExS4ActionHom.range := ⟨charExS4ActionHom g,⟨g,rfl⟩⟩
  have hp : image ^ p = 1 := by
    apply Subtype.ext
    change charExS4ActionHom g ^ p = 1
    rw [← map_pow, period, map_one]
  have hne : image ≠ 1 := fun h => moved (congrArg Subtype.val h)
  rw [← orderOf_eq_prime hp hne]
  exact orderOf_dvd_natCard image

private theorem charExS4ActionRangeSize : Nat.card charExS4ActionHom.range = 6 := by
  have nt : charExS4ActionHom charExS4t12 ≠ 1 := by
    intro eq
    let x : charExS4DoubleCarrier := ⟨charExS4d2,by decide⟩
    have same := congrArg (fun f : Equiv.Perm charExS4DoubleCarrier => (f x).val) eq
    change charExS4t12*charExS4d2*charExS4t12⁻¹ = charExS4d2 at same
    exact (by decide : charExS4d3 ≠ charExS4d2)
      (charExS4TranspositionAction.2.1.symm.trans same)
  have nc : charExS4ActionHom charExS4r3 ≠ 1 := by
    intro eq
    let x : charExS4DoubleCarrier := ⟨charExS4d1,by decide⟩
    have same := congrArg (fun f : Equiv.Perm charExS4DoubleCarrier => (f x).val) eq
    change charExS4r3*charExS4d1*charExS4r3⁻¹ = charExS4d1 at same
    exact (by decide : charExS4d3 ≠ charExS4d1) (charExS4CycleAction.1.symm.trans same)
  have d2 : 2 ∣ Nat.card charExS4ActionHom.range :=
    charExS4ActionHasPrimeOrderDvd charExS4t12 (by decide) nt
  have d3 : 3 ∣ Nat.card charExS4ActionHom.range :=
    charExS4ActionHasPrimeOrderDvd charExS4r3 (by decide) nc
  have d6 : 6 ∣ Nat.card charExS4ActionHom.range :=
    (by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd d2 d3
  have total : Nat.card (Equiv.Perm charExS4DoubleCarrier) = 6 := by
    change Nat.card (Equiv.Perm {x // x ∈ charExS4Doubles}) = 6
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_coe]
    decide
  have le : Nat.card charExS4ActionHom.range ≤ 6 := total ▸ charExS4ActionHom.range.card_le_card_group
  have pos : 0 < Nat.card charExS4ActionHom.range := Nat.card_pos
  exact le_antisymm le (Nat.le_of_dvd pos d6)

private theorem charExS4ActionKernel : charExS4ActionHom.ker = Subgroup.centralizer (charExS4V : Set CharExS4) := by
  ext g
  rw [MonoidHom.mem_ker, Subgroup.mem_centralizer_iff]
  constructor
  · intro eq y hy
    change y ∈ charExS4VTable at hy
    rw [charExS4VTable,Finset.mem_insert] at hy
    rcases hy with rfl | hy
    · simp
    · let x : charExS4DoubleCarrier := ⟨y,hy⟩
      have same := congrArg (fun f : Equiv.Perm charExS4DoubleCarrier => (f x).val) eq
      change g*y*g⁻¹ = y at same
      exact (mul_inv_eq_iff_eq_mul.mp same).symm
  · intro hh
    apply Equiv.ext
    intro x
    apply Subtype.ext
    change g*x.val*g⁻¹ = x.val
    apply mul_inv_eq_iff_eq_mul.mpr
    exact (hh x.val (show x.val ∈ charExS4VTable from Finset.mem_insert_of_mem x.property)).symm

private theorem charExS4VNormal : charExS4V.Normal where
  conj_mem x hx g := by
    change x ∈ charExS4VTable at hx
    change g*x*g⁻¹ ∈ charExS4VTable
    rw [charExS4VTable,Finset.mem_insert] at hx ⊢
    rcases hx with rfl | hx
    · left
      group
    · exact Or.inr (charExS4DoubleClosed _ _ hx)

-- Exercise 07(a): the three relabelings admit a three-cycle and a transposition.
theorem characteristicEx07DoubleTranspositions :
    Subgroup.normalizer (charExS4V : Set CharExS4) = ⊤ ∧
      Subgroup.centralizer (charExS4V : Set CharExS4) = charExS4V ∧
      Nat.card charExS4ActionHom.range = 6 := by
  have centSize : Nat.card (Subgroup.centralizer (charExS4V : Set CharExS4)) = 4 := by
    have count := Subgroup.card_ker_mul_card_range charExS4ActionHom
    rw [charExS4ActionKernel,charExS4ActionRangeSize,charExS4Card] at count
    omega
  have vSize : Nat.card charExS4V = 4 := (charExTableCard _ _ _).trans (by decide)
  have inc : charExS4V ≤ Subgroup.centralizer (charExS4V : Set CharExS4) := by
    intro x hx
    rw [Subgroup.mem_centralizer_iff]
    exact (by decide : ∀ x ∈ charExS4VTable, ∀ y ∈ charExS4VTable, y*x = x*y) x hx
  have n := Subgroup.normalizer_eq_top_iff.mpr charExS4VNormal
  exact ⟨n,(Subgroup.eq_of_le_of_card_ge inc (centSize.trans vSize.symm).le).symm,charExS4ActionRangeSize⟩

end S4KleinExercises


section S4QuotientExercises

open Arche.Lessons.Homomorphisms.Automorphisms

private def charExS4VMap (x : AutomorphismsV4) : CharExS4 :=
  charExS4d1 ^ x.toAdd.1.val * charExS4d2 ^ x.toAdd.2.val

private def charExS4VHom : AutomorphismsV4 →* charExS4V where
  toFun x := ⟨charExS4VMap x, (by decide : ∀ x, charExS4VMap x ∈ charExS4VTable) x⟩
  map_one' := Subtype.ext (by decide : charExS4VMap 1 = 1)
  map_mul' x y := Subtype.ext ((by decide : ∀ x y, charExS4VMap (x*y) = charExS4VMap x * charExS4VMap y) x y)

private noncomputable def charExS4VEquiv : AutomorphismsV4 ≃* charExS4V := by
  apply MulEquiv.ofBijective charExS4VHom
  apply (Nat.bijective_iff_injective_and_card _).mpr
  constructor
  · intro x y he
    exact (by decide : ∀ x y, charExS4VMap x = charExS4VMap y → x=y) x y
      (congrArg Subtype.val he)
  · rw [show Nat.card charExS4V = 4 from (charExTableCard _ _ _).trans (by decide), Nat.card_eq_fintype_card]
    decide

private theorem charExS4VAutSize : Nat.card (MulAut charExS4V) = 6 :=
  (Nat.card_congr (MulAut.congr charExS4VEquiv).symm.toEquiv).trans automorphismsV4TableAndOrders.2.2.2.1

private noncomputable def charExFiniteCyclicAutUnits (H : Type*) [Group H] [IsCyclic H]
    (m : ℕ) [NeZero m] (h : Nat.card H = m) : MulAut H ≃* (ZMod m)ˣ := by
  letI : IsCyclic (Multiplicative (ZMod m)) := isCyclic_multiplicative_iff.mpr inferInstance
  let e : H ≃* Multiplicative (ZMod m) := mulEquivOfCyclicCardEq
    (h.trans (Nat.card_zmod m).symm)
  exact (MulAut.congr e).trans ((MulAutMultiplicative (ZMod m)).trans
    (AddEquiv.toMultiplicativeLeft (ZMod.AddAutEquivUnits m)))

private theorem charExS4ThreeAutSize : Nat.card (MulAut charExS4Triple) = 2 := by
  let : IsCyclic charExS4Triple := charExS4TriplePowers ▸ (inferInstance : IsCyclic (Subgroup.zpowers charExS4r3))
  let e := charExFiniteCyclicAutUnits charExS4Triple 3 ((charExTableCard _ _ _).trans (by decide))
  rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  decide

private theorem charExS4FourAutSize : Nat.card (MulAut charExS4Quad) = 2 := by
  let : IsCyclic charExS4Quad := charExS4QuadPowers ▸ (inferInstance : IsCyclic (Subgroup.zpowers charExS4r4))
  let e := charExFiniteCyclicAutUnits charExS4Quad 4 ((charExTableCard _ _ _).trans (by decide))
  rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  decide

private theorem charExS4NCComparison (H : Subgroup CharExS4) (q : ℕ)
    (count : Nat.card (Subgroup.centralizer (H : Set CharExS4)) * q =
      Nat.card (Subgroup.normalizer (H : Set CharExS4))) :
    Nat.card ((Subgroup.normalizer (H : Set CharExS4)) ⧸
      (Subgroup.centralizer (H : Set CharExS4)).subgroupOf (Subgroup.normalizer (H : Set CharExS4))) = q := by
  let N := Subgroup.normalizer (H : Set CharExS4)
  let C := (Subgroup.centralizer (H : Set CharExS4)).subgroupOf N
  have nc : Nat.card C = Nat.card (Subgroup.centralizer (H : Set CharExS4)) :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe (Subgroup.centralizer_le_normalizer (H : Set CharExS4))).toEquiv
  have formula := C.card_mul_index
  rw [nc, ← count] at formula
  exact Nat.eq_of_mul_eq_mul_left Nat.card_pos formula

private noncomputable def charExS4NCIsFull (H : Subgroup CharExS4)
    (count : Nat.card ((Subgroup.normalizer (H : Set CharExS4)) ⧸
      (Subgroup.centralizer (H : Set CharExS4)).subgroupOf (Subgroup.normalizer (H : Set CharExS4))) =
        Nat.card (MulAut H)) :
    ((Subgroup.normalizer (H : Set CharExS4)) ⧸
      (Subgroup.centralizer (H : Set CharExS4)).subgroupOf (Subgroup.normalizer (H : Set CharExS4))) ≃*
        MulAut H := by
  let e := QuotientGroup.congr _ _ (MulEquiv.refl (Subgroup.normalizer (H : Set CharExS4)))
    (show H.normalizerMonoidHom.ker.map (MonoidHom.id _) =
      (Subgroup.centralizer (H : Set CharExS4)).subgroupOf (Subgroup.normalizer (H : Set CharExS4)) by
        rw [Subgroup.map_id, Subgroup.normalizerMonoidHom_ker])
  let f := (QuotientGroup.kerLift H.normalizerMonoidHom).comp e.symm.toMonoidHom
  exact MulEquiv.ofBijective f ((Nat.bijective_iff_injective_and_card _).mpr
    ⟨(QuotientGroup.kerLift_injective H.normalizerMonoidHom).comp e.symm.injective,count⟩)

theorem characteristicEx07ClassQuotientAndAutomorphismOrders :
    (Nat.card ((Subgroup.normalizer (charExS4V : Set CharExS4)) ⧸
      (Subgroup.centralizer (charExS4V : Set CharExS4)).subgroupOf (Subgroup.normalizer (charExS4V : Set CharExS4))) = 6 ∧
        Nat.card (MulAut charExS4V) = 6) ∧
    (Nat.card ((Subgroup.normalizer (charExS4Quad : Set CharExS4)) ⧸
      (Subgroup.centralizer (charExS4Quad : Set CharExS4)).subgroupOf (Subgroup.normalizer (charExS4Quad : Set CharExS4))) = 2 ∧
        Nat.card (MulAut charExS4Quad) = 2) ∧
    (Nat.card ((Subgroup.normalizer (charExS4Triple : Set CharExS4)) ⧸
      (Subgroup.centralizer (charExS4Triple : Set CharExS4)).subgroupOf (Subgroup.normalizer (charExS4Triple : Set CharExS4))) = 2 ∧
        Nat.card (MulAut charExS4Triple) = 2) := by
  refine ⟨⟨charExS4NCComparison _ _ ?_,charExS4VAutSize⟩,
    ⟨charExS4NCComparison _ _ ?_,charExS4FourAutSize⟩,⟨charExS4NCComparison _ _ ?_,charExS4ThreeAutSize⟩⟩
  · rw [characteristicEx07DoubleTranspositions.1, characteristicEx07DoubleTranspositions.2.1,
      Subgroup.card_top, charExS4Card, show Nat.card charExS4V = 4 from (charExTableCard _ _ _).trans (by decide)]
  · rw [charExS4QuadCentralizerSize,charExS4QuadNormalizerSize]
  · rw [charExS4TripleCentralizerSize,charExS4TripleNormalizerSize]

noncomputable def characteristicEx07WholeVAut :
    ((Subgroup.normalizer (charExS4V : Set CharExS4)) ⧸
      (Subgroup.centralizer (charExS4V : Set CharExS4)).subgroupOf (Subgroup.normalizer (charExS4V : Set CharExS4))) ≃*
      MulAut charExS4V :=
  charExS4NCIsFull _ (characteristicEx07ClassQuotientAndAutomorphismOrders.1.1.trans
    characteristicEx07ClassQuotientAndAutomorphismOrders.1.2.symm)

noncomputable def characteristicEx07WholeFourAut :
    ((Subgroup.normalizer (charExS4Quad : Set CharExS4)) ⧸
      (Subgroup.centralizer (charExS4Quad : Set CharExS4)).subgroupOf (Subgroup.normalizer (charExS4Quad : Set CharExS4))) ≃*
      MulAut charExS4Quad :=
  charExS4NCIsFull _ (characteristicEx07ClassQuotientAndAutomorphismOrders.2.1.1.trans
    characteristicEx07ClassQuotientAndAutomorphismOrders.2.1.2.symm)

noncomputable def characteristicEx07WholeThreeAut :
    ((Subgroup.normalizer (charExS4Triple : Set CharExS4)) ⧸
      (Subgroup.centralizer (charExS4Triple : Set CharExS4)).subgroupOf (Subgroup.normalizer (charExS4Triple : Set CharExS4))) ≃*
      MulAut charExS4Triple :=
  charExS4NCIsFull _ (characteristicEx07ClassQuotientAndAutomorphismOrders.2.2.1.trans
    characteristicEx07ClassQuotientAndAutomorphismOrders.2.2.2.symm)

end S4QuotientExercises


theorem characteristicEx04ExactlyFourFullyInvariant (H : Subgroup CharExProd) :
    (∀ f : CharExProd →* CharExProd, H.map f ≤ H) ↔
      H = ⊥ ∨ H = charExAxisB2 ∨ H = charExOmega ∨ H = ⊤ := by
  constructor
  · intro hm
    exact (characteristicEx04ExactlyFour H).mp
      (Subgroup.characteristic_iff_map_le.mpr fun f => hm f.toMonoidHom)
  · rintro (rfl | rfl | rfl | rfl)
    · intro f
      rw [Subgroup.map_bot]
    · exact characteristicEx04FullyInvariantByPowers.1
    · exact characteristicEx04FullyInvariantByPowers.2
    · intro f
      exact le_top

private def charExS4DihedralWord (x : CharExD4) : CharExS4 :=
  match x with
  | .r i => charExS4r4 ^ i.val
  | .sr i => charExS4t13 * charExS4r4 ^ i.val

-- The two displayed generators give the dihedral normalizer.
noncomputable def characteristicEx07FourNormalizerDihedral : CharExD4 ≃*
    Subgroup.normalizer (charExS4Quad : Set CharExS4) := by
  let N := Subgroup.normalizer (charExS4Quad : Set CharExS4)
  have genr : charExS4r4 ∈ N := by
    change _ ∈ Subgroup.normalizer (charExS4Quad : Set CharExS4)
    rw [characteristicEx07FourCycle.1]
    exact Subgroup.subset_closure (by simp)
  have gens : charExS4t13 ∈ N := by
    change _ ∈ Subgroup.normalizer (charExS4Quad : Set CharExS4)
    rw [characteristicEx07FourCycle.1]
    exact Subgroup.subset_closure (by simp)
  have member (x : CharExD4) : charExS4DihedralWord x ∈ N := by
    cases x with
    | r i => exact N.pow_mem genr _
    | sr i => exact N.mul_mem gens (N.pow_mem genr _)
  let f : CharExD4 →* N :=
    { toFun := fun x => ⟨charExS4DihedralWord x,member x⟩
      map_one' := Subtype.ext (by decide : charExS4DihedralWord 1 = 1)
      map_mul' := fun x y => Subtype.ext ((by decide : ∀ a b,
        charExS4DihedralWord (a*b) = charExS4DihedralWord a * charExS4DihedralWord b) x y) }
  apply MulEquiv.ofBijective f
  apply (Nat.bijective_iff_injective_and_card _).mpr
  constructor
  · intro x y he
    exact (by decide : ∀ a b, charExS4DihedralWord a = charExS4DihedralWord b → a=b) x y
      (congrArg Subtype.val he)
  · rw [charExS4QuadNormalizerSize, Nat.card_eq_fintype_card]
    decide

theorem characteristicEx07TranspositionRelabelsThreeCycle :
    charExS4t12*charExS4r3*charExS4t12⁻¹ = charExS4r3⁻¹ := by decide

private abbrev charExS3r : CharExS3 := charEx12 * charEx23

theorem characteristicEx08CyclicNormalNeedNotBeCentral :
    (Subgroup.zpowers charExS3r).Normal ∧ ¬ Subgroup.zpowers charExS3r ≤ Subgroup.center CharExS3 := by
  have he : Subgroup.zpowers charExS3r = alternatingGroup (Fin 3) := by
    refine charExZpowersFromList _ _ ?_ ?_
    · exact (characteristicEx03AlternatingByCubes.2 _).mpr (by decide)
    · intro x hx
      have hh := (characteristicEx03AlternatingByCubes.2 x).mp hx
      obtain ⟨k,hk⟩ := (by decide : ∀ x : CharExS3, x^3 = 1 → ∃ k : Fin 3, charExS3r^k.val = x) x hh
      exact ⟨k.val,hk⟩
  refine ⟨he ▸ (inferInstance : (alternatingGroup (Fin 3)).Normal),?_⟩
  intro inc
  have m := (Subgroup.mem_center_iff.mp (inc (Subgroup.mem_zpowers charExS3r))) charEx12
  exact (by decide : charEx12*charExS3r ≠ charExS3r*charEx12) m

private abbrev CharExC3 := Multiplicative (ZMod 3)
private abbrev CharExC3Top := (⊤ : Subgroup CharExC3)

private def charExTopInversion : MulAut CharExC3Top where
  toFun x := x⁻¹
  invFun x := x⁻¹
  left_inv := inv_inv
  right_inv := inv_inv
  map_mul' := mul_inv

theorem characteristicEx08ConjugationNeedNotBeOnto :
    ¬ Function.Surjective (MulAut.conjNormal (H := CharExC3Top)) := by
  intro surj
  obtain ⟨g, hg⟩ := surj charExTopInversion
  let x : CharExC3Top := ⟨Multiplicative.ofAdd 1,trivial⟩
  have hh := congrArg (fun f : MulAut CharExC3Top => (f x).val) hg
  change g*x.val*g⁻¹ = x.val⁻¹ at hh
  have triv : g*x.val*g⁻¹ = x.val := by rw [mul_comm g, mul_inv_cancel_right]
  exact (by decide : (Multiplicative.ofAdd (1 : ZMod 3) : CharExC3) ≠
    (Multiplicative.ofAdd (1 : ZMod 3) : CharExC3)⁻¹) (triv.symm.trans hh)


private def charExGroupAt (i : Fin 8) : Subgroup CharExProd :=
  ![⊥,charExAxisA,charExAxisB2,charExAxisAB2,charExAxisB,charExAxisAB,charExOmega,⊤] i

private def charExGroupTableAt (i : Fin 8) : Finset CharExProd :=
  ![{1},charExOrderTwoFinset charExA,charExOrderTwoFinset (charExB^2),
    charExOrderTwoFinset charExAB2,charExOrderFourFinset charExB,
    charExOrderFourFinset charExAB,charExOmegaFinset,Finset.univ] i

private theorem charExGroupAtMember (i : Fin 8) (x : CharExProd) :
    x ∈ charExGroupAt i ↔ x ∈ charExGroupTableAt i := by
  fin_cases i
  · change x ∈ (⊥ : Subgroup CharExProd) ↔ x ∈ ({1} : Finset CharExProd)
    simp
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · change x ∈ (⊤ : Subgroup CharExProd) ↔ x ∈ (Finset.univ : Finset CharExProd)
    simp

theorem characteristicEx04ExactlyEightSubgroups : Nat.card (Subgroup CharExProd) = 8 := by
  have inj : Function.Injective charExGroupAt := by
    intro i j he
    have tables : charExGroupTableAt i = charExGroupTableAt j := by
      ext x
      rw [← charExGroupAtMember, ← charExGroupAtMember, he]
    exact (by decide : ∀ i j, charExGroupTableAt i = charExGroupTableAt j → i=j) i j tables
  have sur : Function.Surjective charExGroupAt := by
    intro H
    rcases characteristicEx04SubgroupList H with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩
    · exact ⟨4,rfl⟩
    · exact ⟨5,rfl⟩
    · exact ⟨6,rfl⟩
    · exact ⟨7,rfl⟩
  exact (Nat.card_congr (Equiv.ofBijective _ ⟨inj,sur⟩).symm).trans (Nat.card_fin 8)

end

section

open Subgroup

section ExerciseProductFactors

variable {A B : Type*} [Group A] [Group B]

theorem characteristicExercise11SwapMovesSlice (H : Subgroup A) :
    (H.prod (⊥ : Subgroup A)).map (MulEquiv.prodComm : A × A ≃* A × A).toMonoidHom =
      (⊥ : Subgroup A).prod H := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨hy.2,hy.1⟩
  · intro hx
    exact ⟨(x.2,x.1),⟨hx.2,hx.1⟩,by cases x; rfl⟩

theorem characteristicExercise11ProductWithSameGroupIffTrivial (H : Subgroup A) :
    characteristicByInclusion (H.prod (⊥ : Subgroup A)) ↔ H = ⊥ := by
  constructor
  · intro hc
    have swap := hc (MulEquiv.prodComm : A × A ≃* A × A)
    rw [characteristicExercise11SwapMovesSlice H] at swap
    rw [Subgroup.eq_bot_iff_forall]
    intro x hx
    have atBottom := (swap (show ((1,x) : A × A) ∈ (⊥ : Subgroup A).prod H from ⟨one_mem _,hx⟩)).2
    exact Subgroup.mem_bot.mp atBottom
  · rintro rfl
    intro f
    rw [Subgroup.bot_prod_bot,Subgroup.map_bot]

theorem characteristicExercise11C2Counterexamples :
    characteristicByInclusion (⊤ : Subgroup (Multiplicative (ZMod 2))) ∧
    ¬ characteristicByInclusion
      ((⊤ : Subgroup (Multiplicative (ZMod 2))).prod (⊥ : Subgroup (Multiplicative (ZMod 2)))) := by
  refine ⟨fun _ => le_top,?_⟩
  rw [characteristicExercise11ProductWithSameGroupIffTrivial]
  exact top_ne_bot

theorem characteristicExercise11CoprimeProductSlice [Finite A] [Finite B]
    (cop : (Nat.card A).Coprime (Nat.card B)) :
    let S := (⊤ : Subgroup A).prod (⊥ : Subgroup B)
    S.Normal ∧ Nat.card S = Nat.card A ∧ S.index = Nat.card B ∧
      fullyInvariantByInclusion S ∧ characteristicByInclusion S := by
  intro S
  let p := MonoidHom.snd A B
  have ker : p.ker = S := by
    ext x
    exact ⟨fun h => ⟨Subgroup.mem_top _,Subgroup.mem_bot.mpr h⟩,fun h => Subgroup.mem_bot.mp h.2⟩
  let nS : S.Normal := ker ▸ MonoidHom.normal_ker p
  have card : Nat.card S = Nat.card A := by
    change Nat.card ((⊤ : Subgroup A).prod (⊥ : Subgroup B)) = _
    rw [Nat.card_congr (Subgroup.prodEquiv _ _).toEquiv,Nat.card_prod,Subgroup.card_top,Subgroup.card_bot,mul_one]
  have ix : S.index = Nat.card B := by
    have onto : Function.Surjective p := fun b => ⟨(1,b),rfl⟩
    rw [← ker]
    exact Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective p onto).toEquiv
  have charCop : (Nat.card S).Coprime S.index := by rwa [card,ix]
  exact ⟨nS,card,ix,normalHallFullyInvariantByPowerCriterion S charCop,normalHallCharacteristicByUniqueness S charCop⟩

end ExerciseProductFactors

section ExerciseTorsion

variable (A : Type*) [CommGroup A]

def characteristicExercise11Torsion : Subgroup A :=
  Subgroup.ofDiv {x | ∃ k : ℕ, 0 < k ∧ x^k = 1} ⟨1,1,by decide,one_pow _⟩ (by
    rintro x ⟨k,hk,hx⟩ y ⟨l,hl,hy⟩
    refine ⟨k*l,Nat.mul_pos hk hl,?_⟩
    change (x*y⁻¹)^(k*l) = 1
    rw [mul_pow,inv_pow,pow_mul x k l,Nat.mul_comm k l,pow_mul y l k,hx,hy,one_pow,one_pow,inv_one,mul_one])

theorem characteristicExercise11TorsionIsFullyInvariant :
    fullyInvariantByInclusion (characteristicExercise11Torsion A) ∧
      characteristicByInclusion (characteristicExercise11Torsion A) := by
  have h : fullyInvariantByInclusion (characteristicExercise11Torsion A) := by
    intro f _ hz
    obtain ⟨x, ⟨k,hk,pow⟩,rfl⟩ := hz
    exact ⟨k,hk,by rw [← map_pow,pow,map_one]⟩
  exact ⟨h,fullyInvariantSubgroupsAreCharacteristic _ h⟩

end ExerciseTorsion

theorem characteristicExercise10ByImageOrder {G : Type*} [Group G]
    (H : Subgroup G) [H.Normal] (cop : (Nat.card H).Coprime H.index) :
    fullyInvariantByInclusion H := by
  intro f
  apply hallContainsSmallerByImageOrder H (H.map f) cop
  exact H.card_map_dvd f

theorem characteristicExercise12SmallestPrimeNormalIsCentral {G : Type*} [Group G] [Finite G]
    (p : ℕ) (hp : p.Prime) (minimal : ∀ q : ℕ, q.Prime → q ∣ Nat.card G → p ≤ q)
    (N : Subgroup G) [N.Normal] (size : Nat.card N = p) :
    N ≤ center G := by
  let : Fact p.Prime := ⟨hp⟩
  let : IsCyclic N := isCyclic_of_prime_card size
  let Q := normalizer (N : Set G)
  let C := centralizer (N : Set G)
  let C' := C.subgroupOf Q
  let : C'.Normal := centralizerNormalInNormalizerByKernel N
  let e := normalizerQuotientCentralizerIntoAuto N
  have nQ : Q = ⊤ := globalNormalizerWhenNormal N inferInstance
  have ed : C'.index ∣ Nat.card (MulAut N) := by
    change Nat.card (Q ⧸ C') ∣ Nat.card (MulAut N)
    rw [Nat.card_congr e.toEquiv]
    exact (normalizerConjugatesOnSubgroup N).range.card_subgroup_dvd_card
  have autN : Nat.card (MulAut N) = p-1 := by
    rw [IsCyclic.card_mulAut,size,Nat.totient_prime hp]
  rw [autN] at ed
  have gd : C'.index ∣ Nat.card G := C'.index_dvd_card.trans Q.card_subgroup_dvd_card
  have idx : C'.index = 1 := by
    by_contra neq
    obtain ⟨q,hq,dq⟩ := Nat.ne_one_iff_exists_prime_dvd.mp neq
    have large : p ≤ q := minimal q hq (dq.trans gd)
    have small : q ≤ p-1 := Nat.le_of_dvd (by have := hp.two_le; omega) (dq.trans ed)
    exact (not_le_of_gt (by have := hp.two_le; omega : p-1 < p)) (large.trans small)
  have top : C' = ⊤ := Subgroup.index_eq_one.mp idx
  intro x hx
  apply Subgroup.mem_center_iff.mpr
  intro g
  have gQ : g ∈ Q := nQ.symm ▸ Subgroup.mem_top g
  have gc : g ∈ C := by
    have h : (⟨g,gQ⟩ : Q) ∈ C' := top.symm ▸ Subgroup.mem_top _
    exact h
  exact (Subgroup.mem_centralizer_iff.mp gc x hx).symm

end

section

open Subgroup

section ExercisePowerQuotients

variable {G : Type*} [Group G]

private abbrev ch15Power (G : Type*) [Group G] (n : ℕ) := powerGeneratedSubgroup G (n : ℤ)

private theorem ch15PowerAsNat (n : ℕ) :
    ch15Power G n = closure (Set.range fun x : G => x^n) := by
  simp only [powerGeneratedSubgroup,zpow_natCast]

private theorem ch15PowerMember (n : ℕ) (g : G) : g^n ∈ ch15Power G n := by
  rw [ch15PowerAsNat]
  exact subset_closure ⟨g,rfl⟩

private theorem ch15PowerNormal (n : ℕ) : (ch15Power G n).Normal :=
  powerGeneratedSubgroupNormal n

theorem characteristicExercise15PowerQuotientUniversal (n : ℕ) :
    let _ := ch15PowerNormal (G := G) n
    (∀ y : G ⧸ ch15Power G n, y^n = 1) ∧
    ∀ (N : Subgroup G) [N.Normal], (∀ y : G ⧸ N, y^n = 1) → ch15Power G n ≤ N := by
  let := ch15PowerNormal (G := G) n
  constructor
  · intro y
    obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective y
    rw [← QuotientGroup.mk_pow,QuotientGroup.eq_one_iff]
    exact ch15PowerMember n x
  · intro N _ all
    rw [ch15PowerAsNat,closure_le]
    rintro _ ⟨y,rfl⟩
    have q := all (QuotientGroup.mk y)
    rw [← QuotientGroup.mk_pow,QuotientGroup.eq_one_iff] at q
    exact q

theorem characteristicExercise15CoprimePowersAreOnto (n : ℕ) [Finite G]
    (cop : n.Coprime (Nat.card G)) :
    Function.Surjective (fun x : G => x^n) ∧ ch15Power G n = ⊤ := by
  let k := Nat.card G
  let a := Int.gcdA n k
  let b := Int.gcdB n k
  have gcd : Int.gcd (n : ℤ) k = 1 := by exact cop
  have id : (1 : ℤ) = (n : ℤ)*a + (k : ℤ)*b := by simpa only [gcd,Int.natCast_one] using Int.gcd_eq_gcd_ab (n : ℤ) k
  have onto : Function.Surjective (fun x : G => x^n) := by
    intro x
    refine ⟨x^a,?_⟩
    have killed : x^(k : ℤ) = 1 := by rw [zpow_natCast]; exact pow_card_eq_one'
    calc
      (x^a)^n = x^((n:ℤ)*a) := by rw [← zpow_natCast,← zpow_mul,mul_comm]
      _ = x^((n:ℤ)*a)*1 := (mul_one _).symm
      _ = x^((n:ℤ)*a)*(x^(k:ℤ))^b := by rw [killed,one_zpow]
      _ = x^(1 : ℤ) := by rw [← zpow_mul,← zpow_add,← id]
      _ = x := zpow_one x
  refine ⟨onto,top_unique ?_⟩
  intro x _
  obtain ⟨y,rfl⟩ := onto x
  exact ch15PowerMember n y

theorem characteristicExercise15SquareQuotientIsAbelian :
    let _ := ch15PowerNormal (G := G) 2
    IsMulCommutative (G ⧸ ch15Power G 2) := by
  let := ch15PowerNormal (G := G) 2
  have sq := (characteristicExercise15PowerQuotientUniversal (G := G) 2).1
  have inv (x : G ⧸ ch15Power G 2) : x⁻¹ = x :=
    ((mul_eq_one_iff_eq_inv).mp (by simpa only [pow_two] using sq x)).symm
  exact ⟨⟨fun x y => calc
    x*y = (x*y)⁻¹ := (inv (x*y)).symm
    _ = y⁻¹*x⁻¹ := mul_inv_rev _ _
    _ = y*x := by rw [inv x,inv y]⟩⟩

end ExercisePowerQuotients

end

section

open Subgroup Finset
open Arche.Lessons.Homomorphisms.Automorphisms

section PowerSubgroupNamedExamples

private theorem ch15PowerEqOfValues {G : Type*} [Group G] (n : ℕ) (H : Subgroup G)
    (h : ∀ x : G, x ∈ H ↔ ∃ a : G, a^n = x) : ch15Power G n = H := by
  rw [ch15PowerAsNat]
  apply le_antisymm
  · rw [closure_le]
    exact fun x hx => (h x).mpr hx
  · exact fun x hx => subset_closure ((h x).mp hx)

private theorem ch15SymmetricCubes {α : Type*} [Finite α] :
    ch15Power (Equiv.Perm α) 3 = ⊤ := by
  classical
  apply top_unique
  rw [← Equiv.Perm.closure_isSwap,Subgroup.closure_le]
  rintro _ ⟨i,j,ne,rfl⟩
  have square : (Equiv.swap i j)^2 = 1 := by rw [pow_two,Equiv.swap_mul_self]
  have cube : (Equiv.swap i j)^3 = Equiv.swap i j := by rw [pow_succ,square,one_mul]
  exact cube ▸ ch15PowerMember 3 (Equiv.swap i j)

private theorem ch15CubeGenerators {G : Type*} [Group G] (r s : G)
    (rCube : (r^3)^3 = r) (sCube : (s^3)^3=s)
    (generates : ∀ x : G, ∃ i j : ℕ, r^i*s^j=x) :
    ch15Power G 3 = ⊤ := by
  have hr : r ∈ ch15Power G 3 := rCube ▸ ch15PowerMember 3 (r^3)
  have hs : s ∈ ch15Power G 3 := sCube ▸ ch15PowerMember 3 (s^3)
  apply top_unique
  intro x _
  obtain ⟨i,j,rfl⟩ := generates x
  exact mul_mem (pow_mem hr i) (pow_mem hs j)

private theorem ch15S3Squares :
    ∀ x : ChS3, x ∈ characteristicS3Alternating ↔ ∃ a : ChS3, a^2=x :=
  (by decide : ∀ x : ChS3, x ∈ chSA ↔ ∃ a : ChS3, a^2=x)

private theorem ch15A4Cubes :
    ∀ x : ChA4, x ∈ characteristicA4Klein ↔ ∃ a : ChA4, a^3=x :=
  (by decide : ∀ x : ChA4, x ∈ chAV ↔ ∃ a : ChA4, a^3=x)

private theorem ch15A4SquaresGenerate : ch15Power ChA4 2 = ⊤ := by
  have ca : chAa ∈ ch15Power ChA4 2 := by
    obtain ⟨t,ht⟩ : ∃ t : ChA4, t^2=chAa := by decide
    exact ht ▸ ch15PowerMember 2 t
  have cb : chAb ∈ ch15Power ChA4 2 := by
    obtain ⟨s,t,hs,ht,e⟩ : ∃ s t : ChA4, s∈chACycles ∧ t∈chACycles ∧ s*t=chAb := by decide
    have root : ∀ a : ChA4, a∈chACycles → ∃ b : ChA4, b^2=a := by decide
    obtain ⟨x,hx⟩ := root s hs
    obtain ⟨y,hy⟩ := root t ht
    exact e ▸ mul_mem (hx ▸ ch15PowerMember 2 x) (hy ▸ ch15PowerMember 2 y)
  apply top_unique
  rw [← chA4GenerationBySix,closure_le]
  intro y hy
  rcases (Set.mem_insert_iff.mp hy) with eq | eq
  · exact eq.symm ▸ ca
  · exact (Set.mem_singleton_iff.mp eq).symm ▸ cb

private theorem ch15S4Squares :
    ∀ x : ChS4, x ∈ alternatingGroup (Fin 4) ↔ ∃ a : ChS4, a^2=x := by
  intro x
  rw [Equiv.Perm.mem_alternatingGroup]
  exact (by decide : ∀ x : ChS4, x.sign = 1 ↔ ∃ a : ChS4, a^2=x) x

theorem characteristicExercise15PowerSubgroupTable :
    ch15Power ChS3 2 = characteristicS3Alternating ∧ ch15Power ChS3 3 = ⊤ ∧
    ch15Power ChD4 2 = characteristicD4Centre ∧ ch15Power ChD4 3 = ⊤ ∧
    ch15Power ChQ8 2 = characteristicQuaternionCentre ∧ ch15Power ChQ8 3 = ⊤ ∧
    ch15Power ChA4 2 = ⊤ ∧ ch15Power ChA4 3 = characteristicA4Klein ∧
    ch15Power ChS4 2 = alternatingGroup (Fin 4) ∧ ch15Power ChS4 3 = ⊤ := by
  have dg : ∀ x : ChD4, ∃ i : Fin 4, ∃ j : Fin 2, chDR^i.val * chDS^j.val = x := by decide
  have qg : ∀ x : ChQ8, ∃ i : Fin 4, ∃ j : Fin 2, chQi^i.val * chQj^j.val = x := by decide
  refine ⟨ch15PowerEqOfValues 2 _ ch15S3Squares,ch15SymmetricCubes,
    ch15PowerEqOfValues 2 _ chD4CentresAsSquareValues.2,?_ ,ch15PowerEqOfValues 2 _ chQ8CentresAsSquareValues.2,?_,
    ch15A4SquaresGenerate,ch15PowerEqOfValues 3 _ ch15A4Cubes,ch15PowerEqOfValues 2 _ ch15S4Squares,ch15SymmetricCubes⟩
  · exact ch15CubeGenerators chDR chDS (by decide) (by decide) (fun x => by
      obtain ⟨i,j,h⟩ := dg x
      exact ⟨i.val,j.val,h⟩)
  · exact ch15CubeGenerators chQi chQj (by decide) (by decide) (fun x => by
      obtain ⟨i,j,h⟩ := qg x
      exact ⟨i.val,j.val,h⟩)

theorem characteristicExercise15SquaresAreSubgroups :
    (Set.range fun x : ChS3 => x^2) = characteristicS3Alternating ∧
    (Set.range fun x : ChD4 => x^2) = characteristicD4Centre ∧
    (Set.range fun x : ChQ8 => x^2) = characteristicQuaternionCentre ∧
    (Set.range fun x : ChS4 => x^2) = alternatingGroup (Fin 4) ∧
    Nat.card (Set.range fun x : ChA4 => x^2) = 9 ∧
    ¬ ∃ H : Subgroup ChA4, (H : Set ChA4) = Set.range (fun x => x^2) := by
  have card : Nat.card (Set.range fun x : ChA4 => x^2) = 9 := by
    let s : Finset ChA4 := univ.image (fun x => x^2)
    have eq : Set.range (fun x : ChA4 => x^2) = s := by ext x; simp [s]
    rw [eq]
    change Nat.card s = 9
    rw [Nat.card_eq_fintype_card,Fintype.card_coe]
    decide
  refine ⟨Set.ext (fun x => (ch15S3Squares x).symm),Set.ext (fun x => (chD4CentresAsSquareValues.2 x).symm),
    Set.ext (fun x => (chQ8CentresAsSquareValues.2 x).symm),Set.ext (fun x => (ch15S4Squares x).symm),card,?_⟩
  rintro ⟨H,h⟩
  have div := H.card_subgroup_dvd_card
  have hcard : Nat.card H = 9 := by
    change Nat.card (H : Set ChA4) = 9
    rw [h,card]
  rw [hcard,chA4Card] at div
  exact (by decide : ¬ 9 ∣ 12) div

theorem characteristicExercise15PowerSubgroupOrders :
    [(Nat.card (ch15Power ChS3 2),Nat.card (ch15Power ChS3 3)),
     (Nat.card (ch15Power ChD4 2),Nat.card (ch15Power ChD4 3)),
     (Nat.card (ch15Power ChQ8 2),Nat.card (ch15Power ChQ8 3)),
     (Nat.card (ch15Power ChA4 2),Nat.card (ch15Power ChA4 3)),
     (Nat.card (ch15Power ChS4 2),Nat.card (ch15Power ChS4 3))] =
      [(3,6),(2,8),(2,8),(12,4),(12,24)] := by
  obtain ⟨a,b,c,d,e,f,g,h,i,j⟩ := characteristicExercise15PowerSubgroupTable
  have a3 : Nat.card characteristicS3Alternating = 3 := (charNamedCard _ _).trans (by decide)
  have q2 : Nat.card characteristicQuaternionCentre = 2 := (charNamedCard _ _).trans (by decide)
  have s3 : Nat.card ChS3 = 6 := by rw [Nat.card_eq_fintype_card]; decide
  have q8 : Nat.card ChQ8 = 8 := by rw [Nat.card_eq_fintype_card]; decide
  have s4 : Nat.card ChS4 = 24 := by rw [Nat.card_eq_fintype_card]; decide
  rw [a,b,c,d,e,f,g,h,i,j,Subgroup.card_top,Subgroup.card_top,Subgroup.card_top,Subgroup.card_top,
    Subgroup.card_top,a3,s3,chD4CardCentre,chD4Card,q2,q8,chA4Card,chA4CardKlein,s4]

end PowerSubgroupNamedExamples

end

section

open Subgroup
open Arche.Lessons.Homomorphisms.Automorphisms

theorem characteristicExercise09EndomorphismCommutesOnlyWithRange {G : Type*} [Group G]
    (f : G →* G) (z : G) (hz : z ∈ center G) :
    f z ∈ centralizer (f.range : Set G) := by
  apply Subgroup.mem_centralizer_iff.mpr
  rintro _ ⟨x,rfl⟩
  rw [← map_mul,← map_mul,Subgroup.mem_center_iff.mp hz x]

theorem characteristicExercise09FailureAtStepFour :
    ¬ Function.Surjective characteristicCentreProjectionEndomorphism ∧
    ¬ fullyInvariantByInclusion (center (ChC2 × ChS3)) ∧
    characteristicCentreProjectionEndomorphism (chCt,1) ∈
      centralizer (characteristicCentreProjectionEndomorphism.range : Set (ChC2 × ChS3)) := by
  obtain ⟨_,central,_,out,_,noRange⟩ := characteristicProductCentreEndomorphismWitness
  refine ⟨fun onto => noRange (onto _),?_,characteristicExercise09EndomorphismCommutesOnlyWithRange _ _ central⟩
  exact fun full => out (full _ ⟨_,central,rfl⟩)

theorem characteristicExercise12S3RequiresPrimeHypothesis :
    let N := characteristicS3Alternating
    N.Normal ∧ Nat.card N = 3 ∧ ¬ N ≤ center ChS3 ∧
    centralizer (N : Set ChS3) = N ∧
    Nat.card (MulAut N) = 2 ∧ 2 ∣ Nat.card ChS3 := by
  intro N
  have norm : N.Normal := by
    let : N.Characteristic := characteristicS3CubesOpening.1
    infer_instance
  have count : Nat.card N = 3 := (charNamedCard _ _).trans (by decide)
  have small : Nat.card ChS3 = 6 := by rw [Nat.card_eq_fintype_card]; decide
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  let : IsCyclic N := isCyclic_of_prime_card count
  have autN : Nat.card (MulAut N) = 2 := by rw [IsCyclic.card_mulAut,count]; decide
  have central : centralizer (N : Set ChS3) = N := by
    ext x
    rw [Subgroup.mem_centralizer_iff]
    change (∀ y : ChS3, y ∈ chSA → y*x=x*y) ↔ x ∈ chSA
    exact (by decide : ∀ x : ChS3, (∀ y : ChS3, y∈chSA → y*x=x*y) ↔ x∈chSA) _
  refine ⟨norm,count,?_,central,autN,by rw [small]; decide⟩
  have gen : chSc ∈ N := by change chSc ∈ chSA; decide
  intro h
  have contr := Subgroup.mem_center_iff.mp (h gen) chSx
  exact (by decide : chSx * chSc ≠ chSc * chSx) contr

theorem characteristicExercise13NormalIsNotEnough :
    let H := characteristicV4FirstLine
    let _ := characteristicV4MovingALine.1
    H.Normal ∧ ¬ H.Characteristic ∧ (H.map (QuotientGroup.mk' H)).Characteristic ∧
    ¬ ∃ f : ChV4 ⧸ H →* ChV4 ⧸ H,
      ∀ x : ChV4, f (QuotientGroup.mk x) = QuotientGroup.mk (automorphismsV4SwapAB x) := by
  intro H
  let := characteristicV4MovingALine.1
  have one : H.map (QuotientGroup.mk' H) = ⊥ := by
    rw [Subgroup.eq_bot_iff_forall]
    rintro _ ⟨x,hx,rfl⟩
    exact (QuotientGroup.eq_one_iff x).mpr hx
  refine ⟨characteristicV4MovingALine.1,characteristicV4MovingALine.2.1,one.symm ▸ inferInstance,?_⟩
  rintro ⟨F,resp⟩
  have ha : chVa ∈ H := by change chVa ∈ chVSingle chVa; decide
  have notB : automorphismsV4SwapAB chVa ∉ H := by change automorphismsV4SwapAB chVa ∉ chVSingle chVa; decide
  have lifts : (QuotientGroup.mk chVa : ChV4 ⧸ H) = 1 := (QuotientGroup.eq_one_iff chVa).mpr ha
  have bad := resp chVa
  rw [lifts,map_one] at bad
  exact notB ((QuotientGroup.eq_one_iff _).mp bad.symm)

end

section

open Subgroup

section ExerciseElementaryAbelianEight

private abbrev Ch14Bit := Multiplicative (ZMod 2)
abbrev CharacteristicExercise14ElementaryEight := Ch14Bit × Ch14Bit × Ch14Bit
private abbrev Ch14E := CharacteristicExercise14ElementaryEight

private def ch14Bit : Ch14Bit := Multiplicative.ofAdd 1
private def ch14A : Ch14E := (ch14Bit,1,1)
private def ch14B : Ch14E := (1,ch14Bit,1)
private def ch14C : Ch14E := (1,1,ch14Bit)

private theorem ch14Card : Nat.card Ch14E = 8 :=
  Nat.card_eq_fintype_card.trans (by decide)

private def ch14ExponentHom (x : Ch14E) : Ch14Bit →* Ch14E where
  toFun i := x^i.toAdd.val
  map_one' := (by decide : ∀ a : Ch14E, a^(1 : Ch14Bit).toAdd.val=1) x
  map_mul' := (by decide : ∀ a : Ch14E, ∀ i j : Ch14Bit,
    a^(i*j).toAdd.val=a^i.toAdd.val*a^j.toAdd.val) x

private def ch14Eval (x y z : Ch14E) : Ch14E →* Ch14E where
  toFun i := ch14ExponentHom x i.1 * ch14ExponentHom y i.2.1 * ch14ExponentHom z i.2.2
  map_one' := by change ch14ExponentHom x 1 * ch14ExponentHom y 1 * ch14ExponentHom z 1 = 1; simp
  map_mul' i j := by
    change ch14ExponentHom x (i.1*j.1) * ch14ExponentHom y (i.2.1*j.2.1) *
      ch14ExponentHom z (i.2.2*j.2.2) = _
    change _ = (ch14ExponentHom x i.1 * ch14ExponentHom y i.2.1 * ch14ExponentHom z i.2.2) *
      (ch14ExponentHom x j.1 * ch14ExponentHom y j.2.1 * ch14ExponentHom z j.2.2)
    rw [map_mul,map_mul,map_mul]
    ac_rfl

private theorem ch14EvalA (x y z : Ch14E) : ch14Eval x y z ch14A = x :=
  (by decide : ∀ a b c : Ch14E, ch14Eval a b c ch14A = a) x y z
private theorem ch14EvalB (x y z : Ch14E) : ch14Eval x y z ch14B = y :=
  (by decide : ∀ a b c : Ch14E, ch14Eval a b c ch14B = b) x y z
private theorem ch14EvalC (x y z : Ch14E) : ch14Eval x y z ch14C = z :=
  (by decide : ∀ a b c : Ch14E, ch14Eval a b c ch14C = c) x y z

private noncomputable def ch14BasisAut (x y z : Ch14E)
    (basis : Subgroup.closure ({x,y,z} : Set Ch14E) = ⊤) : MulAut Ch14E := by
  let f := ch14Eval x y z
  have full : f.range = ⊤ := by
    apply top_unique
    rw [← basis,Subgroup.closure_le]
    intro a ha
    rcases (show a=x ∨ a=y ∨ a=z by simpa using ha) with ha | ha | ha
    · exact ⟨ch14A,(ch14EvalA x y z).trans ha.symm⟩
    · exact ⟨ch14B,(ch14EvalB x y z).trans ha.symm⟩
    · exact ⟨ch14C,(ch14EvalC x y z).trans ha.symm⟩
  have onto := f.range_eq_top.mp full
  exact MulEquiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr onto,onto⟩

private def ch14PairHom (x y : Ch14E) : Ch14Bit × Ch14Bit →* Ch14E where
  toFun ij := ch14ExponentHom x ij.1 * ch14ExponentHom y ij.2
  map_one' := by change ch14ExponentHom x 1 * ch14ExponentHom y 1 = 1; simp
  map_mul' i j := by
    change ch14ExponentHom x (i.1*j.1) * ch14ExponentHom y (i.2*j.2) =
      (ch14ExponentHom x i.1*ch14ExponentHom y i.2)*(ch14ExponentHom x j.1*ch14ExponentHom y j.2)
    rw [map_mul,map_mul]
    ac_rfl

private theorem ch14PairValues (x y : Ch14E) :
    ∀ a : Ch14E, a ∈ (ch14PairHom x y).range ↔ a=1 ∨ a=x ∨ a=y ∨ a=x*y := by
  intro a
  change (∃ i : Ch14Bit × Ch14Bit, ch14PairHom x y i = a) ↔ _
  have one : ch14PairHom x y (1,1) = 1 :=
    (by decide : ∀ x y : Ch14E, ch14PairHom x y (1,1) = 1) x y
  have xval : ch14PairHom x y (ch14Bit,1) = x :=
    (by decide : ∀ x y : Ch14E, ch14PairHom x y (ch14Bit,1) = x) x y
  have yval : ch14PairHom x y (1,ch14Bit) = y :=
    (by decide : ∀ x y : Ch14E, ch14PairHom x y (1,ch14Bit) = y) x y
  have xy : ch14PairHom x y (ch14Bit,ch14Bit) = x*y :=
    (by decide : ∀ x y : Ch14E, ch14PairHom x y (ch14Bit,ch14Bit) = x*y) x y
  have bit : ∀ b : Ch14Bit, b=1 ∨ b=ch14Bit := by decide
  constructor
  · rintro ⟨⟨i,j⟩,rfl⟩
    rcases bit i with rfl | rfl <;> rcases bit j with rfl | rfl
    · exact Or.inl one
    · exact Or.inr (Or.inr (Or.inl yval))
    · exact Or.inr (Or.inl xval)
    · exact Or.inr (Or.inr (Or.inr xy))
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨(1,1),one⟩
    · exact ⟨(ch14Bit,1),xval⟩
    · exact ⟨(1,ch14Bit),yval⟩
    · exact ⟨(ch14Bit,ch14Bit),xy⟩

private theorem ch14PairClosure (x y : Ch14E) : Subgroup.closure ({x,y} : Set Ch14E) = (ch14PairHom x y).range := by
  apply le_antisymm
  · rw [closure_le]
    intro a ha
    rcases (show a=x ∨ a=y by simpa using ha) with ha | ha
    · exact (ch14PairValues x y _).mpr (Or.inr (Or.inl ha))
    · exact (ch14PairValues x y _).mpr (Or.inr (Or.inr (Or.inl ha)))
  · intro a ha
    have X : x ∈ Subgroup.closure ({x,y} : Set Ch14E) := subset_closure (by simp)
    have Y : y ∈ Subgroup.closure ({x,y} : Set Ch14E) := subset_closure (by simp)
    rcases (ch14PairValues x y a).mp ha with rfl | rfl | rfl | rfl
    · exact one_mem _
    · exact X
    · exact Y
    · exact mul_mem X Y

private theorem ch14PairCard (x y : Ch14E) (hx : x ≠ 1) (hy : y ≠ 1) (hxy : x ≠ y) :
    Nat.card (Subgroup.closure ({x,y} : Set Ch14E)) = 4 := by
  rw [ch14PairClosure]
  let S : Finset Ch14E := {1,x,y,x*y}
  let e : (ch14PairHom x y).range ≃ S := Equiv.subtypeEquivRight
    (fun z => (ch14PairValues x y z).trans (by simp [S]))
  have xy1 : x*y ≠ 1 := by
    intro eq
    have self : y⁻¹=y := ((mul_eq_one_iff_eq_inv).mp ((by decide : ∀ t : Ch14E, t*t=1) y)).symm
    exact hxy ((mul_eq_one_iff_eq_inv.mp eq).trans self)
  have xyx : x*y ≠ x := fun eq => hy (mul_left_cancel (eq.trans (mul_one x).symm))
  have xyy : x*y ≠ y := fun eq => hx (mul_right_cancel (eq.trans (one_mul y).symm))
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe]
  dsimp only [S]
  rw [Finset.card_insert_of_notMem (by simp [hx.symm,hy.symm,xy1.symm]),
    Finset.card_insert_of_notMem (by simp [hxy,xyx.symm]),
    Finset.card_insert_of_notMem (by simpa using xyy.symm),Finset.card_singleton]

private theorem ch14ExtendsPairToBasis (x y z : Ch14E) (hx : x ≠ 1) (hy : y ≠ 1) (hxy : x ≠ y)
    (hz : z ∉ Subgroup.closure ({x,y} : Set Ch14E)) :
    Subgroup.closure ({x,y,z} : Set Ch14E) = ⊤ := by
  let P := Subgroup.closure ({x,y} : Set Ch14E)
  let Q := Subgroup.closure ({x,y,z} : Set Ch14E)
  have pl : P ≤ Q := closure_mono (by
    intro a ha
    have e : a=x ∨ a=y := by simpa using ha
    simpa using e.imp_right Or.inl)
  have strict : P < Q := lt_of_le_of_ne pl (fun eq => by
    have hq : z ∈ Q := subset_closure (by simp)
    exact hz (show z ∈ P from eq.symm ▸ hq))
  have count : 4 < Nat.card Q := (ch14PairCard x y hx hy hxy) ▸ Subgroup.card_lt_of_lt strict
  have div := Q.card_subgroup_dvd_card
  rw [ch14Card] at div
  have test : ∀ i : Fin 9, 4 < i.val → i.val ∣ 8 → i.val=8 := by decide
  exact Q.eq_top_of_card_eq ((test ⟨_,Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) div)⟩ count div).trans ch14Card.symm)

private theorem ch14OrderTwo (x : Ch14E) (hx : x ≠ 1) : orderOf x = 2 := by
  exact orderOf_eq_prime (p := 2) ((by decide : ∀ x : Ch14E, x^2=1) x) hx

private theorem ch14ChoosePair (H : Subgroup Ch14E) (hh : 2 < Nat.card H) :
    ∃ x ∈ H, ∃ y ∈ H, x ≠ 1 ∧ y ≠ 1 ∧ x ≠ y := by
  have hn : Nontrivial H := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  let := hn
  obtain ⟨u,hu⟩ := exists_ne (1 : H)
  let x := u.val
  have hx : x ≠ 1 := fun e => hu (Subtype.ext e)
  have incl : zpowers x ≤ H := zpowers_le.mpr u.property
  have card : Nat.card (zpowers x) = 2 := (Nat.card_zpowers x).trans (ch14OrderTwo x hx)
  have notSub : ¬ H ≤ zpowers x := by
    intro le
    have both : Nat.card H = Nat.card (zpowers x) := congrArg (fun T : Subgroup Ch14E => Nat.card T) (le_antisymm le incl)
    omega
  obtain ⟨y,hy,nin⟩ := not_le_iff_exists_mem_notMem.mp notSub
  exact ⟨x,u.property,y,hy,hx,fun e => nin (e.symm ▸ one_mem _),
    fun e => nin (e ▸ mem_zpowers _)⟩

private theorem ch14ChooseThird (x y : Ch14E) (hx : x ≠ 1) (hy : y ≠ 1) (hxy : x ≠ y) :
    ∃ z : Ch14E, Subgroup.closure ({x,y,z} : Set Ch14E) = ⊤ := by
  have card := ch14PairCard x y hx hy hxy
  have notTop : ¬ (⊤ : Subgroup Ch14E) ≤ Subgroup.closure ({x,y} : Set Ch14E) := by
    intro le
    rw [top_unique le,Subgroup.card_top,ch14Card] at card
    omega
  obtain ⟨z,_,hz⟩ := not_le_iff_exists_mem_notMem.mp notTop
  exact ⟨z,ch14ExtendsPairToBasis x y z hx hy hxy hz⟩

theorem characteristicExercise14EveryNonidentityStartsBasis (x : Ch14E) (hx : x ≠ 1) :
    ∃ y z : Ch14E, Subgroup.closure ({x,y,z} : Set Ch14E) = ⊤ := by
  have card : Nat.card (zpowers x) = 2 := (Nat.card_zpowers x).trans (ch14OrderTwo x hx)
  have notTop : ¬ (⊤ : Subgroup Ch14E) ≤ zpowers x := by
    intro le
    rw [top_unique le,Subgroup.card_top,ch14Card] at card
    omega
  obtain ⟨y,_,notY⟩ := not_le_iff_exists_mem_notMem.mp notTop
  have hy : y ≠ 1 := fun eq => notY (eq.symm ▸ one_mem _)
  have hxy : x ≠ y := fun eq => notY (eq ▸ mem_zpowers _)
  obtain ⟨z,gen⟩ := ch14ChooseThird x y hx hy hxy
  exact ⟨y,z,gen⟩

private theorem ch14OrderFourBasis (H : Subgroup Ch14E) (size : Nat.card H = 4) :
    ∃ x y z : Ch14E, H = Subgroup.closure ({x,y} : Set Ch14E) ∧ Subgroup.closure ({x,y,z} : Set Ch14E) = ⊤ := by
  obtain ⟨x,hx,y,hy,nonx,nony,diff⟩ := ch14ChoosePair H (by omega)
  have le : Subgroup.closure ({x,y} : Set Ch14E) ≤ H := by
    rw [closure_le]
    intro a ha
    rcases (show a=x ∨ a=y by simpa using ha) with rfl | rfl <;> assumption
  have eq := Subgroup.eq_of_le_of_card_ge le ((ch14PairCard x y nonx nony diff).trans size.symm).ge
  obtain ⟨z,gen⟩ := ch14ChooseThird x y nonx nony diff
  exact ⟨x,y,z,eq.symm,gen⟩

theorem characteristicExercise14TransitivityOfOrdersTwoAndFour (H : Subgroup Ch14E) :
    (Nat.card H=2 → ∃ f : MulAut Ch14E, (zpowers ch14A).map f.toMonoidHom=H) ∧
    (Nat.card H=4 → ∃ f : MulAut Ch14E, (Subgroup.closure ({ch14A,ch14B} : Set Ch14E)).map f.toMonoidHom=H) := by
  constructor
  · intro size
    let : Nontrivial H := Finite.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨x,hx⟩ := exists_ne (1 : H)
    have hne : (x : Ch14E) ≠ 1 := fun e => hx (Subtype.ext e)
    have card := (Nat.card_zpowers (x : Ch14E)).trans (ch14OrderTwo _ hne)
    have Hx := Subgroup.eq_of_le_of_card_ge (zpowers_le.mpr x.property) (card.trans size.symm).ge
    obtain ⟨y,z,gen⟩ := characteristicExercise14EveryNonidentityStartsBasis _ hne
    let f := ch14BasisAut x y z gen
    refine ⟨f,?_⟩
    rw [f.toMonoidHom.map_zpowers]
    change zpowers (f ch14A) = H
    rw [show f ch14A=(x : Ch14E) from ch14EvalA _ _ _,Hx]
  · intro size
    obtain ⟨x,y,z,Hxy,gen⟩ := ch14OrderFourBasis H size
    let f := ch14BasisAut x y z gen
    refine ⟨f,?_⟩
    rw [MonoidHom.map_closure,Set.image_insert_eq,Set.image_singleton]
    change Subgroup.closure ({f ch14A,f ch14B} : Set Ch14E) = H
    rw [show f ch14A=x from ch14EvalA _ _ _,show f ch14B=y from ch14EvalB _ _ _,← Hxy]

private theorem ch14OrbitBack (H K : Subgroup Ch14E) (h : H.Characteristic)
    (f : MulAut Ch14E) (e : K.map f.toMonoidHom=H) : H=K := by
  have lhs := characteristic_iff_map_eq.mp h f.symm
  have comp : f.symm.toMonoidHom.comp f.toMonoidHom = MonoidHom.id Ch14E := by
    apply MonoidHom.ext
    intro x
    exact f.symm_apply_apply x
  have he := congrArg (fun U : Subgroup Ch14E => U.map f.symm.toMonoidHom) e
  rw [Subgroup.map_map,comp,Subgroup.map_id,lhs] at he
  exact he.symm

theorem characteristicExercise14ElementaryEightOnlyExtremes (H : Subgroup Ch14E)
    (char : H.Characteristic) : H = ⊥ ∨ H = ⊤ := by
  have div := H.card_subgroup_dvd_card
  rw [ch14Card] at div
  have opt : ∀ i : Fin 9, i.val ∣ 8 → i.val=1 ∨ i.val=2 ∨ i.val=4 ∨ i.val=8 := by decide
  have choices : Nat.card H=1 ∨ Nat.card H=2 ∨ Nat.card H=4 ∨ Nat.card H=8 :=
    opt ⟨_,Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) div)⟩ div
  have preserved := characteristic_iff_map_eq.mp char
  let swap : MulAut Ch14E :=
    { toFun := fun x => (x.2.1,x.1,x.2.2)
      invFun := fun x => (x.2.1,x.1,x.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }
  let swapLast : MulAut Ch14E :=
    { toFun := fun x => (x.1,x.2.2,x.2.1)
      invFun := fun x => (x.1,x.2.2,x.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }
  rcases choices with one | two | four | eight
  · exact Or.inl (Subgroup.card_eq_one.mp one)
  · obtain ⟨f,hf⟩ := (characteristicExercise14TransitivityOfOrdersTwoAndFour H).1 two
    have Aeq : H = zpowers ch14A := ch14OrbitBack H _ char f hf
    have moved := preserved swap
    rw [Aeq,swap.toMonoidHom.map_zpowers] at moved
    have no : ch14B ∉ zpowers ch14A := by
      intro hx
      obtain ⟨k,eq⟩ := mem_zpowers_iff.mp hx
      have value := congrArg (fun x : Ch14E => x.2.1) eq
      have one : (ch14A^k).2.1 = 1 := by change (1 : Ch14Bit)^k=1; simp
      exact (by decide : ch14Bit ≠ 1) (value.symm.trans one)
    exact (no (moved ▸ mem_zpowers _)).elim
  · obtain ⟨f,hf⟩ := (characteristicExercise14TransitivityOfOrdersTwoAndFour H).2 four
    have Aeq : H = Subgroup.closure ({ch14A,ch14B} : Set Ch14E) := ch14OrbitBack H _ char f hf
    have hb : ch14B ∈ H := Aeq.symm ▸ subset_closure (by simp)
    have moved := (characteristic_iff_map_le.mp char) swapLast ⟨ch14B,hb,rfl⟩
    have no : ch14C ∉ Subgroup.closure ({ch14A,ch14B} : Set Ch14E) := by
      rw [ch14PairClosure]
      exact fun yes => (by decide : ¬ (ch14C=1 ∨ ch14C=ch14A ∨ ch14C=ch14B ∨ ch14C=ch14A*ch14B))
        ((ch14PairValues ch14A ch14B ch14C).mp yes)
    exact (no (Aeq ▸ moved)).elim
  · exact Or.inr (H.eq_top_of_card_eq (eight.trans ch14Card.symm))

end ExerciseElementaryAbelianEight

end

section

open Subgroup

theorem characteristicExercise14CyclicSubgroupsArePowerRoots {G : Type*} [Group G] [Finite G] [IsCyclic G]
    (H : Subgroup G) (x : G) : x ∈ H ↔ x^(Nat.card H) = 1 := by
  constructor
  · intro hx
    exact orderOf_dvd_iff_pow_eq_one.mp (H.orderOf_dvd_natCard hx)
  · intro hx
    have le : zpowers x ≤ H := IsCyclic.subgroup_le_iff_card_dvd.mpr (by
      rw [Nat.card_zpowers]
      exact orderOf_dvd_iff_pow_eq_one.mpr hx)
    exact le (mem_zpowers x)

theorem characteristicExercise14AllCyclicSubgroupsFullyInvariant
    {G : Type*} [Group G] [Finite G] [IsCyclic G] (H : Subgroup G) : fullyInvariantByInclusion H := by
  intro f _
  rintro ⟨x,hx,rfl⟩
  apply (characteristicExercise14CyclicSubgroupsArePowerRoots H _).mpr
  rw [← map_pow,(characteristicExercise14CyclicSubgroupsArePowerRoots H x).mp hx,map_one]

private theorem ch14FullTransferred {G J : Type*} [Group G] [Group J] (e : G ≃* J)
    (given : ∀ K : Subgroup J, K.Characteristic → fullyInvariantByInclusion K)
    (H : Subgroup G) (char : H.Characteristic) : fullyInvariantByInclusion H := by
  let K := H.map e.toMonoidHom
  have hc : K.Characteristic := by
    apply characteristic_iff_le_comap.mpr
    intro f _ hy
    obtain ⟨x,hx,rfl⟩ := hy
    let a := (e.trans f).trans e.symm
    have h := (characteristic_iff_le_comap.mp char) a hx
    exact ⟨a x,h,by
      change e (e.symm (f (e x))) = f (e x)
      rw [e.apply_symm_apply]⟩
  intro f y hy
  obtain ⟨x,hx,rfl⟩ := hy
  let psi := e.toMonoidHom.comp (f.comp e.symm.toMonoidHom)
  have ex : e x ∈ K := ⟨x,hx,rfl⟩
  have em : psi (e x) ∈ K := given K hc psi ⟨e x,ex,rfl⟩
  obtain ⟨y,hy,eq⟩ := em
  have ee : e y = e (f (e.symm (e x))) := eq
  rw [e.symm_apply_apply] at ee
  exact e.injective ee ▸ hy

private theorem ch14KleinFourUnlessCyclic {G : Type*} [Group G] [Finite G]
    (four : Nat.card G = 4) (nocyc : ¬ IsCyclic G) : IsKleinFour G := by
  have sq (x : G) : orderOf x ∣ 2 := by
    have d := orderOf_dvd_natCard x
    rw [four] at d
    have obs : ∀ i : Fin 5, i.val ∣ 4 → i.val ∣ 2 ∨ i.val=4 := by decide
    rcases obs ⟨_,Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) d)⟩ d with yes | gen
    · exact yes
    · exact (nocyc (isCyclic_iff_exists_orderOf_eq_natCard.mpr ⟨x,gen.trans four.symm⟩)).elim
  have exp := Monoid.exponent_dvd.mpr sq
  have nonOne : Monoid.exponent G ≠ 1 := by
    intro one
    have : Subsingleton G := ⟨fun x y =>
      have hx : x = 1 := by simpa [one] using Monoid.pow_exponent_eq_one x
      have hy : y = 1 := by simpa [one] using Monoid.pow_exponent_eq_one y
      hx.trans hy.symm⟩
    exact (by decide : (4 : ℕ) ≠ 1) (four.symm.trans Nat.card_unique)
  exact ⟨four,((Nat.dvd_prime Nat.prime_two).mp exp).resolve_left nonOne⟩

private theorem ch14FullyInvariantV4 (H : Subgroup ChV4) (c : H.Characteristic) :
    fullyInvariantByInclusion H :=
  chFullBothExtremes ((chV4Characteristic H).mp c)

theorem characteristicExercise14NoSmallerCharacteristicCounterexample {G : Type*} [Group G] [Finite G]
    (size : Nat.card G < 8) (H : Subgroup G) (c : H.Characteristic) :
    fullyInvariantByInclusion H := by
  have pos := Nat.card_pos (α := G)
  have cases : Nat.card G=1 ∨ Nat.card G=2 ∨ Nat.card G=3 ∨ Nat.card G=4 ∨
      Nat.card G=5 ∨ Nat.card G=6 ∨ Nat.card G=7 := by omega
  have prime (p : ℕ) (hp : p.Prime) (card : Nat.card G = p) : fullyInvariantByInclusion H := by
    let : Fact p.Prime := ⟨hp⟩
    let : IsCyclic G := isCyclic_of_prime_card card
    exact characteristicExercise14AllCyclicSubgroupsFullyInvariant H
  rcases cases with one | two | three | four | five | six | seven
  · let : Subsingleton G := (Nat.card_eq_one_iff_unique.mp one).1
    let : IsCyclic G := isCyclic_of_subsingleton
    exact characteristicExercise14AllCyclicSubgroupsFullyInvariant H
  · exact prime 2 (by decide) two
  · exact prime 3 (by decide) three
  · by_cases cyc : IsCyclic G
    · let := cyc
      exact characteristicExercise14AllCyclicSubgroupsFullyInvariant H
    · let : IsKleinFour G := ch14KleinFourUnlessCyclic four cyc
      obtain ⟨e⟩ := IsKleinFour.nonempty_mulEquiv (G₁ := G) (G₂ := ChV4)
      exact ch14FullTransferred e ch14FullyInvariantV4 H c
  · exact prime 5 (by decide) five
  · let : H.Characteristic := c
    let : H.Normal := inferInstance
    have div := H.card_subgroup_dvd_card
    rw [six] at div
    have test : ∀ i : Fin 7, i.val ∣ 6 → i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=6 := by decide
    have opts : Nat.card H=1 ∨ Nat.card H=2 ∨ Nat.card H=3 ∨ Nat.card H=6 :=
      test ⟨_,Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) div)⟩ div
    rcases opts with hb | ht | hr | htop
    · exact chFullBothExtremes (Or.inl (Subgroup.card_eq_one.mp hb))
    · apply normalHallFullyInvariantByPowerCriterion H
      rw [Subgroup.index_eq_card_div,ht,six]
      decide
    · apply normalHallFullyInvariantByPowerCriterion H
      rw [Subgroup.index_eq_card_div,hr,six]
      decide
    · exact chFullBothExtremes (Or.inr (H.eq_top_of_card_eq (htop.trans six.symm)))
  · exact prime 7 (by decide) seven

end

section

open AddSubgroup
open Arche.Lessons.Homomorphisms.AutOfCyclic

section FiniteAbelianShear

private def lowerPrimePowerIntoHigher (p a b : ℕ) (inc : b ≤ a) : ZMod (p^b) →+ ZMod (p^a) :=
  ZMod.lift (p^b) ⟨zmultiplesHom _ ((p^(a-b) : ℕ) : ZMod (p^a)),by
    change ((p^b : ℕ) : ℤ) • ((p^(a-b) : ℕ) : ZMod (p^a)) = 0
    rw [zsmul_eq_mul,Int.cast_natCast,← Nat.cast_mul,← pow_add,Nat.add_sub_of_le inc,ZMod.natCast_self]⟩

private theorem lowerPrimePowerIntoHigherOnOne (p a b : ℕ) (inc : b ≤ a) :
    lowerPrimePowerIntoHigher p a b inc 1 = ((p^(a-b) : ℕ) : ZMod (p^a)) := by
  rw [← Int.cast_one (R := ZMod (p^b))]
  rw [lowerPrimePowerIntoHigher,ZMod.lift_coe,zmultiplesHom_apply,one_zsmul]

private theorem lowerPrimePowerIntoHigherNonzeroOnOne (p a b : ℕ) (prime : p.Prime)
    (pos : 1 ≤ b) (inc : b ≤ a) : lowerPrimePowerIntoHigher p a b inc 1 ≠ 0 := by
  rw [lowerPrimePowerIntoHigherOnOne,Ne,ZMod.natCast_eq_zero_iff,Nat.pow_dvd_pow_iff_le_right prime.one_lt]
  omega

variable {ι : Type*} [DecidableEq ι] {M : ι → Type*} [∀ i, AddCommGroup (M i)]

private def addFromAnotherCoordinate (i j : ι) (different : i ≠ j) (h : M j →+ M i) :
    AddAut (∀ k, M k) where
  toFun x := x + Pi.single i (h (x j))
  invFun x := x - Pi.single i (h (x j))
  left_inv x := by
    have unchanged : (x + Pi.single i (h (x j))) j = x j := by
      change x j + Pi.single i (h (x j)) j = _
      rw [Pi.single_eq_of_ne different.symm,add_zero]
    change x + Pi.single i (h (x j)) - Pi.single i (h ((x + Pi.single i (h (x j))) j)) = x
    rw [unchanged,add_sub_cancel_right]
  right_inv x := by
    have unchanged : (x - Pi.single i (h (x j))) j = x j := by
      change x j - Pi.single i (h (x j)) j = _
      rw [Pi.single_eq_of_ne different.symm,sub_zero]
    change x - Pi.single i (h (x j)) + Pi.single i (h ((x - Pi.single i (h (x j))) j)) = x
    rw [unchanged,sub_add_cancel]
  map_add' x y := by
    change x+y+Pi.single i (h (x j + y j)) =
      (x+Pi.single i (h (x j))) + (y+Pi.single i (h (y j)))
    rw [map_add,Pi.single_add]
    ac_rfl

private theorem shearMovesSecondCyclicFactor (i j : ι) (ne : i ≠ j) (h : M j →+ M i)
    (v : M j) (nonzero : h v ≠ 0) :
    let x := Pi.single j v
    x ∈ zmultiples x ∧ addFromAnotherCoordinate i j ne h x ∉ zmultiples x := by
  intro x
  refine ⟨mem_zmultiples x,?_⟩
  intro moves
  obtain ⟨k,same⟩ := mem_zmultiples_iff.mp moves
  have coord := congrFun same i
  have vAtI : x i = 0 := Pi.single_eq_of_ne ne v
  have vAtJ : x j = v := Pi.single_eq_same j v
  change k • x i = x i + Pi.single i (h (x j)) i at coord
  rw [vAtI,vAtJ,Pi.single_eq_same,zsmul_zero,zero_add] at coord
  exact nonzero coord.symm

private theorem distinctCoprimePrimePowerFactors {ι : Type*} (p a : ι → ℕ)
    (prime : ∀ i, (p i).Prime)
    (none : ∀ i j, i ≠ j → p i = p j → ¬ (1 ≤ a i ∧ 1 ≤ a j)) :
    Pairwise fun i j => (p i ^ a i).Coprime (p j ^ a j) := by
  intro i j different
  by_cases same : p i = p j
  · have zeros : a i = 0 ∨ a j = 0 := by
      by_contra no
      exact none i j different same ⟨by omega,by omega⟩
    rcases zeros with eq|eq
    · rw [eq,pow_zero]; exact Nat.coprime_one_left _
    · rw [eq,pow_zero]; exact Nat.coprime_one_right _
  · exact ((Nat.coprime_primes (prime i) (prime j)).mpr same).pow _ _

-- x.grp.homs.characteristic-subgroups.16, the written shear moving the smaller factor.
theorem finiteAbelianWithEverySubgroupCharacteristicIsCyclic
    (A : Type) [AddCommGroup A] [Finite A]
    (all : ∀ (H : AddSubgroup A) (f : AddAut A) (x : A), x ∈ H → f x ∈ H) : IsAddCyclic A := by
  classical
  obtain ⟨I,finite,p,prime,a,⟨d⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite A
  let e := d.trans (DirectSum.addEquivProd fun i => ZMod (p i ^ a i))
  have noPair (i j : I) (ne : i ≠ j) (same : p i = p j) (pos : 1 ≤ a j) (inc : a j ≤ a i) :
      False := by
    have moveMap : ∃ f : ZMod (p j ^ a j) →+ ZMod (p i ^ a i), f 1 ≠ 0 := by
      rw [← same]
      exact ⟨lowerPrimePowerIntoHigher (p i) (a i) (a j) inc,
        lowerPrimePowerIntoHigherNonzeroOnOne (p i) (a i) (a j) (prime i) pos inc⟩
    obtain ⟨h,hh⟩ := moveMap
    let x : ∀ i, ZMod (p i ^ a i) := Pi.single j 1
    let M : AddSubgroup (∀ i, ZMod (p i ^ a i)) := zmultiples x
    let f := addFromAnotherCoordinate (M := fun i => ZMod (p i ^ a i)) i j ne h
    let K := M.comap e.toAddMonoidHom
    let lifted := (e.trans f).trans e.symm
    have xIn : e.symm x ∈ K := by
      change e (e.symm x) ∈ M
      rw [e.apply_symm_apply]
      exact mem_zmultiples x
    have fIn := all K lifted (e.symm x) xIn
    change e (e.symm (f (e (e.symm x)))) ∈ M at fIn
    rw [e.apply_symm_apply,e.apply_symm_apply] at fIn
    exact (shearMovesSecondCyclicFactor (M := fun i => ZMod (p i ^ a i)) i j ne h 1 hh).2 fIn
  have pairwise := distinctCoprimePrimePowerFactors p a prime fun i j ne same both => by
    by_cases h : a j ≤ a i
    · exact noPair i j ne same both.2 h
    · exact noPair j i ne.symm same.symm both.1 (by omega)
  let : ∀ i : I, NeZero (p i ^ a i) := fun i => ⟨pow_ne_zero _ (prime i).ne_zero⟩
  let crt := (residuesCRTByCounting (fun i => p i ^ a i) pairwise).toAddEquiv
  let combined := crt.trans e.symm
  exact isAddCyclic_of_surjective combined combined.surjective

end FiniteAbelianShear

end

section

open AddSubgroup

section PruferCounterexample

private abbrev RationalCircle := AddCircle (1 : ℚ)

private def prueferPrimarySubgroup (p : ℕ) : AddSubgroup RationalCircle where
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

abbrev characteristicPruferGroup (p : ℕ) := prueferPrimarySubgroup p

private theorem prueferOrderIsPrimePower (p : ℕ) (prime : p.Prime) (x : characteristicPruferGroup p) :
    ∃ j : ℕ, addOrderOf x = p^j := by
  obtain ⟨j,hj⟩ := x.property
  have kills : (p^j) • x = 0 := Subtype.ext hj
  obtain ⟨k,_,eq⟩ := (Nat.dvd_prime_pow prime).mp (addOrderOf_dvd_iff_nsmul_eq_zero.mpr kills)
  exact ⟨k,eq⟩

private abbrev prueferLevel (p k : ℕ) : AddSubgroup (characteristicPruferGroup p) :=
  (nsmulAddMonoidHom (α := characteristicPruferGroup p) (p^k)).ker

private theorem prueferLevelGeneratorOrderRaw (p : ℕ) (prime : p.Prime) (k : ℕ) :
    addOrderOf (((1 : ℚ) / ((p^k : ℕ) : ℚ)) : RationalCircle) = p^k := by
  let : Fact (0 < (1 : ℚ)) := ⟨by decide⟩
  exact AddCircle.addOrderOf_period_div (p := (1 : ℚ)) (n := p^k) (pow_pos prime.pos _)

private def prueferLevelGenerator (p : ℕ) (prime : p.Prime) (k : ℕ) : characteristicPruferGroup p :=
  ⟨(((1 : ℚ) / ((p^k : ℕ) : ℚ)) : RationalCircle),
    ⟨k, (addOrderOf_dvd_iff_nsmul_eq_zero).mp ((prueferLevelGeneratorOrderRaw p prime k).dvd)⟩⟩

private theorem prueferLevelGeneratorOrder (p : ℕ) (prime : p.Prime) (k : ℕ) :
    addOrderOf (prueferLevelGenerator p prime k) = p^k := by
  have same := addOrderOf_injective (prueferPrimarySubgroup p).subtype Subtype.val_injective
    (prueferLevelGenerator p prime k)
  exact same.symm.trans (prueferLevelGeneratorOrderRaw p prime k)

private theorem zmultiplesContainedInPrueferLevel (p k : ℕ) (x : characteristicPruferGroup p)
    (hx : x ∈ prueferLevel p k) : zmultiples x ≤ prueferLevel p k := by
  intro y yIn
  obtain ⟨n,rfl⟩ := mem_zmultiples_iff.mp yIn
  exact (prueferLevel p k).zsmul_mem hx n

private theorem prueferLevelGeneratedByPeriodDiv (p : ℕ) (prime : p.Prime) (k : ℕ) :
    prueferLevel p k = zmultiples (prueferLevelGenerator p prime k) := by
  let : Fact (0 < (1 : ℚ)) := ⟨by decide⟩
  apply le_antisymm
  · intro x hx
    have raw : (p^k) • x.val = 0 :=
      congrArg (fun y : characteristicPruferGroup p => y.val) hx
    obtain ⟨m,_,e⟩ := (AddCircle.nsmul_eq_zero_iff (p := (1 : ℚ)) (pow_pos prime.pos k)).mp raw
    apply mem_zmultiples_iff.mpr
    refine ⟨m,Subtype.ext ?_⟩
    change (m : ℤ) • ((((1 : ℚ)/(p^k : ℕ)) : ℚ) : RationalCircle) = x.val
    rw [← AddCircle.coe_zsmul]
    rw [mul_one] at e
    simpa only [zsmul_eq_mul,Int.cast_natCast,div_eq_mul_inv,one_mul] using e
  · apply zmultiplesContainedInPrueferLevel
    change (p^k) • prueferLevelGenerator p prime k = 0
    exact (prueferLevelGeneratorOrder p prime k) ▸ addOrderOf_nsmul_eq_zero _

private theorem prueferLevelCard (p : ℕ) (prime : p.Prime) (k : ℕ) :
    Nat.card (prueferLevel p k) = p^k := by
  rw [prueferLevelGeneratedByPeriodDiv p prime,Nat.card_zmultiples,prueferLevelGeneratorOrder]

private theorem prueferElementGeneratesItsLevel (p : ℕ) (prime : p.Prime) (k : ℕ)
    (x : characteristicPruferGroup p) (hx : addOrderOf x = p^k) :
    zmultiples x = prueferLevel p k := by
  have inc : zmultiples x ≤ prueferLevel p k := zmultiplesContainedInPrueferLevel p k x
    (show (p^k) • x = 0 from hx ▸ addOrderOf_nsmul_eq_zero x)
  have size : Nat.card (zmultiples x) = Nat.card (prueferLevel p k) := by
    rw [Nat.card_zmultiples,hx,prueferLevelCard p prime]
  let : Finite (prueferLevel p k) :=
    Nat.finite_of_card_ne_zero (by rw [prueferLevelCard p prime]; exact pow_ne_zero _ prime.ne_zero)
  have onto := ((Nat.bijective_iff_injective_and_card (AddSubgroup.inclusion inc)).mpr
    ⟨AddSubgroup.inclusion_injective inc,size⟩).surjective
  apply le_antisymm inc
  intro y hy
  obtain ⟨z,e⟩ := onto ⟨y,hy⟩
  have value : z.val = y := congrArg (fun w : prueferLevel p k => w.val) e
  exact value ▸ z.property

private theorem prueferLevelMonotone (p : ℕ) {j k : ℕ} (inc : j ≤ k) :
    prueferLevel p j ≤ prueferLevel p k := by
  intro x xj
  change (p^j) • x = 0 at xj
  change (p^k) • x = 0
  rw [← Nat.sub_add_cancel inc,pow_add,mul_smul,xj,smul_zero]

theorem characteristicPruferProperSubgroupsAreLevels (p : ℕ) (prime : p.Prime)
    (H : AddSubgroup (characteristicPruferGroup p)) (proper : H ≠ ⊤) :
    ∃ k, H = prueferLevel p k := by
  classical
  have notall : ¬ ∀ x : characteristicPruferGroup p, x ∈ H := fun all =>
    proper (top_unique fun x _ => all x)
  push Not at notall
  obtain ⟨y,hy⟩ := notall
  obtain ⟨b,hb⟩ := prueferOrderIsPrimePower p prime y
  let P (k : ℕ) := ∃ x ∈ H, addOrderOf x = p^k
  have bound (j : ℕ) (w : P j) : j ≤ b := by
    obtain ⟨z,hz,horder⟩ := w
    by_contra ht
    have bLeJ : b ≤ j := by omega
    have yLevel : y ∈ prueferLevel p b := show (p^b) • y = 0 from hb ▸ addOrderOf_nsmul_eq_zero y
    have gen : prueferLevel p j ≤ H := by
      rw [← prueferElementGeneratesItsLevel p prime j z horder]
      exact AddSubgroup.zmultiples_le.mpr hz
    exact hy (gen (prueferLevelMonotone p bLeJ yLevel))
  have pZero : P 0 := ⟨0,H.zero_mem,by simp⟩
  let k := Nat.findGreatest P b
  obtain ⟨w,hw,horder⟩ := Nat.findGreatest_spec (P := P) (n := b) (Nat.zero_le b) pZero
  have upper : prueferLevel p k ≤ H := by
    rw [← prueferElementGeneratesItsLevel p prime k w horder]
    exact AddSubgroup.zmultiples_le.mpr hw
  refine ⟨k,le_antisymm ?_ upper⟩
  intro x hx
  obtain ⟨j,hj⟩ := prueferOrderIsPrimePower p prime x
  have Pj : P j := ⟨x,hx,hj⟩
  have le : j ≤ k := Nat.le_findGreatest (bound j Pj) Pj
  exact prueferLevelMonotone p le (show (p^j) • x = 0 from hj ▸ addOrderOf_nsmul_eq_zero x)

theorem characteristicPruferOneProperSubgroupPerPrimePower (p : ℕ) (prime : p.Prime) (k : ℕ) :
    ∃! H : AddSubgroup (characteristicPruferGroup p), H ≠ ⊤ ∧ Nat.card H = p^k := by
  refine ⟨prueferLevel p k,⟨?_,prueferLevelCard p prime k⟩,?_⟩
  · intro isTop
    let x := prueferLevelGenerator p prime (k+1)
    have mem : x ∈ prueferLevel p k := isTop.symm ▸ AddSubgroup.mem_top x
    have div := addOrderOf_dvd_iff_nsmul_eq_zero.mpr
      (show (p^k) • x = 0 from mem)
    have impossible := (Nat.pow_dvd_pow_iff_le_right prime.one_lt).mp
      (show p^(k+1) ∣ p^k from prueferLevelGeneratorOrder p prime (k+1) ▸ div)
    omega
  · intro H hh
    obtain ⟨j,rfl⟩ := characteristicPruferProperSubgroupsAreLevels p prime H hh.1
    have eq := (prueferLevelCard p prime j).symm.trans hh.2
    have jk := (Nat.pow_right_injective prime.one_lt) eq
    rw [jk]

theorem characteristicPruferCounterexample (p : ℕ) (prime : p.Prime) :
    ¬ IsAddCyclic (characteristicPruferGroup p) ∧
    ∀ (H : AddSubgroup (characteristicPruferGroup p)) (f : AddAut (characteristicPruferGroup p))
      (x : characteristicPruferGroup p), x ∈ H → f x ∈ H := by
  constructor
  · intro cyclic
    obtain ⟨x,gen⟩ := isAddCyclic_iff_exists_zmultiples_eq_top.mp cyclic
    obtain ⟨k,hk⟩ := prueferOrderIsPrimePower p prime x
    have impossible := (characteristicPruferOneProperSubgroupPerPrimePower p prime k).exists
    obtain ⟨H,proper,size⟩ := impossible
    have h := characteristicPruferProperSubgroupsAreLevels p prime H proper
    obtain ⟨j,eq⟩ := h
    have jEq : j = k := (Nat.pow_right_injective prime.one_lt)
      ((prueferLevelCard p prime j).symm.trans (eq ▸ size))
    apply proper
    rw [eq,jEq,← prueferElementGeneratesItsLevel p prime k x hk,gen]
  · intro H f x hx
    by_cases proper : H = ⊤
    · exact proper.symm ▸ AddSubgroup.mem_top (f x)
    · obtain ⟨k,rfl⟩ := characteristicPruferProperSubgroupsAreLevels p prime H proper
      change (p^k) • x = 0 at hx
      change (p^k) • (f x) = 0
      rw [← map_nsmul,hx,map_zero]

end PruferCounterexample

end

end Arche.Lessons.Homomorphisms.CharacteristicSubgroups
