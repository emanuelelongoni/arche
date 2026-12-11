import Mathlib
import Arche.Lessons.Cosets.DedekindLaw
import Arche.Lessons.Cosets.SubgroupProducts
import Arche.Lessons.Foundations.MixedSheet
import Arche.Lessons.Homomorphisms.Automorphisms
import Arche.Lessons.Homomorphisms.CharacteristicSubgroups
import Arche.Lessons.Homomorphisms.SecondIsomorphism
import Arche.Lessons.Homomorphisms.SimpleGroups
import Arche.Lessons.Products.ChineseRemainder
import Arche.Lessons.Products.InternalDirectProduct
import Arche.Lessons.Products.SemidirectProducts

open scoped Pointwise MatrixGroups

namespace Arche.Lessons.Products.InternalSemidirectProducts

section

section Recognition

open SemidirectProducts

variable {G : Type*} [Group G] (N H : Subgroup G)

def internalFactorises : Prop := ∀ g : G, ∃ n : N, ∃ h : H, (n : G) * (h : G) = g

def internalConjugationAt [N.Normal] (h : H) : MulAut N where
  toFun n := ⟨(h : G) * (n : G) * (h : G)⁻¹, ‹N.Normal›.conj_mem _ n.property h⟩
  invFun n := ⟨(h : G)⁻¹ * (n : G) * (h : G), by
    simpa only [inv_inv] using ‹N.Normal›.conj_mem _ n.property ((h : G)⁻¹)⟩
  left_inv n := Subtype.ext (by simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one])
  right_inv n := Subtype.ext (by simp only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one])
  map_mul' n m := Subtype.ext (by
    change (h : G) * ((n : G)*(m : G)) * (h : G)⁻¹ =
      ((h : G)*(n : G)*(h : G)⁻¹) * ((h : G)*(m : G)*(h : G)⁻¹)
    simp only [mul_assoc, inv_mul_cancel_left])

def internalConjugationAction [N.Normal] : H →* MulAut N where
  toFun := internalConjugationAt N H
  map_one' := by
    ext n
    change (1 : G)*(n : G)*1⁻¹ = n
    simp
  map_mul' h k := by
    ext n
    change ((h : G)*(k : G)) * (n : G) * ((h : G)*(k : G))⁻¹ =
      (h : G) * ((k : G)*(n : G)*(k : G)⁻¹) * (h : G)⁻¹
    rw [mul_inv_rev]
    simp only [mul_assoc]

theorem internalConjugationAction_apply [N.Normal] (h : H) (n : N) :
    (internalConjugationAction N H h n : G) = (h : G)*(n : G)*(h : G)⁻¹ := rfl

variable [N.Normal]

local notation "S" => N ⋊[internalConjugationAction N H] H

def internalSemidirectMultiply : S →* G where
  toFun x := (x.left : G)*(x.right : G)
  map_one' := one_mul 1
  map_mul' x y := by
    change (x.left : G) * ((x.right : G) * (y.left : G) * (x.right : G)⁻¹) *
      ((x.right : G) * (y.right : G)) =
      ((x.left : G) * (x.right : G)) * ((y.left : G) * (y.right : G))
    simp only [mul_assoc, inv_mul_cancel_left]

theorem internalSemidirectMultiplySurjects (factorises : internalFactorises N H) :
    Function.Surjective (internalSemidirectMultiply N H) := by
  intro g
  obtain ⟨n,h,eq⟩ := factorises g
  exact ⟨⟨n,h⟩,eq⟩

theorem internalSemidirectMultiplyTrivialKernel (meet : N ⊓ H = ⊥) :
    (internalSemidirectMultiply N H).ker = ⊥ := by
  apply bot_unique
  intro x hx
  have product : (x.left : G) * (x.right : G) = 1 := hx
  have same : (x.left : G) = (x.right : G)⁻¹ := eq_inv_of_mul_eq_one_left product
  have both : (x.left : G) ∈ N ⊓ H := ⟨x.left.property, same ▸ H.inv_mem x.right.property⟩
  rw [meet, Subgroup.mem_bot] at both
  have hOne : (x.right : G) = 1 := by rw [both, one_mul] at product; exact product
  exact Subgroup.mem_bot.mpr (SemidirectProduct.ext (Subtype.ext both) (Subtype.ext hOne))

noncomputable def internalSemidirectByMoving (factorises : internalFactorises N H)
    (meet : N ⊓ H = ⊥) : S ≃* G :=
  MulEquiv.ofBijective (internalSemidirectMultiply N H)
    ⟨(MonoidHom.ker_eq_bot_iff _).mp (internalSemidirectMultiplyTrivialKernel N H meet),
      internalSemidirectMultiplySurjects N H factorises⟩

theorem internalSemidirectByMoving_apply (factorises : internalFactorises N H)
    (meet : N ⊓ H = ⊥) (n : N) (h : H) :
    internalSemidirectByMoving N H factorises meet ⟨n,h⟩ = (n : G)*(h : G) := rfl

/-- Proof B constructs the same multiplication map by the external universal property. -/
noncomputable def internalSemidirectByUniversality (factorises : internalFactorises N H)
    (meet : N ⊓ H = ⊥) : S ≃* G := by
  let φ := internalConjugationAction N H
  have compat : semidirectCompatible φ N.subtype H.subtype := fun _ _ => rfl
  let θ := semidirectMapFromFactors φ N.subtype H.subtype compat
  have identity : θ = internalSemidirectMultiply N H := rfl
  exact MulEquiv.ofBijective θ
    ⟨(MonoidHom.ker_eq_bot_iff _).mp (identity.symm ▸ internalSemidirectMultiplyTrivialKernel N H meet),
      identity.symm ▸ internalSemidirectMultiplySurjects N H factorises⟩

end Recognition

end

section

section Factorisation

open scoped Pointwise
open Arche.Lessons.Homomorphisms.SecondIsomorphism

variable {G : Type*} [Group G] (N H : Subgroup G)

def internalPairProduct (p : N × H) : G := (p.1 : G)*(p.2 : G)

theorem internalPairProductInjective (meet : N ⊓ H = ⊥) :
    Function.Injective (internalPairProduct N H) :=
  (InternalDirectProduct.uniqueRepresentationIffTrivialMeet N H).mpr meet

theorem internalFactorisationUnique (factorises : internalFactorises N H) (meet : N ⊓ H = ⊥)
    (g : G) : ∃! p : N × H, internalPairProduct N H p = g := by
  obtain ⟨n,h,eq⟩ := factorises g
  exact ⟨(n,h),eq,fun _ e => internalPairProductInjective N H meet (e.trans eq.symm)⟩

variable [N.Normal]

theorem internalSwappedFactorisation (factorises : internalFactorises N H) :
    internalFactorises H N := by
  intro g
  obtain ⟨n,h,eq⟩ := factorises g
  refine ⟨h,⟨(h : G)⁻¹*(n : G)*(h : G),?_⟩,?_⟩
  · simpa only [inv_inv] using ‹N.Normal›.conj_mem _ n.property ((h : G)⁻¹)
  · change (h : G)*((h : G)⁻¹*(n : G)*(h : G)) = g
    rw [← eq, ← mul_assoc, mul_inv_cancel_left]

theorem internalSwappedFactorisationUnique (factorises : internalFactorises N H)
    (meet : N ⊓ H = ⊥) (g : G) : ∃! p : H × N, internalPairProduct H N p = g :=
  internalFactorisationUnique H N (internalSwappedFactorisation N H factorises)
    ((inf_comm H N).trans meet) g

omit [N.Normal] in
theorem internalFactorJoinTop (factorises : internalFactorises N H) : H ⊔ N = ⊤ := by
  apply top_unique
  intro g _
  obtain ⟨n,h,rfl⟩ := factorises g
  exact (H ⊔ N).mul_mem (Subgroup.mem_sup_right n.property) (Subgroup.mem_sup_left h.property)

omit [N.Normal] in
theorem internalOverlapOfComplement (meet : N ⊓ H = ⊥) : N.subgroupOf H = ⊥ := by
  apply bot_unique
  intro h hm
  have both : (h : G) ∈ N ⊓ H := ⟨hm,h.property⟩
  rw [meet, Subgroup.mem_bot] at both
  exact Subgroup.mem_bot.mpr (Subtype.ext both)

private noncomputable def internalJoinIntoAmbientQuotient
    (factorises : internalFactorises N H) :
    ↥(H ⊔ N : Subgroup G) ⧸ N.subgroupOf (H ⊔ N) ≃* G ⧸ N := by
  let L := H ⊔ N
  let f : L →* G ⧸ N := restrictedProjection L N
  have onto : Function.Surjective f := by
    intro q
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective N q
    exact ⟨⟨g,by rw [show L = ⊤ from internalFactorJoinTop N H factorises]; exact Subgroup.mem_top g⟩,rfl⟩
  exact (QuotientGroup.quotientMulEquivOfEq (restrictedProjectionKernel L N).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective f onto)

/-- Proof A slides the complement across the second-isomorphism diamond. -/
noncomputable def internalComplementBySecondIso (factorises : internalFactorises N H)
    (meet : N ⊓ H = ⊥) : H ≃* G ⧸ N :=
  QuotientGroup.quotientBot.symm.trans
    ((QuotientGroup.quotientMulEquivOfEq (internalOverlapOfComplement N H meet).symm).trans
     ((secondIsoByRestriction H N).trans (internalJoinIntoAmbientQuotient N H factorises)))

theorem internalComplementBySecondIso_apply (factorises : internalFactorises N H)
    (meet : N ⊓ H = ⊥) (h : H) :
    internalComplementBySecondIso N H factorises meet h =
      QuotientGroup.mk' N (h : G) := by
  change internalJoinIntoAmbientQuotient N H factorises (secondIsoByRestriction H N h) = _
  rw [secondIsoByRestriction_apply]
  rfl

theorem internalUniqueCosetRepresentative (factorises : internalFactorises N H)
    (meet : N ⊓ H = ⊥) (q : G ⧸ N) : ∃! h : H, QuotientGroup.mk' N (h : G) = q := by
  simpa only [internalComplementBySecondIso_apply] using
    (internalComplementBySecondIso N H factorises meet).bijective.existsUnique q

noncomputable def internalProjectionBySecondIso (factorises : internalFactorises N H)
    (meet : N ⊓ H = ⊥) : G →* H :=
  (internalComplementBySecondIso N H factorises meet).symm.toMonoidHom.comp (QuotientGroup.mk' N)

theorem internalProjectionBySecondIso_apply (factorises : internalFactorises N H)
    (meet : N ⊓ H = ⊥) (n : N) (h : H) :
    internalProjectionBySecondIso N H factorises meet ((n : G)*(h : G)) = h := by
  change (internalComplementBySecondIso N H factorises meet).symm
    (QuotientGroup.mk' N ((n : G)*(h : G))) = h
  have nTriv : QuotientGroup.mk' N (n : G) = 1 := (QuotientGroup.eq_one_iff _).mpr n.property
  rw [map_mul, nTriv, one_mul,
      ← internalComplementBySecondIso_apply N H factorises meet]
  exact MulEquiv.symm_apply_apply _ h

noncomputable def internalChosenPair (factorises : internalFactorises N H)
    (meet : N ⊓ H = ⊥) : G ≃ N × H :=
  (Equiv.ofBijective (internalPairProduct N H)
    ⟨internalPairProductInjective N H meet, fun g => by
      obtain ⟨n,h,eq⟩ := factorises g
      exact ⟨(n,h),eq⟩⟩).symm

omit [N.Normal] in
theorem internalChosenPair_ofProduct (factorises : internalFactorises N H)
    (meet : N ⊓ H = ⊥) (p : N × H) :
    internalChosenPair N H factorises meet (internalPairProduct N H p) = p :=
  Equiv.symm_apply_apply _ p

/-- Proof B defines the projection on the unique factors, checking multiplication by moving. -/
noncomputable def internalProjectionByFactorisation (factorises : internalFactorises N H)
    (meet : N ⊓ H = ⊥) : G →* H where
  toFun g := (internalChosenPair N H factorises meet g).2
  map_one' := by
    change (internalChosenPair N H factorises meet 1).2 = 1
    rw [← show internalPairProduct N H (1,1) = 1 from one_mul 1, internalChosenPair_ofProduct]
  map_mul' x y := by
    obtain ⟨n,h,rfl⟩ := factorises x
    obtain ⟨m,k,rfl⟩ := factorises y
    let l := n * internalConjugationAction N H h m
    have product : ((n : G)*(h : G)) * ((m : G)*(k : G)) =
        internalPairProduct N H (l,h*k) := by
      change ((n : G)*(h : G)) * ((m : G)*(k : G)) =
        (n : G) * ((h : G)*(m : G)*(h : G)⁻¹) * ((h : G)*(k : G))
      simp only [mul_assoc, inv_mul_cancel_left]
    change (internalChosenPair N H factorises meet _).2 =
      (internalChosenPair N H factorises meet (internalPairProduct N H (n,h))).2 *
      (internalChosenPair N H factorises meet (internalPairProduct N H (m,k))).2
    rw [product, internalChosenPair_ofProduct, internalChosenPair_ofProduct,
        internalChosenPair_ofProduct]

theorem internalProjectionByFactorisation_apply (factorises : internalFactorises N H)
    (meet : N ⊓ H = ⊥) (n : N) (h : H) :
    internalProjectionByFactorisation N H factorises meet ((n : G)*(h : G)) = h :=
  congrArg Prod.snd (internalChosenPair_ofProduct N H factorises meet (n,h))

theorem internalProjectionByFactorisation_onto (factorises : internalFactorises N H)
    (meet : N ⊓ H = ⊥) : Function.Surjective (internalProjectionByFactorisation N H factorises meet) := by
  intro h
  refine ⟨h,?_⟩
  simpa only [Subgroup.coe_one, one_mul] using internalProjectionByFactorisation_apply N H factorises meet 1 h

theorem internalProjectionByFactorisation_kernel (factorises : internalFactorises N H)
    (meet : N ⊓ H = ⊥) : (internalProjectionByFactorisation N H factorises meet).ker = N := by
  ext g
  obtain ⟨n,h,rfl⟩ := factorises g
  change internalProjectionByFactorisation N H factorises meet ((n : G)*(h : G)) = 1 ↔ _
  rw [internalProjectionByFactorisation_apply]
  constructor
  · rintro rfl
    simpa only [Subgroup.coe_one, mul_one] using n.property
  · intro hn
    have hm : (h : G) ∈ N ⊓ H := ⟨?_ , h.property⟩
    · rw [meet, Subgroup.mem_bot] at hm
      exact Subtype.ext hm
    · change (h : G) ∈ N
      rw [← inv_mul_cancel_left (n : G) (h : G)]
      exact N.mul_mem (N.inv_mem n.property) hn

noncomputable def internalQuotientByProjection (factorises : internalFactorises N H)
    (meet : N ⊓ H = ⊥) : G ⧸ N ≃* H :=
  (QuotientGroup.quotientMulEquivOfEq (internalProjectionByFactorisation_kernel N H factorises meet).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ (internalProjectionByFactorisation_onto N H factorises meet))

end Factorisation

end

section

section FiniteCriterion

open scoped Pointwise

variable {G : Type*} [Group G] (N H : Subgroup G)

theorem internalFactorisesIffFullProduct :
    internalFactorises N H ↔ (N : Set G) * (H : Set G) = Set.univ := by
  constructor
  · intro full
    ext g
    simp only [Set.mem_univ, iff_true]
    obtain ⟨n,h,eq⟩ := full g
    exact Set.mem_mul.mpr ⟨n,n.property,h,h.property,eq⟩
  · intro full g
    have mem : g ∈ (N : Set G) * (H : Set G) := full ▸ Set.mem_univ g
    obtain ⟨n,hn,h,hh,eq⟩ := Set.mem_mul.mp mem
    exact ⟨⟨n,hn⟩,⟨h,hh⟩,eq⟩

theorem internalPairProductSurjective :
    Function.Surjective (internalPairProduct N H) ↔ internalFactorises N H := by
  exact ⟨fun onto g => by obtain ⟨⟨n,h⟩,eq⟩ := onto g; exact ⟨n,h,eq⟩,
    fun full g => by obtain ⟨n,h,eq⟩ := full g; exact ⟨(n,h),eq⟩⟩

def internalFiniteCriterion : Prop :=
  (N ⊓ H = ⊥ → Nat.card N * Nat.card H = Nat.card G → internalFactorises N H) ∧
  (internalFactorises N H → Nat.card N * Nat.card H = Nat.card G → N ⊓ H = ⊥) ∧
  (N ⊓ H = ⊥ → internalFactorises N H → Nat.card N * Nat.card H = Nat.card G)

theorem internalFiniteCriterionByCounting [Finite G] : internalFiniteCriterion N H := by
  have count := (Arche.Lessons.Cosets.SubgroupProducts.productCountByMultiplicationFibres N H).1
  refine ⟨?_,?_,?_⟩
  · intro meet size
    rw [size, meet, Subgroup.card_bot, mul_one] at count
    apply (internalFactorisesIffFullProduct N H).mpr
    apply Set.eq_of_subset_of_ncard_le (Set.subset_univ _)
    rw [Set.ncard_univ, ← count]
  · intro full size
    have whole := (internalFactorisesIffFullProduct N H).mp full
    rw [size, whole, Set.ncard_univ, ← mul_one (Nat.card G)] at count
    have positive : 0 < Nat.card G := Nat.card_pos
    apply (Subgroup.eq_bot_iff_card _).mpr
    exact (Nat.eq_of_mul_eq_mul_left positive (by simpa only [mul_one] using count.symm))
  · intro meet full
    rw [(internalFactorisesIffFullProduct N H).mp full, Set.ncard_univ, meet, Subgroup.card_bot,
      mul_one] at count
    exact count

theorem internalFiniteCriterionByMap [Finite G] : internalFiniteCriterion N H := by
  let : Fintype G := Fintype.ofFinite G
  let : Fintype (N × H) := Fintype.ofFinite _
  let f := internalPairProduct N H
  have equalSize : Nat.card N * Nat.card H = Nat.card G ↔
      Fintype.card (N × H) = Fintype.card G := by
    rw [← Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  refine ⟨?_,?_,?_⟩
  · intro meet size
    apply (internalPairProductSurjective N H).mp
    exact ((Fintype.bijective_iff_injective_and_card f).mpr
      ⟨internalPairProductInjective N H meet,equalSize.mp size⟩).2
  · intro full size
    apply (InternalDirectProduct.uniqueRepresentationIffTrivialMeet N H).mp
    exact ((Fintype.bijective_iff_surjective_and_card f).mpr
      ⟨(internalPairProductSurjective N H).mpr full,equalSize.mp size⟩).1
  · intro meet full
    apply equalSize.mpr
    exact Fintype.card_congr (Equiv.ofBijective f
      ⟨internalPairProductInjective N H meet,(internalPairProductSurjective N H).mpr full⟩)

theorem internalTrivialMeetOfCoprime [Finite G] (cop : (Nat.card N).Coprime (Nat.card H)) :
    N ⊓ H = ⊥ := by
  have divides := Nat.dvd_gcd (Subgroup.card_dvd_of_le (inf_le_left : N ⊓ H ≤ N))
    (Subgroup.card_dvd_of_le (inf_le_right : N ⊓ H ≤ H))
  rw [cop.gcd_eq_one] at divides
  exact (Subgroup.eq_bot_iff_card _).mpr (Nat.dvd_one.mp divides)

end FiniteCriterion

end

section

section Relabel

variable {N H A B : Type*} [Group N] [Group H] [Group A] [Group B]
  (φ : H →* MulAut N) (α : N ≃* A) (β : H ≃* B)

def internalRelabelAction : B →* MulAut A where
  toFun k := (α.symm.trans (φ (β.symm k))).trans α
  map_one' := by
    ext x
    change α (φ (β.symm 1) (α.symm x)) = x
    rw [map_one, map_one]
    change α (α.symm x) = x
    exact α.apply_symm_apply x
  map_mul' h k := by
    ext x
    change α (φ (β.symm (h*k)) (α.symm x)) =
      α (φ (β.symm h) (α.symm (α (φ (β.symm k) (α.symm x)))))
    rw [map_mul, map_mul, MulAut.mul_apply, MulEquiv.symm_apply_apply]

theorem internalRelabelActionAtImage (h : H) (n : N) :
    internalRelabelAction φ α β (β h) (α n) = α (φ h n) := by
  change α (φ (β.symm (β h)) (α.symm (α n))) = _
  rw [MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply]

def internalRelabelByTwistedRule : (N ⋊[φ] H) ≃* A ⋊[internalRelabelAction φ α β] B where
  toFun x := ⟨α x.left,β x.right⟩
  invFun x := ⟨α.symm x.left,β.symm x.right⟩
  left_inv x := SemidirectProduct.ext (α.symm_apply_apply x.left) (β.symm_apply_apply x.right)
  right_inv x := SemidirectProduct.ext (α.apply_symm_apply x.left) (β.apply_symm_apply x.right)
  map_mul' x y := by
    ext
    · change α (x.left * φ x.right y.left) =
        α x.left * internalRelabelAction φ α β (β x.right) (α y.left)
      rw [internalRelabelActionAtImage, map_mul]
    · exact β.map_mul _ _

end Relabel

section Retraction

variable {G : Type*} [Group G] (N H : Subgroup G)

noncomputable def internalRetraction [N.Normal] (factorises : internalFactorises N H)
    (meet : N ⊓ H = ⊥) : G →* G :=
  H.subtype.comp (internalProjectionByFactorisation N H factorises meet)

theorem internalRetraction_onFactors [N.Normal] (factorises : internalFactorises N H)
    (meet : N ⊓ H = ⊥) (n : N) (h : H) :
    internalRetraction N H factorises meet ((n : G)*(h : G)) = h :=
  congrArg Subtype.val (internalProjectionByFactorisation_apply N H factorises meet n h)

theorem internalRetraction_properties [N.Normal] (factorises : internalFactorises N H)
    (meet : N ⊓ H = ⊥) :
    let r := internalRetraction N H factorises meet
    r.ker = N ∧ r.range = H ∧ r.comp r = r := by
  dsimp only
  let r := internalRetraction N H factorises meet
  have restrict (h : H) : r (h : G) = h := by
    simpa only [Subgroup.coe_one, one_mul] using internalRetraction_onFactors N H factorises meet 1 h
  refine ⟨?_,?_,?_⟩
  · have eq := internalProjectionByFactorisation_kernel N H factorises meet
    refine Eq.trans ?_ eq
    ext g
    change ((internalProjectionByFactorisation N H factorises meet g : H) : G) = 1 ↔
      internalProjectionByFactorisation N H factorises meet g = 1
    exact ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
  · ext g
    exact ⟨fun ⟨x,eq⟩ => eq ▸ (internalProjectionByFactorisation N H factorises meet x).property,
      fun hg => ⟨g,restrict ⟨g,hg⟩⟩⟩
  · ext g
    exact restrict (internalProjectionByFactorisation N H factorises meet g)

theorem internalRetraction_fixesImage (r : G →* G) (idem : r.comp r = r) (h : G)
    (image : h ∈ r.range) : r h = h := by
  obtain ⟨g,rfl⟩ := image
  exact DFunLike.congr_fun idem g

theorem internalFactorsByRetraction (r : G →* G) (idem : r.comp r = r) :
    r.ker.Normal ∧ r.ker ⊓ r.range = ⊥ ∧ internalFactorises r.ker r.range := by
  refine ⟨inferInstance,?_,?_⟩
  · apply bot_unique
    intro x hx
    exact Subgroup.mem_bot.mpr ((internalRetraction_fixesImage r idem x hx.2).symm.trans hx.1)
  · intro g
    let h := r g
    have fixes := internalRetraction_fixesImage r idem h ⟨g,rfl⟩
    refine ⟨⟨g*h⁻¹,?_⟩,⟨h,⟨g,rfl⟩⟩,?_⟩
    · change r (g*h⁻¹) = 1
      rw [map_mul, map_inv, fixes]
      exact mul_inv_cancel h
    · change g*h⁻¹*h = g
      exact inv_mul_cancel_right g h

theorem internalRetractionUnique (r s : G →* G) (ir : r.comp r = r) (is : s.comp s = s)
    (ker : r.ker = s.ker) (image : r.range = s.range) : r = s := by
  ext g
  obtain ⟨n,h,rfl⟩ := (internalFactorsByRetraction r ir).2.2 g
  have rn : r n = 1 := n.property
  have sn : (n : G) ∈ s.ker := by rw [← ker]; exact n.property
  have rh := internalRetraction_fixesImage r ir h h.property
  have sh := internalRetraction_fixesImage s is h (image ▸ h.property)
  have snOne : s (n : G) = 1 := sn
  rw [map_mul, map_mul, rn, snOne, rh, sh]

end Retraction

end

section

section Intermediate

open scoped Pointwise
open Arche.Lessons.Cosets.DedekindLaw
open Arche.Lessons.Homomorphisms.SecondIsomorphism

variable {G : Type*} [Group G] (N H : Subgroup G)

theorem internalIntermediateProduct (factorises : internalFactorises N H) {K : Subgroup G}
    (contains : N ≤ K) :
    (N : Set G) * (↑(H ⊓ K) : Set G) = (K : Set G) := by
  rw [(dedekindByChasingAnElement N H K contains).1,
      (internalFactorisesIffFullProduct N H).mp factorises, Set.univ_inter]

theorem internalIntermediateMeet (meet : N ⊓ H = ⊥) (K : Subgroup G) :
    N ⊓ (H ⊓ K) = ⊥ :=
  bot_unique ((inf_le_inf_left N inf_le_left).trans (le_of_eq meet))

theorem internalComplementIntersectionAfterJoin [N.Normal] (meet : N ⊓ H = ⊥)
    {L : Subgroup G} (inside : L ≤ H) : (N ⊔ L) ⊓ H = L := by
  have product := (dedekindByChasingAnElement L N H inside).2
  rw [meet] at product
  change (1 : Set G)*L = _ at product
  rw [one_mul] at product
  rw [sup_comm N L]
  apply SetLike.coe_injective
  change ((↑(L ⊔ N) : Set G) ∩ H) = L
  rw [normalProductByProjectionIsJoin L N, normalProductPermutesByProjection L N]
  exact product.symm

theorem internalJoinAfterComplementIntersection [N.Normal] (factorises : internalFactorises N H)
    {K : Subgroup G} (contains : N ≤ K) : N ⊔ (H ⊓ K) = K := by
  apply SetLike.coe_injective
  rw [sup_comm N (H ⊓ K), normalProductByProjectionIsJoin,
      normalProductPermutesByProjection, internalIntermediateProduct N H factorises contains]

theorem internalIntermediateNormalRestricts {K : Subgroup G} (normal : K.Normal) :
    (K.subgroupOf H).Normal := by
  constructor
  intro x hx h
  exact normal.conj_mem (x : G) hx (h : G)

theorem internalIntermediateNormalFromComplement [N.Normal]
    (factorises : internalFactorises N H) {L : Subgroup G} (inside : L ≤ H)
    (normal : (L.subgroupOf H).Normal) : (N ⊔ L).Normal := by
  have product : (↑(N ⊔ L) : Set G) = (N : Set G) * (L : Set G) := by
    rw [sup_comm, normalProductByProjectionIsJoin, normalProductPermutesByProjection]
  have testH (h : H) (x : G) (hx : x ∈ N ⊔ L) : (h : G)*x*(h : G)⁻¹ ∈ N ⊔ L := by
    change x ∈ (↑(N ⊔ L) : Set G) at hx
    rw [product] at hx
    obtain ⟨m,hm,l,hl,rfl⟩ := Set.mem_mul.mp hx
    change (h : G)*(m*l)*(h : G)⁻¹ ∈ (↑(N ⊔ L) : Set G)
    rw [product]
    refine Set.mem_mul.mpr ⟨(h : G)*m*(h : G)⁻¹,‹N.Normal›.conj_mem m hm h,
      (h : G)*l*(h : G)⁻¹,?_ , by group⟩
    exact normal.conj_mem (⟨l,inside hl⟩ : H) hl h
  have testN (n : N) (x : G) (hx : x ∈ N ⊔ L) : (n : G)*x*(n : G)⁻¹ ∈ N ⊔ L := by
    change x ∈ (↑(N ⊔ L) : Set G) at hx
    rw [product] at hx
    obtain ⟨m,hm,l,hl,rfl⟩ := Set.mem_mul.mp hx
    change (n : G)*(m*l)*(n : G)⁻¹ ∈ (↑(N ⊔ L) : Set G)
    rw [product]
    exact Set.mem_mul.mpr ⟨(n : G)*m*(l*(n : G)⁻¹*l⁻¹),
      N.mul_mem (N.mul_mem n.property hm) (‹N.Normal›.conj_mem _ (N.inv_mem n.property) l),
      l,hl,by group⟩
  constructor
  intro x hx g
  obtain ⟨n,h,rfl⟩ := factorises g
  rw [show ((n : G)*(h : G))*x*((n : G)*(h : G))⁻¹ =
      (n : G)*((h : G)*x*(h : G)⁻¹)*(n : G)⁻¹ by group]
  exact testN n _ (testH h x hx)

theorem internalQuotientMeetViaDedekind [N.Normal] {M : Subgroup G} [M.Normal]
    (contains : M ≤ N) (meet : N ⊓ H = ⊥) :
    (H ⊔ M) ⊓ N = M := by
  have equality := (dedekindByChasingAnElement M H N contains).2
  rw [inf_comm H N, meet] at equality
  change (1 : Set G)*M = _ at equality
  rw [one_mul] at equality
  apply SetLike.coe_injective
  change (((↑(H ⊔ M) : Set G) ∩ N) : Set G) = M
  rw [normalProductByProjectionIsJoin]
  exact equality.symm

theorem internalQuotientFactorsByDedekind [N.Normal] {M : Subgroup G} [M.Normal]
    (contains : M ≤ N) (factorises : internalFactorises N H) (meet : N ⊓ H = ⊥) :
    let q := QuotientGroup.mk' M
    (N.map q).Normal ∧ (N.map q) ⊓ ((H ⊔ M).map q) = ⊥ ∧
      internalFactorises (N.map q) ((H ⊔ M).map q) := by
  dsimp only
  let q := QuotientGroup.mk' M
  have onto := QuotientGroup.mk'_surjective M
  refine ⟨Subgroup.Normal.map ‹N.Normal› q onto,?_ ,?_⟩
  · have belong (K : Subgroup G) (inc : M ≤ K) (x : G) :
        q x ∈ K.map q ↔ x ∈ K := by
      constructor
      · rintro ⟨k,hk,eq⟩
        have ker : q (k⁻¹*x) = 1 := by rw [map_mul,map_inv,eq,inv_mul_cancel]
        have xm : k⁻¹*x ∈ M := (QuotientGroup.eq_one_iff _).mp ker
        have mem : k*(k⁻¹*x) ∈ K := K.mul_mem hk (inc xm)
        rwa [mul_inv_cancel_left] at mem
      · exact fun hx => ⟨x,hx,rfl⟩
    apply bot_unique
    intro x hx
    obtain ⟨g,rfl⟩ := onto x
    have both : g ∈ (H ⊔ M) ⊓ N :=
      ⟨(belong _ le_sup_right g).mp hx.2, (belong _ contains g).mp hx.1⟩
    rw [(internalQuotientMeetViaDedekind N H contains meet)] at both
    exact Subgroup.mem_bot.mpr ((QuotientGroup.eq_one_iff g).mpr both)
  · intro x
    obtain ⟨g,rfl⟩ := onto x
    obtain ⟨n,h,rfl⟩ := factorises g
    exact ⟨⟨q n,⟨n,n.property,rfl⟩⟩,⟨q h,⟨h,Subgroup.mem_sup_left h.property,rfl⟩⟩,
      (q.map_mul _ _).symm⟩


noncomputable def internalComplementImageIsomorphism [N.Normal] {M : Subgroup G} [M.Normal]
    (contains : M ≤ N) (meet : N ⊓ H = ⊥) :
    H ≃* (H ⊔ M).map (QuotientGroup.mk' M) := by
  let L := (H ⊔ M).map (QuotientGroup.mk' M)
  let f : H →* L :=
    (restrictedProjection H M).codRestrict L (fun h => ⟨h,Subgroup.mem_sup_left h.property,rfl⟩)
  have noMeet : M.subgroupOf H = ⊥ := by
    apply internalOverlapOfComplement M H
    exact bot_unique ((inf_le_inf_right H contains).trans (le_of_eq meet))
  have ker : f.ker = ⊥ := by
    have oldKer := (restrictedProjectionKernel H M).trans noMeet
    calc
      f.ker = (restrictedProjection H M).ker := by
        ext h
        change f h = 1 ↔ restrictedProjection H M h = 1
        exact ⟨fun eq => congrArg Subtype.val eq, fun eq => Subtype.ext eq⟩
      _ = ⊥ := oldKer
  have onto : Function.Surjective f := by
    rintro ⟨_,⟨g,hg,rfl⟩⟩
    change g ∈ (↑(H ⊔ M) : Set G) at hg
    rw [normalProductByProjectionIsJoin] at hg
    obtain ⟨h,hh,m,hm,rfl⟩ := Set.mem_mul.mp hg
    refine ⟨⟨h,hh⟩,Subtype.ext ?_⟩
    change QuotientGroup.mk' M h = QuotientGroup.mk' M (h*m)
    rw [map_mul, show QuotientGroup.mk' M m = 1 from (QuotientGroup.eq_one_iff _).mpr hm, mul_one]
  exact MulEquiv.ofBijective f ⟨(MonoidHom.ker_eq_bot_iff f).mp ker,onto⟩

end Intermediate

end

section

section Iterated

open scoped Pointwise
open Arche.Lessons.Homomorphisms.SecondIsomorphism

variable {G : Type*} [Group G] (N H A B : Subgroup G) [N.Normal]

theorem internalIteratedThreeConditions
    (outer : internalFactorises N H) (outerMeet : N ⊓ H = ⊥)
    (aIn : A ≤ H) (bIn : B ≤ H) (aNormal : (A.subgroupOf H).Normal)
    (inner : ∀ h : H, ∃ a : A, ∃ b : B, (a : G)*(b : G)=h)
    (innerMeet : A ⊓ B = ⊥) :
    (N ⊔ A).Normal ∧ (N ⊔ A) ⊓ B = ⊥ ∧ internalFactorises (N ⊔ A) B := by
  have product : (↑(N ⊔ A) : Set G) = (N : Set G)*(A : Set G) := by
    rw [sup_comm, normalProductByProjectionIsJoin, normalProductPermutesByProjection]
  refine ⟨internalIntermediateNormalFromComplement N H outer aIn aNormal,?_,?_⟩
  · apply bot_unique
    intro x hx
    have xin : x ∈ (↑(N ⊔ A) : Set G) := hx.1
    rw [product] at xin
    obtain ⟨n,hn,a,ha,e⟩ := Set.mem_mul.mp xin
    have both : n ∈ N ⊓ H := ⟨hn,?_⟩
    · have nOne : n = 1 := by rw [outerMeet, Subgroup.mem_bot] at both; exact both
      rw [nOne, one_mul] at e
      have xInside : x ∈ A ⊓ B := ⟨e ▸ ha,hx.2⟩
      rwa [innerMeet] at xInside
    · have inH : x*a⁻¹ ∈ H := H.mul_mem (bIn hx.2) (H.inv_mem (aIn ha))
      rwa [← e, mul_inv_cancel_right] at inH
  · intro g
    obtain ⟨n,h,rfl⟩ := outer g
    obtain ⟨a,b,ab⟩ := inner h
    refine ⟨⟨(n : G)*(a : G),(N ⊔ A).mul_mem
      (Subgroup.mem_sup_left n.property) (Subgroup.mem_sup_right a.property)⟩,b,?_⟩
    change (n : G)*(a : G)*(b : G) = (n : G)*(h : G)
    rw [mul_assoc, ab]

theorem internalIteratedInnerConditions (aIn : A ≤ H) (outerMeet : N ⊓ H = ⊥) :
    (N.subgroupOf (N ⊔ A)).Normal ∧
    (N.subgroupOf (N ⊔ A)) ⊓ (A.subgroupOf (N ⊔ A)) = ⊥ ∧
    internalFactorises (N.subgroupOf (N ⊔ A)) (A.subgroupOf (N ⊔ A)) := by
  have product : (↑(N ⊔ A) : Set G) = (N : Set G)*(A : Set G) := by
    rw [sup_comm, normalProductByProjectionIsJoin, normalProductPermutesByProjection]
  refine ⟨inferInstance,?_,?_⟩
  · apply bot_unique
    intro x hx
    have both : (x : G) ∈ N ⊓ H := ⟨hx.1,aIn hx.2⟩
    rw [outerMeet, Subgroup.mem_bot] at both
    exact Subgroup.mem_bot.mpr (Subtype.ext both)
  · intro x
    have mx : (x : G) ∈ (N : Set G)*(A : Set G) := product ▸ x.property
    obtain ⟨n,hn,a,ha,eq⟩ := Set.mem_mul.mp mx
    exact ⟨⟨⟨n,Subgroup.mem_sup_left hn⟩,hn⟩,⟨⟨a,Subgroup.mem_sup_right ha⟩,ha⟩,Subtype.ext eq⟩

theorem internalIteratedUniqueTriple
    (outer : internalFactorises N H) (outerMeet : N ⊓ H = ⊥)
    (aIn : A ≤ H) (bIn : B ≤ H) (aNormal : (A.subgroupOf H).Normal)
    (inner : ∀ h : H, ∃ a : A, ∃ b : B, (a : G)*(b : G)=h)
    (innerMeet : A ⊓ B = ⊥) (g : G) :
    ∃! p : (N × A) × B, (p.1.1 : G)*(p.1.2 : G)*(p.2 : G)=g := by
  obtain ⟨_,outerOverlap,outerFull⟩ :=
    internalIteratedThreeConditions N H A B outer outerMeet aIn bIn aNormal inner innerMeet
  obtain ⟨_,innerOverlap,innerFull⟩ := internalIteratedInnerConditions N H A aIn outerMeet
  let L := N ⊔ A
  obtain ⟨p,hp,uniqueOuter⟩ := internalFactorisationUnique L B outerFull outerOverlap g
  obtain ⟨q,hq,uniqueInner⟩ :=
    internalFactorisationUnique (N.subgroupOf L) (A.subgroupOf L) innerFull innerOverlap p.1
  let n : N := ⟨q.1.val.val,q.1.property⟩
  let a : A := ⟨q.2.val.val,q.2.property⟩
  have pq : (n : G)*(a : G) = (p.1 : G) := congrArg Subtype.val hq
  refine ⟨((n,a),p.2),?_ ,?_⟩
  · change (n : G)*(a : G)*(p.2 : G) = g
    rw [pq]
    exact hp
  · rintro ⟨⟨m,c⟩,d⟩ eq
    let mL : N.subgroupOf L := ⟨⟨m,Subgroup.mem_sup_left m.property⟩,m.property⟩
    let cL : A.subgroupOf L := ⟨⟨c,Subgroup.mem_sup_right c.property⟩,c.property⟩
    have h := uniqueOuter (internalPairProduct (N.subgroupOf L) (A.subgroupOf L) (mL,cL),d) eq
    have hInner := uniqueInner (mL,cL) (congrArg Prod.fst h)
    have hb : d = p.2 := congrArg (Prod.snd : L × B → B) h
    exact Prod.ext (Prod.ext (Subtype.ext (congrArg (fun x => x.1.val.val) hInner))
      (Subtype.ext (congrArg (fun x => x.2.val.val) hInner))) hb

end Iterated

section Chains

universe chainU
variable {G : Type chainU} [Group G]

/-- At each step the old group is normal in the new group, and the factors are unique there. -/
inductive InternalSemidirectChain : (k : ℕ) → Subgroup G → Type chainU
  | start : InternalSemidirectChain 0 ⊥
  | step {k : ℕ} {previous current factor : Subgroup G}
      (chain : InternalSemidirectChain k previous) (oldInside : previous ≤ current)
      (factorInside : factor ≤ current) (normal : (previous.subgroupOf current).Normal)
      (full : internalFactorises (previous.subgroupOf current) (factor.subgroupOf current))
      (meet : previous.subgroupOf current ⊓ factor.subgroupOf current = ⊥) :
      InternalSemidirectChain (k+1) current

def internalChainTuple : {k : ℕ} → {K : Subgroup G} → InternalSemidirectChain k K → Type chainU
  | _, _, .start => PUnit
  | _, _, .step (factor := H) chain _ _ _ _ _ => internalChainTuple chain × ↥H

def internalChainWord : {k : ℕ} → {K : Subgroup G} →
    (chain : InternalSemidirectChain k K) → internalChainTuple chain → K
  | _, _, .start => fun _ => 1
  | _, _, .step chain inc hInc _ _ _ => fun p =>
      ⟨(internalChainWord chain p.1 : G)*(p.2 : G), Subgroup.mul_mem _
        (inc (internalChainWord chain p.1).property) (hInc p.2.property)⟩

private def internalSubgroupOfEquiv {A K : Subgroup G} (inc : A ≤ K) :
    A ≃ A.subgroupOf K where
  toFun x := ⟨⟨x,inc x.property⟩,x.property⟩
  invFun x := ⟨x.val.val,x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem internalChainWordBijective {k : ℕ} {K : Subgroup G}
    (chain : InternalSemidirectChain k K) : Function.Bijective (internalChainWord chain) := by
  induction chain with
  | start =>
    constructor
    · intro a b _
      change PUnit at a b
      exact Subsingleton.elim a b
    · intro x
      exact ⟨PUnit.unit, Subsingleton.elim _ x⟩
  | @step _ P K H chain inc hInc _ full meet ih =>
    let T := internalChainTuple chain
    let toPrevious : T ≃ P.subgroupOf K :=
      (Equiv.ofBijective (internalChainWord chain) ih).trans (internalSubgroupOfEquiv inc)
    let toFactor := internalSubgroupOfEquiv hInc
    let split : (P.subgroupOf K × H.subgroupOf K) ≃ K := (internalChosenPair _ _ full meet).symm
    let whole := (Equiv.prodCongr toPrevious toFactor).trans split
    exact whole.bijective

noncomputable def internalChainOrderProduct : {k : ℕ} → {K : Subgroup G} → InternalSemidirectChain k K → ℕ
  | _, _, .start => 1
  | _, _, .step (factor := H) chain _ _ _ _ _ => internalChainOrderProduct chain * Nat.card H

theorem internalChainTupleCard {k : ℕ} {K : Subgroup G} (chain : InternalSemidirectChain k K) :
    Nat.card (internalChainTuple chain) = internalChainOrderProduct chain := by
  induction chain with
  | start => simp [internalChainTuple, internalChainOrderProduct]
  | step chain _ _ _ _ _ ih => rw [internalChainTuple, internalChainOrderProduct, Nat.card_prod, ih]

theorem internalChainOrder {k : ℕ} {K : Subgroup G} (chain : InternalSemidirectChain k K) :
    Nat.card K = internalChainOrderProduct chain :=
  (Nat.card_congr (Equiv.ofBijective _ (internalChainWordBijective chain))).symm.trans
    (internalChainTupleCard chain)

end Chains

end

section

section Transport

open SemidirectProducts

variable {N H G : Type*} [Group N] [Group H] [Group G] (φ : H →* MulAut N)

local notation "S" => N ⋊[φ] H
local notation "ιN" => (SemidirectProduct.inl : N →* S)
local notation "ιH" => (SemidirectProduct.inr : H →* S)

theorem internalTransportExternal (θ : S ≃* G) :
    let N' := (θ.toMonoidHom.comp ιN).range
    let H' := (θ.toMonoidHom.comp ιH).range
    N'.Normal ∧ N' ⊓ H' = ⊥ ∧ internalFactorises N' H' := by
  dsimp only
  let f := θ.toMonoidHom
  have imN : (ιN).range.map f = (f.comp ιN).range := MonoidHom.map_range f ιN
  have imH : (ιH).range.map f = (f.comp ιH).range := MonoidHom.map_range f ιH
  refine ⟨?_,?_,?_⟩
  · rw [← imN]
    exact Subgroup.Normal.map (semidirectBaseNormal φ) f θ.surjective
  · rw [← imN, ← imH, ← Subgroup.map_inf _ _ _ θ.injective, semidirectInclusionsMeet,
      Subgroup.map_bot]
  · intro g
    obtain ⟨x,rfl⟩ := θ.surjective g
    refine ⟨⟨θ (ιN x.left),⟨x.left,rfl⟩⟩,⟨θ (ιH x.right),⟨x.right,rfl⟩⟩,?_⟩
    change θ (ιN x.left) * θ (ιH x.right) = θ x
    rw [← map_mul, semidirectFactorCoordinates]

theorem internalTransportInducedConjugation (θ : S ≃* G) (h : H) (n : N) :
    θ (ιH h) * θ (ιN n) * (θ (ιH h))⁻¹ = θ (ιN (φ h n)) := by
  rw [← map_inv, ← map_mul, ← map_mul, semidirectConjugationByComplement]

theorem internalTransportFactorMapsInjective (θ : S ≃* G) :
    Function.Injective (θ.toMonoidHom.comp ιN) ∧ Function.Injective (θ.toMonoidHom.comp ιH) :=
  ⟨θ.injective.comp (semidirectInclusionsInjective φ).1,θ.injective.comp (semidirectInclusionsInjective φ).2⟩

end Transport

section MoreQuotientFacts

open Arche.Lessons.Homomorphisms.SecondIsomorphism

variable {G : Type*} [Group G] (N H : Subgroup G) [N.Normal]

theorem internalQuotientByProjection_onRepresentative (factorises : internalFactorises N H)
    (meet : N ⊓ H = ⊥) (n : N) (h : H) :
    internalQuotientByProjection N H factorises meet (QuotientGroup.mk' N ((n : G)*(h : G))) = h := by
  change internalProjectionByFactorisation N H factorises meet ((n : G)*(h : G)) = h
  exact internalProjectionByFactorisation_apply N H factorises meet n h

theorem internalProjectionBySecondIso_kernel (factorises : internalFactorises N H)
    (meet : N ⊓ H = ⊥) : (internalProjectionBySecondIso N H factorises meet).ker = N := by
  ext g
  obtain ⟨n,h,rfl⟩ := factorises g
  have eq := internalProjectionBySecondIso_apply N H factorises meet n h
  have eq' := internalProjectionByFactorisation_apply N H factorises meet n h
  change internalProjectionBySecondIso N H factorises meet ((n : G)*(h : G)) = 1 ↔ _
  have same : internalProjectionBySecondIso N H factorises meet ((n : G)*(h : G)) =
      internalProjectionByFactorisation N H factorises meet ((n : G)*(h : G)) := eq.trans eq'.symm
  rw [same]
  exact SetLike.ext_iff.mp (internalProjectionByFactorisation_kernel N H factorises meet) _

noncomputable def internalComplementIsomorphism (factorises : internalFactorises N H)
    (meet : N ⊓ H = ⊥) {K : Subgroup G} (full' : internalFactorises N K)
    (meet' : N ⊓ K = ⊥) : H ≃* K :=
  (internalComplementBySecondIso N H factorises meet).trans (internalComplementBySecondIso N K full' meet').symm

end MoreQuotientFacts

end

section

section NamedOpening

open Arche.Lessons.Homomorphisms.Automorphisms
open Arche.Lessons.Products.InternalDirectProduct
open scoped Pointwise

abbrev InternalSemiNamedC (n : ℕ) := Multiplicative (ZMod n)

private theorem internalSemiNamedMultiplicationSurjective {G : Type*} [Group G] {N H : Subgroup G}
    (covers : (N : Set G) * (H : Set G)=Set.univ) : ∀ g : G, ∃ n : N, ∃ h : H, (n : G)*(h : G)=g := by
  intro g
  have mem : g ∈ (N : Set G) * (H : Set G) := covers.symm ▸ Set.mem_univ g
  obtain ⟨n,hn,h,hh,eq⟩ := Set.mem_mul.mp mem
  exact ⟨⟨n,hn⟩,⟨h,hh⟩,eq⟩

private theorem internalSemiNamedComplementSurjective {G : Type*} [Group G] {N H : Subgroup G}
    (complement : N.IsComplement' H) : ∀ g : G, ∃ n : N, ∃ h : H, (n : G)*(h : G)=g := by
  intro g
  obtain ⟨⟨n,h⟩,eq⟩ := (Subgroup.isComplement_iff_bijective N H).mp complement |>.2 g
  exact ⟨n,h,eq⟩

theorem internalSemiNamedC6Table :
    let g : InternalSemiNamedC 6 := Multiplicative.ofAdd 1
    let n : Fin 6 → InternalSemiNamedC 6 := ![1,g^2,g^4,1,g^2,g^4]
    let h : Fin 6 → InternalSemiNamedC 6 := ![1,1,1,g^3,g^3,g^3]
    List.ofFn (fun k : Fin 6 => n k*h k)=[1,g^2,g^4,g^3,g^5,g] := by decide

theorem internalSemiNamedC6Factors :
    internalOpeningCyclicThree.Normal ∧
    internalOpeningCyclicThree ⊓ internalOpeningCyclicTwo=⊥ ∧
    ∀ g : InternalSemiNamedC 6, ∃ n : internalOpeningCyclicThree, ∃ h : internalOpeningCyclicTwo,
      (n : InternalSemiNamedC 6)*(h : InternalSemiNamedC 6)=g := by
  have old := internalOpeningC6NamedProducts
  refine ⟨inferInstance,by simpa only [inf_comm] using old.2.2.1,?_⟩
  apply internalSemiNamedMultiplicationSurjective
  rw [mul_comm]
  exact old.2.1

theorem internalSemiNamedC6Untwisted (n h m k : InternalSemiNamedC 6) :
    n*h*(m*k)=(n*m)*(h*k) ∧ h*m*h⁻¹=m := by
  refine ⟨by ac_rfl,?_⟩
  rw [mul_comm h m,mul_assoc,mul_inv_cancel,mul_one]

theorem internalSemiNamedS3OpeningTable :
    let c := automorphismsS3cycle
    let t := automorphismsS3t12
    List.ofFn (fun k : Fin 6 =>
      (![1,c,c^2,1,c,c^2] k)*(![1,1,1,t,t,t] k)) =
      [1,c,c^2,t,automorphismsS3t13,automorphismsS3t23] := by decide

theorem internalSemiNamedS3Factors :
    internalOpeningAlternating.Normal ∧
    internalOpeningAlternating ⊓ internalOpeningTransposition = ⊥ ∧
    ∀ g : AutomorphismsS3, ∃ n : internalOpeningAlternating, ∃ h : internalOpeningTransposition,
      (n : AutomorphismsS3)*(h : AutomorphismsS3)=g := by
  have old := internalOpeningS3NamedProducts
  exact ⟨old.2.2.2.2.1,old.2.2.1,internalSemiNamedMultiplicationSurjective old.2.1⟩

theorem internalSemiNamedS3Conjugation :
    automorphismsS3t12*automorphismsS3cycle*automorphismsS3t12⁻¹=automorphismsS3cycle⁻¹ := by decide

theorem internalSemiNamedS3MovePower (k : ℤ) :
    automorphismsS3t12*automorphismsS3cycle^k = automorphismsS3cycle^(-k)*automorphismsS3t12 := by
  have eq := map_zpow (MulAut.conj automorphismsS3t12) automorphismsS3cycle k
  simp only [MulAut.conj_apply,internalSemiNamedS3Conjugation,inv_zpow] at eq
  simpa [mul_assoc] using congrArg (· * automorphismsS3t12) eq

theorem internalSemiNamedS3MoveAnyParity (i k l : ℕ) (j : Fin 2) :
    (automorphismsS3cycle^i*automorphismsS3t12^j.val)*
      (automorphismsS3cycle^k*automorphismsS3t12^l) =
      automorphismsS3cycle^((i : ℤ)+(-1 : ℤ)^j.val*(k : ℤ))*automorphismsS3t12^(j.val+l) := by
  have mid : automorphismsS3t12^j.val*automorphismsS3cycle^k =
      automorphismsS3cycle^((-1 : ℤ)^j.val*(k : ℤ))*automorphismsS3t12^j.val := by
    fin_cases j
    · simp
    · have eq := internalSemiNamedS3MovePower (k:ℤ)
      simpa using eq
  calc
    _ = automorphismsS3cycle^i*(automorphismsS3t12^j.val*automorphismsS3cycle^k)*
      automorphismsS3t12^l := by group
    _ = (automorphismsS3cycle^i*automorphismsS3cycle^((-1 : ℤ)^j.val*(k : ℤ)))*
          (automorphismsS3t12^j.val*automorphismsS3t12^l) := by
      rw [mid]
      group
    _ = _ := by rw [← zpow_natCast automorphismsS3cycle i,← zpow_add,← pow_add]

theorem internalSemiNamedS3OpeningSample :
    (automorphismsS3cycle*automorphismsS3t12)*(automorphismsS3cycle^2*automorphismsS3t12) =
      automorphismsS3cycle^2 ∧
    automorphismsS3t13*automorphismsS3t23=automorphismsS3cycle^2 := by decide

end NamedOpening

end

section

section NamedMatrixExamples

open Matrix

variable {ι F : Type*} [Fintype ι] [DecidableEq ι] [Field F]

def internalSemiMatrixDiagonal : (ι → Fˣ) →* GL ι F where
  toFun d :=
    { val := Matrix.diagonal fun i => (d i : F)
      inv := Matrix.diagonal fun i => (↑((d i)⁻¹) : F)
      val_inv := by simp
      inv_val := by simp }
  map_one' := Units.ext (by simp)
  map_mul' x y := Units.ext (by simp)

@[simp] theorem internalSemiMatrixDiagonalVal (d : ι → Fˣ) :
    (↑(internalSemiMatrixDiagonal d) : Matrix ι ι F) = Matrix.diagonal (fun i => (d i : F)) := rfl

theorem internalSemiMatrixDiagonal_injective :
    Function.Injective (internalSemiMatrixDiagonal (ι:=ι) (F:=F)) := by
  intro a b eq
  funext i
  apply Units.ext
  have atI := congrArg (fun M : GL ι F => (M : Matrix ι ι F) i i) eq
  simpa only [internalSemiMatrixDiagonalVal,Matrix.diagonal_apply_eq] using atI

private def internalSemiFirstAxis (first : ι) : Fˣ →* (ι → Fˣ) where
  toFun a i := if i=first then a else 1
  map_one' := by funext i; simp
  map_mul' a b := by funext i; by_cases eq : i=first <;> simp [eq]

def internalSemiGLFirstEntry (first : ι) : Fˣ →* GL ι F :=
  internalSemiMatrixDiagonal.comp (internalSemiFirstAxis first)

@[simp] theorem internalSemiGLFirstEntryDet (first : ι) (a : Fˣ) :
    GeneralLinearGroup.det (internalSemiGLFirstEntry first a) = a := by
  apply Units.ext
  change (diagonal (fun i => (↑((internalSemiFirstAxis first) a i) : F))).det = (a : F)
  rw [Matrix.det_diagonal]
  simp [internalSemiFirstAxis,apply_ite]

abbrev InternalSemiSL : Subgroup (GL ι F) := (GeneralLinearGroup.det : GL ι F →* Fˣ).ker

abbrev InternalSemiGLFirstDiagonal (first : ι) : Subgroup (GL ι F) := (internalSemiGLFirstEntry first).range

noncomputable def internalSemiGLFirstDiagonalAsUnits (first : ι) :
    Fˣ ≃* InternalSemiGLFirstDiagonal (F:=F) first :=
  MonoidHom.ofInjective (fun a b h => by
    simpa only [internalSemiGLFirstEntryDet] using congrArg GeneralLinearGroup.det h)

theorem internalSemiGLFactors (first : ι) :
    (InternalSemiSL (ι:=ι) (F:=F)).Normal ∧
    InternalSemiSL ⊓ InternalSemiGLFirstDiagonal (F:=F) first = ⊥ ∧
    ∀ A : GL ι F, ∃ n : InternalSemiSL (ι:=ι) (F:=F), ∃ d : InternalSemiGLFirstDiagonal (F:=F) first,
      (n : GL ι F) * (d : GL ι F) = A := by
  refine ⟨inferInstance,le_antisymm ?_ bot_le,fun A => ?_⟩
  · intro A h
    have hd : A ∈ (internalSemiGLFirstEntry first).range := h.2
    obtain ⟨a,rfl⟩ := hd
    have aOne : a=1 := (internalSemiGLFirstEntryDet first a).symm.trans (MonoidHom.mem_ker.mp h.1)
    exact Subgroup.mem_bot.mpr (aOne ▸ map_one _)
  · let d := internalSemiGLFirstEntry first (GeneralLinearGroup.det A)
    have nd : A*d⁻¹ ∈ InternalSemiSL := by
      apply MonoidHom.mem_ker.mpr
      rw [map_mul,map_inv,internalSemiGLFirstEntryDet,mul_inv_cancel]
    exact ⟨⟨A*d⁻¹,nd⟩,⟨d,⟨_,rfl⟩⟩,inv_mul_cancel_right A d⟩

theorem internalSemiGLConjugationEntry (first : ι) (a : Fˣ) (X : Matrix ι ι F) (i j : ι) :
    ((↑(internalSemiGLFirstEntry first a) : Matrix ι ι F)*X*
      (↑((internalSemiGLFirstEntry first a)⁻¹) : Matrix ι ι F)) i j =
      (if i=first then (a : F) else 1) * X i j * (if j=first then (↑a⁻¹ : F) else 1) := by
  change ((Matrix.diagonal (fun k => (↑((internalSemiFirstAxis first) a k) : F)))*X*
    Matrix.diagonal (fun k => (↑(((internalSemiFirstAxis first) a k)⁻¹) : F))) i j = _
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
  by_cases hi : i=first <;> by_cases hj : j=first <;> simp [internalSemiFirstAxis,hi,hj]

theorem internalSemiGLConjugationCorner (first : ι) (a : Fˣ) (X : Matrix ι ι F) :
    ((↑(internalSemiGLFirstEntry first a) : Matrix ι ι F)*X*
      (↑((internalSemiGLFirstEntry first a)⁻¹) : Matrix ι ι F)) first first = X first first := by
  rw [internalSemiGLConjugationEntry]
  simp only [ite_true]
  rw [mul_comm (a : F) (X first first),mul_assoc,Units.mul_inv,mul_one]

variable [LinearOrder ι]

def internalSemiUpperTriangular : Subgroup (GL ι F) where
  carrier := {A | (A : Matrix ι ι F).IsUpperTriangular}
  one_mem' := Matrix.blockTriangular_one
  mul_mem' {A B} hA hB := Matrix.BlockTriangular.mul hA hB
  inv_mem' {A} hA := by
    change (↑A⁻¹ : Matrix ι ι F).IsUpperTriangular
    rw [GeneralLinearGroup.coe_inv]
    let : Invertible (A : Matrix ι ι F) := A.invertible
    exact Matrix.blockTriangular_inv_of_blockTriangular hA

private theorem internalSemiUpperDiagNonzero (A : internalSemiUpperTriangular (ι:=ι) (F:=F)) (i : ι) :
    (A.val : Matrix ι ι F) i i ≠ 0 :=
  (A.property.det_ne_zero_iff.mp A.val.det_ne_zero) i

theorem internalSemiUpperDiagMul (A B : internalSemiUpperTriangular (ι:=ι) (F:=F)) (i : ι) :
    ((A.val : Matrix ι ι F)*(B.val : Matrix ι ι F)) i i =
      (A.val : Matrix ι ι F) i i * (B.val : Matrix ι ι F) i i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro j _ ne
    rcases lt_or_gt_of_ne ne with lt|lt
    · rw [A.property lt,zero_mul]
    · rw [B.property lt,mul_zero]
  · simp

def internalSemiUpperDiagUnit : internalSemiUpperTriangular (ι:=ι) (F:=F) →* (ι → Fˣ) where
  toFun A i := Units.mk0 ((A.val : Matrix ι ι F) i i) (internalSemiUpperDiagNonzero A i)
  map_one' := by
    funext i
    apply Units.ext
    exact Matrix.one_apply_eq i
  map_mul' A B := by
    funext i
    exact Units.ext (internalSemiUpperDiagMul A B i)

def internalSemiUpperEmbedDiag : (ι → Fˣ) →* internalSemiUpperTriangular (ι:=ι) (F:=F) :=
  internalSemiMatrixDiagonal.codRestrict _ (fun d => Matrix.blockTriangular_diagonal fun i => (d i : F))

@[simp] theorem internalSemiUpperEmbedDiag_retract (d : ι → Fˣ) :
    internalSemiUpperDiagUnit (internalSemiUpperEmbedDiag d)=d := by
  funext i
  exact Units.ext (Matrix.diagonal_apply_eq _ _)

def internalSemiUpperRetraction :
    internalSemiUpperTriangular (ι:=ι) (F:=F) →* internalSemiUpperTriangular (ι:=ι) (F:=F) :=
  internalSemiUpperEmbedDiag.comp internalSemiUpperDiagUnit

abbrev InternalSemiUpperDiagonal := (internalSemiUpperEmbedDiag (ι:=ι) (F:=F)).range

theorem internalSemiUpperRetractionProps :
    (∀ A : internalSemiUpperTriangular (ι:=ι) (F:=F), internalSemiUpperRetraction (internalSemiUpperRetraction A)=
      internalSemiUpperRetraction A) ∧
    internalSemiUpperRetraction.range = InternalSemiUpperDiagonal (ι:=ι) (F:=F) ∧
    (∀ A : internalSemiUpperTriangular (ι:=ι) (F:=F), A ∈ internalSemiUpperRetraction.ker ↔
      ∀ i, (A.val : Matrix ι ι F) i i = 1) := by
  refine ⟨?_,?_,?_⟩
  · intro A
    change internalSemiUpperEmbedDiag (internalSemiUpperDiagUnit (internalSemiUpperEmbedDiag
      (internalSemiUpperDiagUnit A))) = _
    rw [internalSemiUpperEmbedDiag_retract]
    rfl
  · ext A
    constructor
    · rintro ⟨B,rfl⟩
      exact ⟨internalSemiUpperDiagUnit B,rfl⟩
    · rintro ⟨d,rfl⟩
      exact ⟨internalSemiUpperEmbedDiag d,by simp [internalSemiUpperRetraction]⟩
  · intro A
    rw [MonoidHom.mem_ker]
    constructor
    · intro h i
      have eq := congrArg internalSemiUpperDiagUnit h
      change internalSemiUpperDiagUnit (internalSemiUpperEmbedDiag (internalSemiUpperDiagUnit A)) = _ at eq
      rw [internalSemiUpperEmbedDiag_retract,map_one] at eq
      exact congrArg (fun d : ι → Fˣ => (d i : F)) eq
    · intro h
      have eq : internalSemiUpperDiagUnit A = 1 := funext (fun i => Units.ext (h i))
      change internalSemiUpperEmbedDiag (internalSemiUpperDiagUnit A) = 1
      rw [eq,map_one]

end NamedMatrixExamples

end

section

section NamedSymmetricExamples

open Subgroup Equiv Equiv.Perm
open Arche.Lessons.Homomorphisms.Automorphisms
open Arche.Lessons.Homomorphisms.SimpleGroups

private theorem internalSemiNamedZpowersOfInvolution {G : Type*} [Group G] {x : G} (p : x*x=1) (h : x≠1)
    (y : G) : y ∈ zpowers x ↔ y=1 ∨ y=x := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have oo : orderOf x=2 := orderOf_eq_prime (by simpa only [pow_two] using p) h
  constructor
  · intro hm
    have finite : IsOfFinOrder x := orderOf_pos_iff.mp (by omega)
    obtain ⟨k,hk,eq⟩ := Finset.mem_image.mp (finite.mem_zpowers_iff_mem_range_orderOf.mp hm)
    have bound : k < 2 := by simpa only [Finset.mem_range,oo] using hk
    interval_cases k
    · exact Or.inl (by simpa using eq.symm)
    · exact Or.inr (by simpa using eq.symm)
  · rintro (eq|eq)
    · exact eq ▸ (zpowers x).one_mem
    · exact eq ▸ mem_zpowers x

variable {α : Type*} [Fintype α] [DecidableEq α]

abbrev InternalSemiTransposition (a b : α) := zpowers (Equiv.swap a b)

omit [Fintype α] in
private theorem internalSemiTranspositionOrder {a b : α} (distinct : a≠b) : orderOf (Equiv.swap a b)=2 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact orderOf_eq_prime (by simp [pow_two]) ((not_congr swap_eq_one_iff).mpr distinct)

theorem internalSemiSymmetricAlternatingComplement {a b : α} (distinct : a≠b) :
    (alternatingGroup α).IsComplement' (InternalSemiTransposition a b) := by
  let : Nontrivial α := ⟨a,b,distinct⟩
  apply isComplement'_of_card_mul_and_disjoint
  · rw [Nat.card_zpowers,internalSemiTranspositionOrder distinct,mul_comm,two_mul_nat_card_alternatingGroup]
  · rw [disjoint_iff_inf_le]
    intro x h
    have odd : Equiv.swap a b ∉ alternatingGroup α := by
      rw [mem_alternatingGroup,sign_swap distinct]
      decide
    rcases (internalSemiNamedZpowersOfInvolution (swap_mul_self a b) ((not_congr swap_eq_one_iff).mpr distinct) x).mp h.2 with eq|eq
    · exact Subgroup.mem_bot.mpr eq
    · exact (odd (eq ▸ h.1)).elim

noncomputable def internalSemiSymmetricSplit {a b : α} (distinct : a≠b) :
    (alternatingGroup α ⋊[internalConjugationAction (alternatingGroup α)
      (InternalSemiTransposition a b)] InternalSemiTransposition a b) ≃* Equiv.Perm α :=
  internalSemidirectByMoving _ _
    (internalSemiNamedComplementSurjective (internalSemiSymmetricAlternatingComplement distinct))
    (disjoint_iff_inf_le.mp (internalSemiSymmetricAlternatingComplement distinct).disjoint |> fun h => le_antisymm h bot_le)

omit [Fintype α] in
theorem internalSemiTranspositionNotNormal {a b c : α} (ab : a≠b) (ac : a≠c) (bc : b≠c) :
    ¬ (InternalSemiTransposition a b).Normal := by
  intro normal
  have conj := normal.conj_mem (Equiv.swap a b) (mem_zpowers _) (Equiv.swap a c)
  rw [← swap_apply_apply,Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne ab.symm bc] at conj
  have options := (internalSemiNamedZpowersOfInvolution (swap_mul_self a b) ((not_congr swap_eq_one_iff).mpr ab)
    (Equiv.swap c b)).mp conj
  rcases options with eq|eq
  · exact bc.symm (swap_eq_one_iff.mp eq)
  · have atA := congrArg (fun p : Equiv.Perm α => p a) eq
    rw [Equiv.swap_apply_of_ne_of_ne ac ab,Equiv.swap_apply_left] at atA
    exact ab atA

abbrev InternalSemiS4 := Equiv.Perm (Fin 4)

private def internalSemiS4Y (j : Fin 3) : InternalSemiS4 :=
  ![Equiv.swap 0 3 * Equiv.swap 1 2,Equiv.swap 0 2 * Equiv.swap 1 3,Equiv.swap 0 1 * Equiv.swap 2 3] j

abbrev InternalSemiS4Klein := simpleExamplesS4Klein

private def internalSemiS4KleinFinset : Finset InternalSemiS4 :=
  {1,internalSemiS4Y 2,internalSemiS4Y 1,internalSemiS4Y 0}

private instance internalSemiS4KleinMem : DecidablePred (· ∈ InternalSemiS4Klein) :=
  fun p => inferInstanceAs (Decidable (p ∈ internalSemiS4KleinFinset))

theorem internalSemiS4KleinSize : Nat.card InternalSemiS4Klein=4 :=
  Nat.card_eq_fintype_card.trans (by decide)

abbrev InternalSemiS4FixFour : Subgroup InternalSemiS4 := MulAction.stabilizer InternalSemiS4 (3 : Fin 4)

private instance internalSemiS4FixFourMem : DecidablePred (· ∈ InternalSemiS4FixFour) :=
  fun p => inferInstanceAs (Decidable (p (3 : Fin 4)=3))

theorem internalSemiS4FixFourSize : Nat.card InternalSemiS4FixFour=6 :=
  Nat.card_eq_fintype_card.trans (by decide)

instance internalSemiS4KleinNormal : InternalSemiS4Klein.Normal :=
  (simpleExamplesS4NormalList _).mpr (Or.inr (Or.inl rfl))

private theorem internalSemiS4KleinFixDisjoint : InternalSemiS4Klein ⊓ InternalSemiS4FixFour=⊥ := by
  apply le_antisymm ?_ bot_le
  intro p h
  exact Subgroup.mem_bot.mpr ((by decide : ∀ p : InternalSemiS4,
    p ∈ InternalSemiS4Klein → p (3 : Fin 4)=3 → p=1) p h.1 h.2)

theorem internalSemiS4KleinComplement : InternalSemiS4Klein.IsComplement' InternalSemiS4FixFour := by
  apply isComplement'_of_card_mul_and_disjoint
  · rw [internalSemiS4KleinSize,internalSemiS4FixFourSize,Nat.card_eq_fintype_card]
    decide
  · rw [disjoint_iff_inf_le,internalSemiS4KleinFixDisjoint]

noncomputable def internalSemiS4KleinSplit :
    (InternalSemiS4Klein ⋊[internalConjugationAction InternalSemiS4Klein InternalSemiS4FixFour]
      InternalSemiS4FixFour) ≃* InternalSemiS4 :=
  internalSemidirectByMoving _ _ (internalSemiNamedComplementSurjective internalSemiS4KleinComplement)
    internalSemiS4KleinFixDisjoint

private def internalSemiS4KleinNamed (j : Fin 3) : InternalSemiS4Klein :=
  ⟨internalSemiS4Y j,(by decide : ∀ k, internalSemiS4Y k ∈ InternalSemiS4Klein) j⟩

private theorem internalSemiS4YMovesFour (j : Fin 3) : internalSemiS4Y j 3=j.castSucc :=
  (by decide : ∀ j, internalSemiS4Y j 3=j.castSucc) j

private theorem internalSemiS4ConjugateByFix (p : InternalSemiS4FixFour) (j : Fin 3) :
    ((↑((internalConjugationAction InternalSemiS4Klein InternalSemiS4FixFour p)
       (internalSemiS4KleinNamed j)) : InternalSemiS4) (3 : Fin 4)) = (p : InternalSemiS4) j.castSucc := by
  have fixed : (p : InternalSemiS4) 3=3 := p.property
  have invFixed : (p : InternalSemiS4)⁻¹ (3 : Fin 4)=3 :=
    ((p : InternalSemiS4).symm_apply_eq).mpr fixed.symm
  change ((p : InternalSemiS4) * internalSemiS4Y j * (p : InternalSemiS4)⁻¹) 3 = _
  simp only [Equiv.Perm.mul_apply,invFixed,internalSemiS4YMovesFour]

theorem internalSemiS4ConjugationRelabel (p : InternalSemiS4FixFour) (j k : Fin 3)
    (pk : (p : InternalSemiS4) j.castSucc=k.castSucc) :
    (internalConjugationAction InternalSemiS4Klein InternalSemiS4FixFour p)
      (internalSemiS4KleinNamed j)=internalSemiS4KleinNamed k := by
  apply Subtype.ext
  have result := (by decide : ∀ (v : InternalSemiS4) (j k : Fin 3), v 3=3 → v j.castSucc=k.castSucc →
    v * internalSemiS4Y j * v⁻¹ = internalSemiS4Y k) (p : InternalSemiS4) j k p.property pk
  exact result

private theorem internalSemiS4ActionInjective :
    Function.Injective (internalConjugationAction InternalSemiS4Klein InternalSemiS4FixFour) := by
  intro p q eq
  apply Subtype.ext
  apply Equiv.ext
  intro i
  induction i using Fin.lastCases with
  | last => exact p.property.trans q.property.symm
  | cast j =>
    have e := congrArg (fun f : MulAut InternalSemiS4Klein =>
      ((↑(f (internalSemiS4KleinNamed j)) : InternalSemiS4) (3 : Fin 4))) eq
    simpa only [internalSemiS4ConjugateByFix] using e

private def internalSemiS4KleinFromCoordinates : AutomorphismsV4 →* InternalSemiS4Klein where
  toFun x := ⟨internalSemiS4Y 0^x.toAdd.1.val * internalSemiS4Y 1^x.toAdd.2.val,
    (by decide : ∀ x : AutomorphismsV4,
      internalSemiS4Y 0^x.toAdd.1.val * internalSemiS4Y 1^x.toAdd.2.val ∈ InternalSemiS4Klein) x⟩
  map_one' := Subtype.ext (by decide)
  map_mul' x y := Subtype.ext ((by decide : ∀ x y : AutomorphismsV4,
    internalSemiS4Y 0^(x*y).toAdd.1.val * internalSemiS4Y 1^(x*y).toAdd.2.val =
      (internalSemiS4Y 0^x.toAdd.1.val * internalSemiS4Y 1^x.toAdd.2.val) *
      (internalSemiS4Y 0^y.toAdd.1.val * internalSemiS4Y 1^y.toAdd.2.val)) x y)

noncomputable def internalSemiS4KleinIsoV4 : AutomorphismsV4 ≃* InternalSemiS4Klein :=
  MulEquiv.ofBijective internalSemiS4KleinFromCoordinates
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by decide,by decide⟩)

noncomputable def internalSemiS4FixFourAsAllAut : InternalSemiS4FixFour ≃* MulAut InternalSemiS4Klein := by
  let e := (MulAut.congr internalSemiS4KleinIsoV4).symm.toEquiv.trans automorphismsV4ByTable.toEquiv
  let : Fintype (MulAut InternalSemiS4Klein) := Fintype.ofEquiv _ e.symm
  apply MulEquiv.ofBijective (internalConjugationAction InternalSemiS4Klein InternalSemiS4FixFour)
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨internalSemiS4ActionInjective,?_⟩
  rw [Fintype.card_congr e]
  decide

noncomputable def internalSemiS4AsHolomorph :
    (InternalSemiS4Klein ⋊[MonoidHom.id (MulAut InternalSemiS4Klein)] MulAut InternalSemiS4Klein) ≃*
      InternalSemiS4 :=
  (SemidirectProduct.congr (MulEquiv.refl _) internalSemiS4FixFourAsAllAut (fun _ => rfl)).symm.trans
    internalSemiS4KleinSplit

end NamedSymmetricExamples

end

section

section NamedAlternatingAndDihedral

open Subgroup Equiv
open Arche.Lessons.Homomorphisms.Automorphisms
open Arche.Lessons.Homomorphisms.CharacteristicSubgroups
open scoped Pointwise

abbrev InternalSemiA4 := alternatingGroup (Fin 4)

abbrev InternalSemiA4Klein := InternalSemiS4Klein.subgroupOf InternalSemiA4
abbrev InternalSemiA4CyclePart := InternalSemiS4FixFour.subgroupOf InternalSemiA4

private theorem internalSemiKleinInA4 : InternalSemiS4Klein ≤ InternalSemiA4 :=
  (by decide : ∀ p : InternalSemiS4, p ∈ InternalSemiS4Klein → Equiv.Perm.sign p=1)

private theorem internalSemiA4Factorises : internalFactorises InternalSemiA4Klein InternalSemiA4CyclePart := by
  intro a
  have visible := internalIntermediateProduct InternalSemiS4Klein InternalSemiS4FixFour
    (internalSemiNamedComplementSurjective internalSemiS4KleinComplement) internalSemiKleinInA4
  have mem : (a : InternalSemiS4) ∈ (InternalSemiS4Klein : Set InternalSemiS4)*
      (↑(InternalSemiS4FixFour ⊓ InternalSemiA4) : Set InternalSemiS4) := visible.symm ▸ a.property
  obtain ⟨v,hv,c,hc,eq⟩ := Set.mem_mul.mp mem
  exact ⟨⟨⟨v,internalSemiKleinInA4 hv⟩,hv⟩,⟨⟨c,hc.2⟩,hc.1⟩,Subtype.ext eq⟩

private theorem internalSemiA4Meet : InternalSemiA4Klein ⊓ InternalSemiA4CyclePart=⊥ := by
  apply le_antisymm ?_ bot_le
  intro a hx
  have meet : (a : InternalSemiS4) ∈ InternalSemiS4Klein ⊓ InternalSemiS4FixFour := ⟨hx.1,hx.2⟩
  rw [internalSemiS4KleinFixDisjoint] at meet
  exact Subgroup.mem_bot.mpr (Subtype.ext (Subgroup.mem_bot.mp meet))

def internalSemiA4C : InternalSemiA4 :=
  ⟨(Equiv.swap 0 1 : InternalSemiS4)*Equiv.swap 1 2,Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩

private instance internalSemiA4CyclePartMem : DecidablePred (· ∈ InternalSemiA4CyclePart) :=
  fun p => inferInstanceAs (Decidable ((p : InternalSemiS4) (3 : Fin 4)=3))

theorem internalSemiA4CycleOrder : orderOf internalSemiA4C=3 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact orderOf_eq_prime (by decide) (by decide)

theorem internalSemiA4CyclePartIsCyclic : InternalSemiA4CyclePart=zpowers internalSemiA4C := by
  symm
  apply Subgroup.eq_of_le_of_card_ge (zpowers_le.mpr (by decide))
  rw [Nat.card_zpowers,internalSemiA4CycleOrder,Nat.card_eq_fintype_card]
  decide

private def internalSemiA4Y (j : Fin 3) : InternalSemiA4Klein :=
  ⟨⟨internalSemiS4Y j,internalSemiKleinInA4 (internalSemiS4KleinNamed j).property⟩,
    (internalSemiS4KleinNamed j).property⟩

private def internalSemiA4CycleElt : InternalSemiA4CyclePart := ⟨internalSemiA4C,by decide⟩

theorem internalSemiA4NamedCycleAction (j : Fin 3) :
    internalConjugationAction InternalSemiA4Klein InternalSemiA4CyclePart internalSemiA4CycleElt
      (internalSemiA4Y j) = internalSemiA4Y (j+1) := by
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun x : InternalSemiS4Klein => (x : InternalSemiS4)) (internalSemiS4ConjugationRelabel
    ⟨(internalSemiA4C : InternalSemiS4),internalSemiA4CycleElt.property⟩
    j (j+1) ((by decide : ∀ l : Fin 3, (internalSemiA4C : InternalSemiS4) l.castSucc=(l+1).castSucc) j))

noncomputable def internalSemiA4KleinSplit :
    (InternalSemiA4Klein ⋊[internalConjugationAction InternalSemiA4Klein InternalSemiA4CyclePart]
      InternalSemiA4CyclePart) ≃* InternalSemiA4 :=
  internalSemidirectByMoving _ _ internalSemiA4Factorises internalSemiA4Meet

abbrev InternalSemiD4 := AutomorphismsD4
private abbrev internalSemiD4r := automorphismsD4r
private abbrev internalSemiD4s := automorphismsD4s

abbrev InternalSemiD4R := characteristicD4Rotations
abbrev InternalSemiD4V := characteristicD4K₂
abbrev InternalSemiD4H := characteristicD4Reflection

private instance internalSemiD4RMem : DecidablePred (· ∈ InternalSemiD4R) :=
  fun x => inferInstanceAs (Decidable (x ∈ ({1,internalSemiD4r,internalSemiD4r^2,internalSemiD4r^3} : Finset InternalSemiD4)))
private instance internalSemiD4VMem : DecidablePred (· ∈ InternalSemiD4V) :=
  fun x => inferInstanceAs (Decidable (x ∈ ({1,internalSemiD4r^2,internalSemiD4r*internalSemiD4s,
    internalSemiD4r^3*internalSemiD4s} : Finset InternalSemiD4)))
private instance internalSemiD4HMem : DecidablePred (· ∈ InternalSemiD4H) :=
  fun x => inferInstanceAs (Decidable (x ∈ ({1,internalSemiD4s} : Finset InternalSemiD4)))

private theorem internalSemiD4RCount : Nat.card InternalSemiD4R=4 := Nat.card_eq_fintype_card.trans (by decide)
private theorem internalSemiD4VCount : Nat.card InternalSemiD4V=4 := Nat.card_eq_fintype_card.trans (by decide)
private theorem internalSemiD4HCount : Nat.card InternalSemiD4H=2 := Nat.card_eq_fintype_card.trans (by decide)
private theorem internalSemiD4Count : Nat.card InternalSemiD4=8 := Nat.card_eq_fintype_card.trans (by decide)

private theorem internalSemiD4IndexTwo (H : Subgroup InternalSemiD4) (count : Nat.card H=4) : H.index=2 := by
  have equation := Subgroup.card_mul_index H
  rw [count,internalSemiD4Count] at equation
  omega

private instance internalSemiD4RNormal : InternalSemiD4R.Normal :=
  normal_of_index_eq_two (internalSemiD4IndexTwo _ internalSemiD4RCount)
private instance internalSemiD4VNormal : InternalSemiD4V.Normal :=
  normal_of_index_eq_two (internalSemiD4IndexTwo _ internalSemiD4VCount)

private theorem internalSemiD4RMeet : InternalSemiD4R ⊓ InternalSemiD4H=⊥ := by
  apply le_antisymm ?_ bot_le
  intro x hx
  exact Subgroup.mem_bot.mpr ((by decide : ∀ x : InternalSemiD4,
    x∈InternalSemiD4R → x∈InternalSemiD4H → x=1) x hx.1 hx.2)
private theorem internalSemiD4VMeet : InternalSemiD4V ⊓ InternalSemiD4H=⊥ := by
  apply le_antisymm ?_ bot_le
  intro x hx
  exact Subgroup.mem_bot.mpr ((by decide : ∀ x : InternalSemiD4,
    x∈InternalSemiD4V → x∈InternalSemiD4H → x=1) x hx.1 hx.2)

noncomputable def internalSemiD4RotationSplit :
    (InternalSemiD4R ⋊[internalConjugationAction InternalSemiD4R InternalSemiD4H] InternalSemiD4H) ≃*
      InternalSemiD4 := by
  have comp : InternalSemiD4R.IsComplement' InternalSemiD4H := isComplement'_of_card_mul_and_disjoint
    (by rw [internalSemiD4RCount,internalSemiD4HCount,internalSemiD4Count])
    (disjoint_iff_inf_le.mpr (internalSemiD4RMeet ▸ le_rfl))
  exact internalSemidirectByMoving _ _ (internalSemiNamedComplementSurjective comp) internalSemiD4RMeet

noncomputable def internalSemiD4KleinSplit :
    (InternalSemiD4V ⋊[internalConjugationAction InternalSemiD4V InternalSemiD4H] InternalSemiD4H) ≃*
      InternalSemiD4 := by
  have comp : InternalSemiD4V.IsComplement' InternalSemiD4H := isComplement'_of_card_mul_and_disjoint
    (by rw [internalSemiD4VCount,internalSemiD4HCount,internalSemiD4Count])
    (disjoint_iff_inf_le.mpr (internalSemiD4VMeet ▸ le_rfl))
  exact internalSemidirectByMoving _ _ (internalSemiNamedComplementSurjective comp) internalSemiD4VMeet

theorem internalSemiD4Actions :
    (∀ x : InternalSemiD4, x∈InternalSemiD4R → internalSemiD4s*x*internalSemiD4s⁻¹=x⁻¹) ∧
    internalSemiD4s*internalSemiD4r^2*internalSemiD4s⁻¹=internalSemiD4r^2 ∧
    internalSemiD4s*(internalSemiD4r*internalSemiD4s)*internalSemiD4s⁻¹=internalSemiD4r^3*internalSemiD4s ∧
    internalSemiD4s*(internalSemiD4r^3*internalSemiD4s)*internalSemiD4s⁻¹=internalSemiD4r*internalSemiD4s := by
  decide

private def internalSemiSquareR : InternalSemiS4 := Equiv.swap 0 1*Equiv.swap 1 2*Equiv.swap 2 3
private def internalSemiSquareS : InternalSemiS4 := Equiv.swap 1 3

private def internalSemiD4ToSquareWord : InternalSemiD4 → InternalSemiS4
  | .r i => internalSemiSquareR^i.val
  | .sr i => internalSemiSquareS*internalSemiSquareR^i.val

def internalSemiD4ToSquare : InternalSemiD4 →* InternalSemiS4 where
  toFun := internalSemiD4ToSquareWord
  map_one' := by decide
  map_mul' x y := (by decide : ∀ x y : InternalSemiD4,
    internalSemiD4ToSquareWord (x*y)=internalSemiD4ToSquareWord x*internalSemiD4ToSquareWord y) x y

theorem internalSemiD4NamedSquarePermutations :
    Function.Injective internalSemiD4ToSquare ∧
    internalSemiD4ToSquare (internalSemiD4r*internalSemiD4s)=Equiv.swap 0 1*Equiv.swap 2 3 ∧
    internalSemiD4ToSquare (internalSemiD4r^2)=Equiv.swap 0 2*Equiv.swap 1 3 ∧
    internalSemiD4ToSquare (internalSemiD4r^2*internalSemiD4s)=Equiv.swap 0 2 ∧
    internalSemiD4ToSquare (internalSemiD4r^3*internalSemiD4s)=Equiv.swap 0 3*Equiv.swap 1 2 := by decide

end NamedAlternatingAndDihedral

end

section

section NamedOrthogonalExample

open Matrix Subgroup
attribute [local instance] starRingOfComm

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev InternalSemiO (ι : Type*) [Fintype ι] [DecidableEq ι] := Matrix.orthogonalGroup ι ℝ

def internalSemiODet : InternalSemiO ι →* ℝ :=
  Matrix.detMonoidHom.comp (Matrix.orthogonalGroup ι ℝ).subtype

abbrev InternalSemiSO : Subgroup (InternalSemiO ι) := internalSemiODet.ker

private theorem internalSemiODetValue (A : InternalSemiO ι) :
    internalSemiODet A=1 ∨ internalSemiODet A=-1 := by
  have ortho := (Matrix.mem_orthogonalGroup_iff ι ℝ).mp A.property
  have eq := congrArg Matrix.det ortho
  change (A.val * A.valᵀ).det=(1 : Matrix ι ι ℝ).det at eq
  rw [Matrix.det_mul,Matrix.det_transpose,Matrix.det_one] at eq
  change A.val.det=1 ∨ A.val.det=-1
  have factored : (A.val.det-1)*(A.val.det+1)=0 := by nlinarith
  rcases mul_eq_zero.mp factored with h|h
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

private def internalSemiOSign (i j : ι) : ℝ := if j=i then -1 else 1

def internalSemiOReflection (i : ι) : InternalSemiO ι :=
  ⟨Matrix.diagonal (internalSemiOSign i), (Matrix.mem_orthogonalGroup_iff ι ℝ).mpr (by
    rw [Matrix.diagonal_transpose,Matrix.diagonal_mul_diagonal,Matrix.diagonal_eq_one]
    funext j
    by_cases h : j=i <;> simp [internalSemiOSign,h])⟩

private theorem internalSemiOReflectionSquare (i : ι) :
    internalSemiOReflection i * internalSemiOReflection i=1 :=
  Subtype.ext (by
    change Matrix.diagonal (internalSemiOSign i)*Matrix.diagonal (internalSemiOSign i)=1
    rw [Matrix.diagonal_mul_diagonal,Matrix.diagonal_eq_one]
    funext j
    by_cases h : j=i <;> simp [internalSemiOSign,h])

@[simp] theorem internalSemiOReflectionDet (i : ι) : internalSemiODet (internalSemiOReflection i)=-1 := by
  change (Matrix.diagonal (internalSemiOSign i)).det=(-1 : ℝ)
  rw [Matrix.det_diagonal]
  simp [internalSemiOSign]

def internalSemiOSwap (i j : ι) : InternalSemiO ι :=
  ⟨Matrix.swap ℝ i j,(Matrix.mem_orthogonalGroup_iff ι ℝ).mpr (by
    rw [Matrix.transpose_swap,Matrix.swap_mul_self])⟩

private theorem internalSemiOSwapSquare (i j : ι) : internalSemiOSwap i j * internalSemiOSwap i j=1 :=
  Subtype.ext (Matrix.swap_mul_self i j)

def internalSemiOQuarterTurn (i j : ι) : InternalSemiO ι := internalSemiOSwap i j * internalSemiOReflection i

theorem internalSemiOQuarterTurnConjugates (i j : ι) :
    internalSemiOQuarterTurn i j * internalSemiOReflection i * (internalSemiOQuarterTurn i j)⁻¹ =
      internalSemiOReflection j := by
  have hInv : (internalSemiOSwap i j)⁻¹=internalSemiOSwap i j :=
    mul_eq_one_iff_inv_eq.mp (internalSemiOSwapSquare i j)
  have rInv : (internalSemiOReflection i)⁻¹=internalSemiOReflection i :=
    mul_eq_one_iff_inv_eq.mp (internalSemiOReflectionSquare i)
  unfold internalSemiOQuarterTurn
  rw [_root_.mul_inv_rev,hInv,rInv]
  have simplify : internalSemiOSwap i j * internalSemiOReflection i * internalSemiOReflection i *
      (internalSemiOReflection i * internalSemiOSwap i j) =
        internalSemiOSwap i j * internalSemiOReflection i * internalSemiOSwap i j := by
    rw [mul_assoc (internalSemiOSwap i j),internalSemiOReflectionSquare,mul_one,mul_assoc]
  rw [simplify]
  apply (mul_right_inj (a := internalSemiOSwap i j)).mp
  rw [← mul_assoc,← mul_assoc,internalSemiOSwapSquare,one_mul]
  apply Subtype.ext
  change Matrix.diagonal (internalSemiOSign i)*Matrix.swap ℝ i j=
    Matrix.swap ℝ i j*Matrix.diagonal (internalSemiOSign j)
  ext a b
  rw [Matrix.diagonal_mul,Matrix.mul_diagonal]
  by_cases aEq : a=i
  · subst a
    by_cases bEq : b=j
    · subst b; simp [internalSemiOSign]
    · have off : Matrix.swap ℝ i j i b=0 := by
        have h := Matrix.swap_mul_apply_left i j b (1 : Matrix ι ι ℝ)
        rw [Matrix.mul_one,Matrix.one_apply_ne (Ne.symm bEq)] at h
        exact h
      simp [off]
  · by_cases bEq : b=j
    · subst b
      have off : Matrix.swap ℝ i j a j=0 := by
        have h := Matrix.mul_swap_apply_right i j a (1 : Matrix ι ι ℝ)
        rw [Matrix.one_mul,Matrix.one_apply_ne aEq] at h
        exact h
      simp [off]
    · simp [internalSemiOSign,aEq,bEq]

private def internalSemiONegIdentity : InternalSemiO ι :=
  ⟨Matrix.diagonal (fun _ => (-1 : ℝ)), (Matrix.mem_orthogonalGroup_iff ι ℝ).mpr (by
    simp)⟩

private theorem internalSemiONegIdentitySquare :
    (internalSemiONegIdentity : InternalSemiO ι)*internalSemiONegIdentity=1 := by
  apply Subtype.ext
  change Matrix.diagonal (fun _ : ι => (-1 : ℝ))*Matrix.diagonal (fun _ : ι => (-1 : ℝ))=1
  simp

private theorem internalSemiONegIdentityDet :
    internalSemiODet (internalSemiONegIdentity : InternalSemiO ι)=(-1 : ℝ)^Fintype.card ι := by
  change (Matrix.diagonal (fun _ : ι => (-1 : ℝ))).det=(-1 : ℝ)^Fintype.card ι
  rw [Matrix.det_diagonal,Finset.prod_const,Finset.card_univ]

private theorem internalSemiONegIdentityCentral :
    (internalSemiONegIdentity : InternalSemiO ι) ∈ Subgroup.center (InternalSemiO ι) := by
  apply Subgroup.mem_center_iff.mpr
  intro A
  apply Subtype.ext
  change A.val*Matrix.diagonal (fun _ => (-1 : ℝ))=Matrix.diagonal (fun _ => (-1 : ℝ))*A.val
  ext i j
  simp [mul_comm]

theorem internalSemiOCentreExact (first : ι) (A : InternalSemiO ι) :
    A ∈ Subgroup.center (InternalSemiO ι) ↔ A=1 ∨ A=internalSemiONegIdentity := by
  constructor
  · intro central
    have comm := Subgroup.mem_center_iff.mp central
    have off {i j : ι} (distinct : i≠j) : A.val i j=0 := by
      have eq := congrArg (fun M : InternalSemiO ι => M.val i j) (comm (internalSemiOReflection i))
      change (Matrix.diagonal (internalSemiOSign i)*A.val) i j =
        (A.val*Matrix.diagonal (internalSemiOSign i)) i j at eq
      rw [Matrix.diagonal_mul,Matrix.mul_diagonal] at eq
      simp only [internalSemiOSign,ite_true,ite_eq_right distinct.symm] at eq
      linarith
    have diag (i : ι) : A.val i i=A.val first first := by
      have eq := congrArg (fun M : InternalSemiO ι => M.val first i) (comm (internalSemiOSwap first i))
      change (Matrix.swap ℝ first i*A.val) first i=(A.val*Matrix.swap ℝ first i) first i at eq
      simpa only [Matrix.swap_mul_apply_left,Matrix.mul_swap_apply_right] using eq
    have asDiag : A.val=Matrix.diagonal (fun _ => A.val first first) := by
      ext i j
      by_cases eq : i=j
      · subst j; simpa using diag i
      · rw [off eq,Matrix.diagonal_apply_ne _ eq]
    have ortho := (Matrix.mem_orthogonalGroup_iff ι ℝ).mp A.property
    change A.val*A.valᵀ=1 at ortho
    rw [asDiag,Matrix.diagonal_transpose,Matrix.diagonal_mul_diagonal,Matrix.diagonal_eq_one] at ortho
    have sq := congrFun ortho first
    change A.val first first * A.val first first=1 at sq
    have opts : A.val first first=1 ∨ A.val first first=-1 := by
      have factored : (A.val first first-1)*(A.val first first+1)=0 := by nlinarith
      rcases mul_eq_zero.mp factored with h|h
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    rcases opts with h|h
    · apply Or.inl; apply Subtype.ext
      change A.val=(1 : Matrix ι ι ℝ)
      simpa only [h,Matrix.diagonal_one] using asDiag
    · apply Or.inr; apply Subtype.ext
      change A.val=Matrix.diagonal (fun _ => (-1 : ℝ))
      simpa only [h] using asDiag
  · rintro (eq|eq)
    · exact eq ▸ (Subgroup.center (InternalSemiO ι)).one_mem
    · exact eq ▸ internalSemiONegIdentityCentral

private theorem internalSemiOOrderTwoComplement (x : InternalSemiO ι)
    (square : x*x=1) (orientation : internalSemiODet x=-1) : InternalSemiSO.IsComplement' (zpowers x) := by
  have nonid : x≠1 := by
    intro eq
    rw [eq,map_one] at orientation
    norm_num at orientation
  have elem y := internalSemiNamedZpowersOfInvolution square nonid y
  apply isComplement'_of_disjoint_and_mul_eq_univ
  · rw [disjoint_iff_inf_le]
    intro y h
    rcases (elem y).mp h.2 with eq|eq
    · exact Subgroup.mem_bot.mpr eq
    · have bad : internalSemiODet y=1 := MonoidHom.mem_ker.mp h.1
      rw [eq,orientation] at bad
      norm_num at bad
  · ext y
    refine ⟨fun _ => Set.mem_univ _, fun _ => ?_⟩
    rcases internalSemiODetValue y with pos|neg
    · exact Set.mem_mul.mpr ⟨y,MonoidHom.mem_ker.mpr pos,1,(zpowers x).one_mem,mul_one _⟩
    · have good : y*x ∈ InternalSemiSO := by
        apply MonoidHom.mem_ker.mpr
        rw [map_mul,neg,orientation]
        norm_num
      exact Set.mem_mul.mpr ⟨y*x,good,x,mem_zpowers _, by rw [mul_assoc,square,mul_one]⟩

theorem internalSemiOReflectionComplement (first : ι) :
    InternalSemiSO.IsComplement' (zpowers (internalSemiOReflection first)) :=
  internalSemiOOrderTwoComplement _ (internalSemiOReflectionSquare first) (internalSemiOReflectionDet first)

noncomputable def internalSemiOByReflection (first : ι) :
    (InternalSemiSO ⋊[internalConjugationAction InternalSemiSO (zpowers (internalSemiOReflection first))]
       zpowers (internalSemiOReflection first)) ≃* InternalSemiO ι := by
  have comp := internalSemiOReflectionComplement first
  exact internalSemidirectByMoving _ _ (internalSemiNamedComplementSurjective comp)
    (disjoint_iff_inf_le.mp comp.disjoint |> fun h => le_antisymm h bot_le)

private theorem internalSemiNormalOrderTwoCentral {G : Type*} [Group G] (H : Subgroup G)
    (normal : H.Normal) (size : Nat.card H=2) : H ≤ Subgroup.center G := by
  obtain ⟨t,tNe,unique⟩ := (Nat.card_eq_two_iff' (1 : H)).mp size
  intro x hx
  apply Subgroup.mem_center_iff.mpr
  intro g
  by_cases id : x=1
  · simp [id]
  · have xT : (⟨x,hx⟩ : H)=t := unique _ (fun eq => id (congrArg Subtype.val eq))
    have yH : g*x*g⁻¹ ∈ H := normal.conj_mem x hx g
    have yT : (⟨g*x*g⁻¹,yH⟩ : H)=t := unique _ (by
      intro eq
      have bad := congrArg Subtype.val eq
      change g*x*g⁻¹=1 at bad
      exact id ((MulAut.conj g).map_eq_one_iff.mp bad))
    have eq := congrArg Subtype.val (yT.trans xT.symm)
    change g*x*g⁻¹=x at eq
    exact (by simpa [mul_assoc] using congrArg (·*g) eq)

theorem internalSemiOReflectionNotNormal (i j : ι) (distinct : i≠j) :
    ¬ (zpowers (internalSemiOReflection i)).Normal := by
  intro normal
  have neOne (p : ι) : internalSemiOReflection p ≠ 1 := by
    intro eq
    have det := internalSemiOReflectionDet p
    rw [eq,map_one] at det
    norm_num at det
  have diff : internalSemiOReflection j ≠ internalSemiOReflection i := by
    intro eq
    have atI := congrArg (fun M : InternalSemiO ι => M.val i i) eq
    change (Matrix.diagonal (internalSemiOSign j)) i i = (Matrix.diagonal (internalSemiOSign i)) i i at atI
    simp [internalSemiOSign,distinct] at atI
    norm_num at atI
  have conj := normal.conj_mem _ (mem_zpowers _) (internalSemiOQuarterTurn i j)
  rw [internalSemiOQuarterTurnConjugates i j] at conj
  exact ((internalSemiNamedZpowersOfInvolution (internalSemiOReflectionSquare i) (neOne i) _).mp conj).elim
    (neOne j) diff

theorem internalSemiONormalComplementIffOdd (first : ι) :
    (∃ H : Subgroup (InternalSemiO ι), H.Normal ∧ InternalSemiSO.IsComplement' H) ↔ Odd (Fintype.card ι) := by
  have uniqueIndex : (InternalSemiSO (ι:=ι)).index=2 := by
    have nr : internalSemiOReflection first ≠ 1 := by
      intro eq
      have det := internalSemiOReflectionDet first
      rw [eq,map_one] at det
      norm_num at det
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have ord : orderOf (internalSemiOReflection first)=2 :=
      orderOf_eq_prime (by simpa only [pow_two] using internalSemiOReflectionSquare first) nr
    exact (internalSemiOReflectionComplement first).symm.index_eq_card.trans ((Nat.card_zpowers (internalSemiOReflection first)).trans ord)
  constructor
  · rintro ⟨H,normal,comp⟩
    have hCard : Nat.card H=2 := comp.symm.index_eq_card.symm.trans uniqueIndex
    obtain ⟨n,h,eq⟩ := internalSemiNamedComplementSurjective comp (internalSemiOReflection first)
    have detN : internalSemiODet (n : InternalSemiO ι)=1 := MonoidHom.mem_ker.mp n.property
    have detH := congrArg internalSemiODet eq
    rw [map_mul,detN,one_mul,internalSemiOReflectionDet] at detH
    have hc := internalSemiNormalOrderTwoCentral H normal hCard h.property
    rcases (internalSemiOCentreExact first (h : InternalSemiO ι)).mp hc with one|neg
    · rw [one,map_one] at detH
      norm_num at detH
    · rw [neg,internalSemiONegIdentityDet] at detH
      exact (neg_one_pow_eq_neg_one_iff_odd (by norm_num : (-1 : ℝ)≠1)).mp detH
  · intro odd
    have detNeg : internalSemiODet (internalSemiONegIdentity : InternalSemiO ι)=-1 := by
      rw [internalSemiONegIdentityDet]
      exact (neg_one_pow_eq_neg_one_iff_odd (by norm_num : (-1 : ℝ)≠1)).mpr odd
    have neOne : (internalSemiONegIdentity : InternalSemiO ι)≠1 := by
      intro eq
      rw [eq,map_one] at detNeg
      norm_num at detNeg
    refine ⟨zpowers internalSemiONegIdentity,?_,internalSemiOOrderTwoComplement _ internalSemiONegIdentitySquare detNeg⟩
    refine ⟨fun x hx g => ?_⟩
    rcases (internalSemiNamedZpowersOfInvolution internalSemiONegIdentitySquare neOne x).mp hx with eq|eq
    · rw [eq,mul_one,mul_inv_cancel]
      exact (zpowers internalSemiONegIdentity).one_mem
    · have comm := Subgroup.mem_center_iff.mp internalSemiONegIdentityCentral g
      rw [eq,comm,mul_assoc,mul_inv_cancel,mul_one]
      exact mem_zpowers _

end NamedOrthogonalExample

end

section

section NamedNonSplitExamples

open Subgroup
open Arche.Lessons.Homomorphisms.Automorphisms
open Arche.Lessons.Homomorphisms.SimpleGroups
open scoped Pointwise

abbrev InternalSemiQ8 := QuaternionGroup 2

def internalSemiQ8MinusOne : InternalSemiQ8 := QuaternionGroup.a 2
private def internalSemiQ8I : InternalSemiQ8 := QuaternionGroup.a 1
private def internalSemiQ8J : InternalSemiQ8 := QuaternionGroup.xa 0

private theorem internalSemiQ8MinusOneNe : internalSemiQ8MinusOne≠1 := by decide

theorem internalSemiQ8UniqueInvolution (x : InternalSemiQ8) : orderOf x=2 ↔ x=internalSemiQ8MinusOne := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [orderOf_eq_prime_iff]
  exact (by decide : ∀ x : InternalSemiQ8, x^2=1 ∧ x≠1 ↔ x=internalSemiQ8MinusOne) x

theorem internalSemiQ8SharedInvolution (H : Subgroup InternalSemiQ8) (proper : H≠⊥) :
    internalSemiQ8MinusOne ∈ H := by
  obtain ⟨x,nonid⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp proper
  have nonid' : (x : InternalSemiQ8)≠1 := fun eq => nonid (Subtype.ext eq)
  rcases (by decide : ∀ x : InternalSemiQ8, x≠1 → x=internalSemiQ8MinusOne ∨
    x^2=internalSemiQ8MinusOne) x nonid' with eq|eq
  · exact eq ▸ x.property
  · exact eq ▸ H.pow_mem x.property 2

theorem internalSemiQ8NontrivialMeet (N H : Subgroup InternalSemiQ8) (n : N≠⊥) (h : H≠⊥) :
    N ⊓ H≠⊥ := by
  intro eq
  have inter : internalSemiQ8MinusOne ∈ N ⊓ H :=
    ⟨internalSemiQ8SharedInvolution N n,internalSemiQ8SharedInvolution H h⟩
  exact internalSemiQ8MinusOneNe (Subgroup.mem_bot.mp (eq ▸ inter))

abbrev InternalSemiQ8IGroup := simpleExamplesQuaternionMaxim (0 : Fin 3)
abbrev InternalSemiQ8JGroup := simpleExamplesQuaternionMaxim (1 : Fin 3)

private def internalSemiQ8Powers (x : InternalSemiQ8) : Finset InternalSemiQ8 :=
  {1,internalSemiQ8MinusOne,x,internalSemiQ8MinusOne*x}

private instance internalSemiQ8IGroupMem : DecidablePred (· ∈ InternalSemiQ8IGroup) :=
  fun x => inferInstanceAs (Decidable (x ∈ internalSemiQ8Powers internalSemiQ8I))
private instance internalSemiQ8JGroupMem : DecidablePred (· ∈ InternalSemiQ8JGroup) :=
  fun x => inferInstanceAs (Decidable (x ∈ internalSemiQ8Powers internalSemiQ8J))
private instance internalSemiQ8CentreMem : DecidablePred (· ∈ simpleExamplesQuaternionCentre) :=
  fun x => inferInstanceAs (Decidable (x ∈ ({1,internalSemiQ8MinusOne} : Finset InternalSemiQ8)))

private instance internalSemiQ8INormal : InternalSemiQ8IGroup.Normal :=
  (simpleExamplesQuaternionNormalLattice _).1

private theorem internalSemiQ8IJMeet : InternalSemiQ8IGroup ⊓ InternalSemiQ8JGroup=simpleExamplesQuaternionCentre := by
  ext x
  exact (by decide : ∀ x : InternalSemiQ8,
    x ∈ InternalSemiQ8IGroup ∧ x ∈ InternalSemiQ8JGroup ↔ x ∈ simpleExamplesQuaternionCentre) x

theorem internalSemiQ8DropDisjointWitness :
    internalFactorises InternalSemiQ8IGroup InternalSemiQ8JGroup ∧
    Nat.card InternalSemiQ8IGroup=4 ∧ Nat.card InternalSemiQ8JGroup=4 ∧
    Nat.card (InternalSemiQ8IGroup ⊓ InternalSemiQ8JGroup : Subgroup InternalSemiQ8)=2 ∧
    ¬ Nonempty ((InternalSemiQ8IGroup ⋊[internalConjugationAction InternalSemiQ8IGroup InternalSemiQ8JGroup]
      InternalSemiQ8JGroup) ≃* InternalSemiQ8) := by
  have f : internalFactorises InternalSemiQ8IGroup InternalSemiQ8JGroup := by
    intro x
    exact (by decide : ∀ x : InternalSemiQ8, ∃ i : InternalSemiQ8IGroup, ∃ j : InternalSemiQ8JGroup,
      (i : InternalSemiQ8)*(j : InternalSemiQ8)=x) x
  rw [internalSemiQ8IJMeet]
  have i : Nat.card InternalSemiQ8IGroup=4 := Nat.card_eq_fintype_card.trans (by decide)
  have j : Nat.card InternalSemiQ8JGroup=4 := Nat.card_eq_fintype_card.trans (by decide)
  have z : Nat.card simpleExamplesQuaternionCentre=2 := Nat.card_eq_fintype_card.trans (by decide)
  refine ⟨f,i,j,z,?_⟩
  rintro ⟨iso⟩
  have card := Nat.card_congr (SemidirectProduct.equivProd.symm.trans iso.toEquiv)
  rw [Nat.card_prod,i,j,Nat.card_eq_fintype_card] at card
  exact (by decide : ¬ 4*4 = Fintype.card InternalSemiQ8) card

theorem internalSemiQ8DropDisjointDuplicate :
    internalSemiQ8I^2=internalSemiQ8MinusOne ∧
    internalSemiQ8J^2=internalSemiQ8MinusOne ∧
    internalSemiQ8I^2*1=(1 : InternalSemiQ8)*internalSemiQ8J^2 := by decide

theorem internalSemiCyclicPrimePowerChain {G : Type*} [Group G] [Finite G] [IsCyclic G]
    {p k : ℕ} (prime : p.Prime) (cardG : Nat.card G=p^k) (N H : Subgroup G) : N≤H ∨ H≤N := by
  have dN := N.card_subgroup_dvd_card
  have dH := H.card_subgroup_dvd_card
  rw [cardG] at dN dH
  obtain ⟨i,_,orderN⟩ := (Nat.dvd_prime_pow prime).mp dN
  obtain ⟨j,_,orderH⟩ := (Nat.dvd_prime_pow prime).mp dH
  rcases le_total i j with le|le
  · exact Or.inl (IsCyclic.subgroup_le_iff_card_dvd.mpr (orderN ▸ orderH ▸ pow_dvd_pow p le))
  · exact Or.inr (IsCyclic.subgroup_le_iff_card_dvd.mpr (orderN ▸ orderH ▸ pow_dvd_pow p le))

theorem internalSemiCyclicPrimePowerNontrivialMeet {G : Type*} [Group G] [Finite G] [IsCyclic G]
    {p k : ℕ} (prime : p.Prime) (cardG : Nat.card G=p^k)
    (N H : Subgroup G) (hn : N≠⊥) (hh : H≠⊥) : N ⊓ H≠⊥ := by
  rcases internalSemiCyclicPrimePowerChain prime cardG N H with h|h
  · rwa [inf_eq_left.mpr h]
  · rwa [inf_eq_right.mpr h]

def internalSemiC4Mid : Subgroup (InternalSemiNamedC 4) := zpowers (Multiplicative.ofAdd 2)
def internalSemiC9Mid : Subgroup (InternalSemiNamedC 9) := zpowers (Multiplicative.ofAdd 3)

private theorem internalSemiC4MidCard : Nat.card internalSemiC4Mid=2 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact (Nat.card_zpowers _).trans (orderOf_eq_prime (by decide) (by decide))

private theorem internalSemiC9MidCard : Nat.card internalSemiC9Mid=3 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact (Nat.card_zpowers _).trans (orderOf_eq_prime (by decide) (by decide))

theorem internalSemiC4Subgroups (K : Subgroup (InternalSemiNamedC 4)) :
    K=⊥ ∨ K=internalSemiC4Mid ∨ K=⊤ := by
  have d := K.card_subgroup_dvd_card
  have card : Nat.card (InternalSemiNamedC 4)=2^2 := Nat.card_eq_fintype_card.trans (by decide)
  rw [card] at d
  obtain ⟨i,hi,eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp d
  have cases : Nat.card K=1 ∨ Nat.card K=2 ∨ Nat.card K=4 := by
    interval_cases i <;> simp_all
  rcases cases with eq|eq|eq
  · exact Or.inl (Subgroup.card_eq_one.mp eq)
  · exact Or.inr (Or.inl (IsCyclic.subgroup_eq_iff_card_eq.mpr (eq.trans internalSemiC4MidCard.symm)))
  · exact Or.inr (Or.inr (IsCyclic.subgroup_eq_iff_card_eq.mpr (eq.trans ((Subgroup.card_top (G := InternalSemiNamedC 4)).trans (Nat.card_eq_fintype_card.trans (by decide))).symm)))

theorem internalSemiC9Subgroups (K : Subgroup (InternalSemiNamedC 9)) :
    K=⊥ ∨ K=internalSemiC9Mid ∨ K=⊤ := by
  have d := K.card_subgroup_dvd_card
  have card : Nat.card (InternalSemiNamedC 9)=3^2 := Nat.card_eq_fintype_card.trans (by decide)
  rw [card] at d
  obtain ⟨i,hi,eq⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp d
  have cases : Nat.card K=1 ∨ Nat.card K=3 ∨ Nat.card K=9 := by
    interval_cases i <;> simp_all
  rcases cases with eq|eq|eq
  · exact Or.inl (Subgroup.card_eq_one.mp eq)
  · exact Or.inr (Or.inl (IsCyclic.subgroup_eq_iff_card_eq.mpr (eq.trans internalSemiC9MidCard.symm)))
  · exact Or.inr (Or.inr (IsCyclic.subgroup_eq_iff_card_eq.mpr (eq.trans ((Subgroup.card_top (G := InternalSemiNamedC 9)).trans (Nat.card_eq_fintype_card.trans (by decide))).symm)))

theorem internalSemiC4MidIndexAndNoComplement :
    internalSemiC4Mid.index=2 ∧ ¬ ∃ H, internalSemiC4Mid.IsComplement' H := by
  have idx := internalSemiC4Mid.card_mul_index
  rw [internalSemiC4MidCard,Nat.card_eq_fintype_card,Fintype.card_multiplicative,ZMod.card] at idx
  have index : internalSemiC4Mid.index=2 := by omega
  refine ⟨index,?_⟩
  rintro ⟨H,comp⟩
  have eq : H=internalSemiC4Mid := IsCyclic.subgroup_eq_iff_card_eq.mpr
    (comp.symm.index_eq_card.symm.trans (index.trans internalSemiC4MidCard.symm))
  subst H
  have dis := comp.disjoint
  rw [disjoint_self] at dis
  have c := internalSemiC4MidCard
  rw [dis,Subgroup.card_bot] at c
  omega

theorem internalSemiC4TransversalNotSubgroup :
    let x : InternalSemiNamedC 4 := Multiplicative.ofAdd 1
    let T : Finset (InternalSemiNamedC 4) := {1,x}
    x∈T ∧ x*x∉T := by decide

end NamedNonSplitExamples

end

section

section NamedRecognitionLinks

open Arche.Lessons.Products.InternalDirectProduct
open Matrix Subgroup

noncomputable def internalSemiOpeningC6Iso :
    (internalOpeningCyclicThree ⋊[internalConjugationAction internalOpeningCyclicThree internalOpeningCyclicTwo]
      internalOpeningCyclicTwo) ≃* InternalSemiNamedC 6 :=
  internalSemidirectByMoving _ _ internalSemiNamedC6Factors.2.2 internalSemiNamedC6Factors.2.1

local instance : internalOpeningAlternating.Normal := internalSemiNamedS3Factors.1

noncomputable def internalSemiOpeningS3Iso :
    (internalOpeningAlternating ⋊[internalConjugationAction internalOpeningAlternating internalOpeningTransposition]
      internalOpeningTransposition) ≃* Equiv.Perm (Fin 3) := by
  let : internalOpeningAlternating.Normal := internalSemiNamedS3Factors.1
  exact internalSemidirectByMoving _ _ internalSemiNamedS3Factors.2.2 internalSemiNamedS3Factors.2.1

variable {ι F : Type*} [Fintype ι] [DecidableEq ι] [Field F]

noncomputable def internalSemiGLSplit (first : ι) :
    (InternalSemiSL ⋊[internalConjugationAction InternalSemiSL (InternalSemiGLFirstDiagonal (F:=F) first)]
      InternalSemiGLFirstDiagonal (F:=F) first) ≃* GL ι F :=
  internalSemidirectByMoving _ _ (internalSemiGLFactors first).2.2 (internalSemiGLFactors first).2.1

variable [LinearOrder ι]

private theorem internalSemiUpperRetractionIdem :
    (internalSemiUpperRetraction (ι:=ι) (F:=F)).comp internalSemiUpperRetraction = internalSemiUpperRetraction :=
  MonoidHom.ext internalSemiUpperRetractionProps.1

noncomputable def internalSemiUpperSplit :
    ((internalSemiUpperRetraction (ι:=ι) (F:=F)).ker ⋊[
      internalConjugationAction internalSemiUpperRetraction.ker internalSemiUpperRetraction.range]
      internalSemiUpperRetraction.range) ≃* internalSemiUpperTriangular (ι:=ι) (F:=F) := by
  have factors := internalFactorsByRetraction _ (internalSemiUpperRetractionIdem (ι:=ι) (F:=F))
  exact internalSemidirectByMoving _ _ factors.2.2 factors.2.1

theorem internalSemiUpperTwoByTwoAction (a d : Fˣ) (b : F) :
    Matrix.diagonal ![(a : F),(d : F)] * !![1,b;0,1] *
      Matrix.diagonal ![(↑a⁻¹ : F),(↑d⁻¹ : F)] =
      !![1,(a : F)*b*(↑d⁻¹ : F);0,1] := by
  ext i j
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
  fin_cases i <;> fin_cases j <;> simp

end NamedRecognitionLinks

end

section

section NamedFalseExamples

open Subgroup Equiv
open Arche.Lessons.Homomorphisms.Automorphisms
open Arche.Lessons.Homomorphisms.SimpleGroups
open Arche.Lessons.Products.InternalDirectProduct
open scoped Pointwise

theorem internalSemiQ8MultiplicationKernelByOverlap {G : Type*} [Group G] (N H : Subgroup G) [N.Normal]
    (x : N ⋊[internalConjugationAction N H] H) :
    x ∈ (internalSemidirectMultiply N H).ker ↔
      (x.right : G) ∈ N ⊓ H ∧ (x.left : G) = (x.right : G)⁻¹ := by
  change (x.left : G) * (x.right : G)=1 ↔ _
  constructor
  · intro eq
    have same := eq_inv_of_mul_eq_one_left eq
    have rN : (x.right : G) ∈ N := by
      rw [← inv_inv (x.right : G),← same]
      exact N.inv_mem x.left.property
    exact ⟨⟨rN,x.right.property⟩,same⟩
  · rintro ⟨_,eq⟩
    rw [eq,inv_mul_cancel]

theorem internalSemiNoSmallerProperSubgroup {G : Type*} [Group G] [Finite G] (size : Nat.card G<4)
    (H : Subgroup G) : H=⊥ ∨ H=⊤ := by
  have positive : 0 < Nat.card G := Nat.card_pos
  have cases : Nat.card G=1 ∨ Nat.card G=2 ∨ Nat.card G=3 := by omega
  rcases cases with h|h|h
  · let : Subsingleton G := (Nat.card_eq_one_iff_unique.mp h).1
    exact Or.inl (Subgroup.eq_bot_of_subsingleton H)
  · let : Fact (Nat.card G).Prime := ⟨by rw [h]; exact Nat.prime_two⟩
    exact H.eq_bot_or_eq_top_of_prime_card
  · let : Fact (Nat.card G).Prime := ⟨by rw [h]; exact Nat.prime_three⟩
    exact H.eq_bot_or_eq_top_of_prime_card

theorem internalSemiSmallerNonabelianHasSplit {G : Type*} [Group G] [Finite G]
    (size : Nat.card G<8) (nonabelian : ¬ IsMulCommutative G) :
    ∃ (N H : Subgroup G), N.Normal ∧ N≠⊥ ∧ H≠⊥ ∧ N.IsComplement' H := by
  have lower : 6 ≤ Nat.card G := by
    by_contra! h
    exact nonabelian (Arche.Lessons.Cosets.NormalSubgroups.groupsOfOrderLessThanSixCommutative h)
  have exactSix : Nat.card G=6 := by
    by_contra unequal
    have seven : Nat.card G=7 := by omega
    let : Fact (Nat.Prime 7) := ⟨by decide⟩
    let : IsCyclic G := isCyclic_of_prime_card seven
    exact nonabelian IsCyclic.isMulCommutative
  rcases Arche.Lessons.Foundations.MixedSheet.exerciseGroupsOfOrderSix exactSix with cyc|other
  · let : IsCyclic G := cyc
    exact (nonabelian IsCyclic.isMulCommutative).elim
  obtain ⟨iso⟩ := other
  let N := internalOpeningAlternating.comap iso.toMonoidHom
  let H := internalOpeningTransposition.comap iso.toMonoidHom
  have Nnormal : internalOpeningAlternating.Normal := internalSemiNamedS3Factors.1
  have nNontriv : N≠⊥ := by
    intro eq
    have m : iso.symm automorphismsS3cycle ∈ N := by
      change iso (iso.symm automorphismsS3cycle) ∈ internalOpeningAlternating
      rw [iso.apply_symm_apply]
      exact (by decide : automorphismsS3cycle ∈ ({1,automorphismsS3cycle,automorphismsS3cycle⁻¹} : Finset _))
    have fix := Subgroup.mem_bot.mp (eq ▸ m)
    exact (by decide : automorphismsS3cycle ≠ 1) ((iso.symm.map_eq_one_iff).mp fix)
  have hNontriv : H≠⊥ := by
    intro eq
    have m : iso.symm automorphismsS3t12 ∈ H := by
      change iso (iso.symm automorphismsS3t12) ∈ internalOpeningTransposition
      rw [iso.apply_symm_apply]
      exact (by decide : automorphismsS3t12 ∈ ({1,automorphismsS3t12} : Finset _))
    have fix := Subgroup.mem_bot.mp (eq ▸ m)
    exact (by decide : automorphismsS3t12 ≠ 1) ((iso.symm.map_eq_one_iff).mp fix)
  refine ⟨N,H,Nnormal.comap _,nNontriv,hNontriv,?_⟩
  refine isComplement'_of_disjoint_and_mul_eq_univ ?_ (internalFactorisesIffFullProduct N H |>.mp ?_)
  · rw [disjoint_iff_inf_le]
    intro x h
    have inS : iso x ∈ internalOpeningAlternating ⊓ internalOpeningTransposition := ⟨h.1,h.2⟩
    rw [internalSemiNamedS3Factors.2.1] at inS
    exact Subgroup.mem_bot.mpr (iso.map_eq_one_iff.mp (Subgroup.mem_bot.mp inS))
  · intro x
    obtain ⟨n,h,eq⟩ := internalSemiNamedS3Factors.2.2 (iso x)
    refine ⟨⟨iso.symm n,?_⟩,⟨iso.symm h,?_⟩,?_⟩
    · change iso (iso.symm n) ∈ internalOpeningAlternating
      rw [iso.apply_symm_apply]; exact n.property
    · change iso (iso.symm h) ∈ internalOpeningTransposition
      rw [iso.apply_symm_apply]; exact h.property
    · change iso.symm n * iso.symm h = x
      rw [← map_mul,eq,iso.symm_apply_apply]

abbrev InternalSemiS3ThirdLine := Subgroup.zpowers automorphismsS3t13

theorem internalSemiS3ThirdLineFalseSubgroupClaim :
    InternalSemiS3ThirdLine ⊓ internalOpeningAlternating=⊥ ∧
    InternalSemiS3ThirdLine ⊓ internalOpeningTransposition=⊥ ∧
    InternalSemiS3ThirdLine≠⊥ ∧
    automorphismsS3cycle*automorphismsS3t12=automorphismsS3t13 ∧
    automorphismsS3cycle ∉ InternalSemiS3ThirdLine ∧ automorphismsS3t12 ∉ InternalSemiS3ThirdLine := by
  have options (p : AutomorphismsS3) := internalSemiNamedZpowersOfInvolution
    (show automorphismsS3t13*automorphismsS3t13=1 by decide) (by decide) p
  refine ⟨?_,?_,?_,by decide,?_,?_⟩
  · apply le_antisymm ?_ bot_le
    intro x hx
    rcases (options x).mp hx.1 with h|h
    · exact Subgroup.mem_bot.mpr h
    · exact (by decide : automorphismsS3t13 ∉ ({1,automorphismsS3cycle,automorphismsS3cycle⁻¹} : Finset _))
        (h ▸ hx.2) |>.elim
  · apply le_antisymm ?_ bot_le
    intro x hx
    rcases (options x).mp hx.1 with h|h
    · exact Subgroup.mem_bot.mpr h
    · exact (by decide : automorphismsS3t13 ∉ ({1,automorphismsS3t12} : Finset _)) (h ▸ hx.2) |>.elim
  · intro eq
    exact (by decide : automorphismsS3t13≠1)
      (Subgroup.mem_bot.mp (eq ▸ Subgroup.mem_zpowers automorphismsS3t13))
  · exact fun h => (by decide : ¬ (automorphismsS3cycle=1 ∨ automorphismsS3cycle=automorphismsS3t13)) ((options _).mp h)
  · exact fun h => (by decide : ¬ (automorphismsS3t12=1 ∨ automorphismsS3t12=automorphismsS3t13)) ((options _).mp h)

abbrev InternalSemiS4RotationGroup := Subgroup.zpowers internalSemiSquareR

private theorem internalSemiS4RotationOrder : orderOf internalSemiSquareR=4 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact orderOf_eq_prime_pow (n:=1) (p:=2) (by decide) (by decide)

private theorem internalSemiS4RotationMembership (x : InternalSemiS4) :
    x ∈ InternalSemiS4RotationGroup ↔ x=1 ∨ x=internalSemiSquareR ∨ x=internalSemiSquareR^2 ∨ x=internalSemiSquareR^3 := by
  rw [mem_zpowers_iff_mem_range_orderOf,internalSemiS4RotationOrder]
  exact (by decide : ∀ x : InternalSemiS4, x ∈ (Finset.range 4).image (internalSemiSquareR^·) ↔
    x=1 ∨ x=internalSemiSquareR ∨ x=internalSemiSquareR^2 ∨ x=internalSemiSquareR^3) x

theorem internalSemiS4ExactFactorisationNotSemidirect :
    InternalSemiS4RotationGroup.IsComplement' InternalSemiS4FixFour ∧
      ¬ InternalSemiS4RotationGroup.Normal ∧ ¬ InternalSemiS4FixFour.Normal := by
  refine ⟨?_,?_,?_⟩
  · apply isComplement'_of_card_mul_and_disjoint
    · rw [Nat.card_zpowers,internalSemiS4RotationOrder,internalSemiS4FixFourSize,Nat.card_eq_fintype_card]
      decide
    · rw [disjoint_iff_inf_le]
      intro x hx
      exact Subgroup.mem_bot.mpr ((by decide : ∀ x : InternalSemiS4,
        (x=1 ∨ x=internalSemiSquareR ∨ x=internalSemiSquareR^2 ∨ x=internalSemiSquareR^3) →
        x 3=3 → x=1) x ((internalSemiS4RotationMembership x).mp hx.1) hx.2)
  · intro normal
    have conj := normal.conj_mem _ (mem_zpowers internalSemiSquareR) (Equiv.swap 0 1)
    exact (by decide : ¬ let y := (Equiv.swap 0 1 : InternalSemiS4)*internalSemiSquareR*(Equiv.swap 0 1)⁻¹
      y=1 ∨ y=internalSemiSquareR ∨ y=internalSemiSquareR^2 ∨ y=internalSemiSquareR^3)
      ((internalSemiS4RotationMembership _).mp conj)
  · intro normal
    have bad : ((internalSemiSquareR * Equiv.swap 0 2 * internalSemiSquareR⁻¹ : InternalSemiS4) (3 : Fin 4)) ≠ 3 := by decide
    exact bad (normal.conj_mem _ (show (Equiv.swap 0 2 : InternalSemiS4) 3=3 by decide) internalSemiSquareR)

private theorem internalSemiSimpleS4NormalCard (K : Subgroup InternalSemiS4) (n : K.Normal) :
    Nat.card K=1 ∨ Nat.card K=4 ∨ Nat.card K=12 ∨ Nat.card K=24 := by
  rcases (simpleExamplesS4NormalList K).mp n with eq|eq|eq|eq
  · exact Or.inl (eq ▸ Subgroup.card_bot)
  · exact Or.inr (Or.inl (eq ▸ internalSemiS4KleinSize))
  · exact Or.inr (Or.inr (Or.inl (eq ▸ Nat.card_eq_fintype_card.trans (by decide))))
  · exact Or.inr (Or.inr (Or.inr (eq ▸ Subgroup.card_top.trans (Nat.card_eq_fintype_card.trans (by decide)))))

private theorem internalSemiS4NormalBaseOfAnySplit {N H : Type*} [Group N] [Group H]
    (φ : H →* MulAut N) (e : (N ⋊[φ] H) ≃* InternalSemiS4) :
    ∃ K : Subgroup InternalSemiS4, K.Normal ∧ Nonempty (N ≃* K) := by
  let f : N →* InternalSemiS4 := e.toMonoidHom.comp SemidirectProduct.inl
  have normalAxis : ((SemidirectProduct.inl : N →* N ⋊[φ] H).range).Normal := by
    rw [SemidirectProduct.range_inl_eq_ker_rightHom]
    infer_instance
  have normal : f.range.Normal := by
    rw [MonoidHom.range_comp]
    exact normalAxis.map e.toMonoidHom e.surjective
  exact ⟨f.range,normal,⟨MonoidHom.ofInjective (e.injective.comp SemidirectProduct.inl_injective)⟩⟩

theorem internalSemiS4NoSemidirectC4S3 (φ : AutomorphismsS3 →* MulAut (InternalSemiNamedC 4)) :
    ¬ Nonempty ((InternalSemiNamedC 4 ⋊[φ] AutomorphismsS3) ≃* InternalSemiS4) := by
  rintro ⟨e⟩
  obtain ⟨K,n,⟨ek⟩⟩ := internalSemiS4NormalBaseOfAnySplit φ e
  have cardinal : Nat.card K=4 := (Nat.card_congr ek.symm.toEquiv).trans (Nat.card_eq_fintype_card.trans (by decide))
  rcases (simpleExamplesS4NormalList K).mp n with eq|eq|eq|eq
  · rw [eq,Subgroup.card_bot] at cardinal; omega
  · let g : InternalSemiNamedC 4 := Multiplicative.ofAdd 1
    have ne : g^2≠1 := by decide
    subst K
    exact ne (ek.injective ((map_pow ek g 2).trans
      ((by decide : ∀ r : InternalSemiS4Klein, r^2=1) (ek g) |>.trans (map_one ek).symm)))
  · rw [eq,Nat.card_eq_fintype_card] at cardinal
    exact (by decide : Fintype.card InternalSemiA4 ≠ 4) cardinal
  · rw [eq,Subgroup.card_top,Nat.card_eq_fintype_card] at cardinal
    exact (by decide : Fintype.card InternalSemiS4 ≠ 4) cardinal

theorem internalSemiS4NoSemidirectS3C4 (φ : InternalSemiNamedC 4 →* MulAut AutomorphismsS3) :
    ¬ Nonempty ((AutomorphismsS3 ⋊[φ] InternalSemiNamedC 4) ≃* InternalSemiS4) := by
  rintro ⟨e⟩
  obtain ⟨K,n,⟨ek⟩⟩ := internalSemiS4NormalBaseOfAnySplit φ e
  have cardinal : Nat.card K=6 := (Nat.card_congr ek.symm.toEquiv).trans (Nat.card_eq_fintype_card.trans (by decide))
  have vals := internalSemiSimpleS4NormalCard K n
  omega

end NamedFalseExamples

end

section

section NamedAffineExample

open Arche.Lessons.Products.SemidirectProducts

variable {F : Type*} [Field F]

def internalSemiAffineRetraction : SemiNamedAffine F →* SemiNamedAffine F :=
  SemidirectProduct.inr.comp SemidirectProduct.rightHom

@[simp] theorem internalSemiAffineRetraction_apply (b : F) (a : Fˣ) :
    internalSemiAffineRetraction (semiNamedAffinePair F b a) = semiNamedAffinePair F 0 a := rfl

private theorem internalSemiAffineRetraction_idem :
    (internalSemiAffineRetraction (F:=F)).comp internalSemiAffineRetraction = internalSemiAffineRetraction :=
  MonoidHom.ext fun _ => rfl

abbrev InternalSemiAffineTranslations (F : Type*) [Field F] := (internalSemiAffineRetraction (F:=F)).ker
abbrev InternalSemiAffineMultipliers (F : Type*) [Field F] := (internalSemiAffineRetraction (F:=F)).range

theorem internalSemiAffineRetractionKernel (b : F) (a : Fˣ) :
    semiNamedAffinePair F b a ∈ InternalSemiAffineTranslations F ↔ a=1 := by
  rw [MonoidHom.mem_ker,internalSemiAffineRetraction_apply]
  exact ⟨fun h => congrArg SemidirectProduct.right h,fun h => h ▸ rfl⟩

theorem internalSemiAffineRetractionRange (b : F) (a : Fˣ) :
    semiNamedAffinePair F b a ∈ InternalSemiAffineMultipliers F ↔ b=0 := by
  constructor
  · rintro ⟨p,eq⟩
    exact (congrArg (fun q : SemiNamedAffine F => q.left.toAdd) eq).symm
  · rintro rfl
    exact ⟨semiNamedAffinePair F 0 a,rfl⟩

noncomputable def internalSemiAffineSplit :
    (InternalSemiAffineTranslations F ⋊[internalConjugationAction (InternalSemiAffineTranslations F)
      (InternalSemiAffineMultipliers F)] InternalSemiAffineMultipliers F) ≃* SemiNamedAffineMaps F := by
  have factors := internalFactorsByRetraction _ (internalSemiAffineRetraction_idem (F:=F))
  exact (internalSemidirectByMoving _ _ factors.2.2 factors.2.1).trans (semiNamedAffineGroupByComposition F)

theorem internalSemiAffineMultiplierConjugates (a : Fˣ) (b x : F) :
    ((↑(semiNamedAffineGroupByComposition F (semiNamedAffinePair F 0 a)) : Equiv.Perm F) *
      (↑(semiNamedAffineGroupByComposition F (semiNamedAffinePair F b 1)) : Equiv.Perm F) *
      (↑(semiNamedAffineGroupByComposition F (semiNamedAffinePair F 0 a)) : Equiv.Perm F)⁻¹) x = x+(a : F)*b := by
  change (a : F)*(1*((↑a⁻¹ : F)*(x-0))+b)+0=x+(a : F)*b
  rw [sub_zero,one_mul,add_zero,mul_add,← mul_assoc,Units.mul_inv,one_mul]

end NamedAffineExample

end

section

section InternalSemidirectExercisesMoving

private abbrev IspEx01Perm := Equiv.Perm (Fin 4)

private def ispExC : IspEx01Perm := Equiv.swap 0 1 * Equiv.swap 1 2
private def ispExY1 : IspEx01Perm := Equiv.swap 0 3 * Equiv.swap 1 2
private def ispExY2 : IspEx01Perm := Equiv.swap 0 2 * Equiv.swap 1 3
private def ispExY3 : IspEx01Perm := Equiv.swap 0 1 * Equiv.swap 2 3
private def ispExG : IspEx01Perm := Equiv.swap 0 1 * Equiv.swap 1 3
private def ispExJ : IspEx01Perm := Equiv.swap 0 2 * Equiv.swap 2 3

theorem internalSemidirectEx01PermutationsByRightPeeling :
    ispExG*ispExC=ispExY1 ∧ ispExJ*ispExC⁻¹=ispExY1 ∧
      ispExG=ispExY1*ispExC^2 ∧ ispExJ=ispExY1*ispExC := by
  have hc : ispExC^3=1 := by decide
  have inv : ispExC⁻¹=ispExC^2 := by
    symm
    apply eq_inv_of_mul_eq_one_right
    calc
      ispExC*ispExC^2=ispExC^3 := (pow_succ' ispExC 2).symm
      _=1 := hc
  have a : ispExG*ispExC=ispExY1 := by decide
  have b : ispExJ*ispExC⁻¹=ispExY1 := by decide
  refine ⟨a,b,?_,?_⟩
  · rw [← inv,← a,mul_inv_cancel_right]
  · rw [← b,inv_mul_cancel_right]

theorem internalSemidirectEx01ConjugateAndCheckProduct :
    ispExC*ispExY1*ispExC⁻¹=ispExY2 ∧ ispExC*ispExY2*ispExC⁻¹=ispExY3 ∧
      (ispExY1*ispExC^2)*(ispExY1*ispExC)=ispExY2 ∧ ispExG*ispExJ=ispExY2 := by
  have hy : ispExC*ispExY1*ispExC⁻¹=ispExY2 := by decide
  have hz : ispExC*ispExY2*ispExC⁻¹=ispExY3 := by decide
  have h3 : ispExC^3=1 := by decide
  have hyz : ispExY1*ispExY3=ispExY2 := by decide
  have square : ispExC^2*ispExY1*(ispExC^2)⁻¹=ispExY3 := by
    rw [pow_two,mul_inv_rev,← hz,← hy]
    simp only [mul_assoc]
  refine ⟨hy,hz,?_,by decide⟩
  calc
    _ = ispExY1*(ispExC^2*ispExY1*(ispExC^2)⁻¹)*(ispExC^2*ispExC) := by
      simp only [mul_assoc,inv_mul_cancel_left]
    _ = ispExY1*ispExY3 := by rw [square,← pow_succ,h3,mul_one]
    _ = _ := hyz

variable {G : Type*} [Group G]

theorem internalSemidirectEx02Cancellation (n m h k : G) :
    n*(h*m*h⁻¹)*(h*k)=(n*h)*(m*k) := by
  calc
    _ = n*h*m*(h⁻¹*h)*k := by simp only [mul_assoc]
    _ = _ := by rw [inv_mul_cancel,mul_one,mul_assoc]

theorem internalSemidirectEx02ConjugationLiesInFirstCoordinate (N : Subgroup G) [N.Normal]
    (H : Subgroup G) (h : H) (m : N) : (h : G)*(m : G)*(h : G)⁻¹∈N :=
  ‹N.Normal›.conj_mem _ m.property h

theorem internalSemidirectEx03TwoNormalForceCommutation (N H : Subgroup G) [N.Normal] [H.Normal]
    (meet : N ⊓ H=⊥) (h : H) (n : N) : Commute (h : G) (n : G) := by
  let z := (h : G)*(n : G)*(h : G)⁻¹*(n : G)⁻¹
  have hzN : z∈N := N.mul_mem (‹N.Normal›.conj_mem _ n.property h) (N.inv_mem n.property)
  have hzH : z∈H := by
    change (h : G)*(n : G)*(h : G)⁻¹*(n : G)⁻¹∈H
    rw [mul_assoc (h : G) (n : G) ((h : G)⁻¹),mul_assoc (h : G) ((n : G)*(h : G)⁻¹) ((n : G)⁻¹)]
    exact H.mul_mem h.property (‹H.Normal›.conj_mem _ (H.inv_mem h.property) n)
  have hz : z∈N ⊓ H := ⟨hzN,hzH⟩
  rw [meet,Subgroup.mem_bot] at hz
  have equality := congrArg (fun x : G => x*((n : G)*(h : G))) hz
  change z*((n : G)*(h : G))=1*((n : G)*(h : G)) at equality
  change (h : G)*(n : G)=(n : G)*(h : G)
  simpa only [z,mul_assoc,inv_mul_cancel_left,inv_mul_cancel,one_mul,mul_one] using equality

theorem internalSemidirectEx03CommutingComplementNormal (N H : Subgroup G)
    (factorises : internalFactorises N H)
    (commute : ∀ h : H, ∀ n : N, Commute (h : G) (n : G)) : H.Normal := by
  constructor
  intro x hx g
  obtain ⟨n,h,rfl⟩ := factorises g
  let y : H := ⟨(h : G)*x*(h : G)⁻¹,H.mul_mem (H.mul_mem h.property hx) (H.inv_mem h.property)⟩
  have easy : (n : G)*(y : G)*(n : G)⁻¹ = y := by
    rw [(commute y n).symm.eq,mul_inv_cancel_right]
  have computation : ((n : G)*(h : G))*x*((n : G)*(h : G))⁻¹=(y : G) := by
    rw [← easy,mul_inv_rev]
    simp only [y,mul_assoc]
  rw [computation]
  exact y.property

theorem internalSemidirectEx03TrivialActionIffCommuting (N H : Subgroup G) [N.Normal] :
    (∀ h : H, internalConjugationAction N H h=1) ↔
      ∀ h : H, ∀ n : N, Commute (h : G) (n : G) := by
  constructor
  · intro trivial h n
    have equality := congrArg (fun a : MulAut N => (a n : G)) (trivial h)
    change (h : G)*(n : G)*(h : G)⁻¹=n at equality
    exact (eq_mul_inv_iff_mul_eq.mp equality.symm).symm
  · intro commuting h
    apply MulEquiv.ext
    intro n
    apply Subtype.ext
    change (h : G)*(n : G)*(h : G)⁻¹=n
    rw [(commuting h n).eq,mul_inv_cancel_right]

theorem internalSemidirectEx03NormalIffOtherConditions (N H : Subgroup G) [N.Normal]
    (factorises : internalFactorises N H) (meet : N ⊓ H=⊥) :
    (H.Normal ↔ ∀ h : H, ∀ n : N, Commute (h : G) (n : G)) ∧
    (H.Normal ↔ ∀ h : H, internalConjugationAction N H h=1) ∧
    (H.Normal ↔ N.Normal ∧ H.Normal ∧ internalFactorises N H ∧ N ⊓ H=⊥) := by
  have first : H.Normal ↔ ∀ h : H, ∀ n : N, Commute (h : G) (n : G) :=
    ⟨fun h => by let := h; exact internalSemidirectEx03TwoNormalForceCommutation N H meet,
      internalSemidirectEx03CommutingComplementNormal N H factorises⟩
  exact ⟨first,first.trans (internalSemidirectEx03TrivialActionIffCommuting N H).symm,
    ⟨fun h => ⟨inferInstance,h,factorises,meet⟩,fun h => h.2.1⟩⟩

end InternalSemidirectExercisesMoving

end

section

section InternalSemidirectExercisesExistence

open scoped Pointwise

variable {G : Type*} [Group G]

private theorem ispExCyclicCard (n : ℕ) [NeZero n] :
    Nat.card (Multiplicative (ZMod n))=n := by
  change Nat.card (ZMod n)=n
  rw [Nat.card_eq_fintype_card,ZMod.card]

private theorem ispExFactorsOfComplement {N H : Subgroup G} (comp : N.IsComplement' H) :
    internalFactorises N H ∧ N ⊓ H=⊥ :=
  ⟨fun g => by obtain ⟨⟨n,h⟩,eq⟩ := comp.2 g; exact ⟨n,h,eq⟩,
      disjoint_iff.mp comp.disjoint⟩

private theorem ispExComplementOfFactors {N H : Subgroup G} (factor : internalFactorises N H)
    (meet : N ⊓ H=⊥) : N.IsComplement' H := by
  apply Subgroup.isComplement'_of_disjoint_and_mul_eq_univ (disjoint_iff.mpr meet)
  apply Set.eq_univ_of_forall
  intro g
  obtain ⟨n,h,eq⟩ := factor g
  exact ⟨n,n.property,h,h.property,eq⟩

theorem internalSemidirectEx04PrimeOrderFactors [Finite G] (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (order : p<q) (size : Nat.card G=p*q) (N : Subgroup G) [N.Normal]
    (nsize : Nat.card N=q) (x : G) (xorder : orderOf x=p) :
    N.IsComplement' (Subgroup.zpowers x) ∧
    ∃ ψ : Multiplicative (ZMod p) →* MulAut (Multiplicative (ZMod q)),
      Nonempty (G ≃* (Multiplicative (ZMod q) ⋊[ψ] Multiplicative (ZMod p))) := by
  let H := Subgroup.zpowers x
  have hsize : Nat.card H=p := (Nat.card_zpowers x).trans xorder
  have coprime : q.Coprime p := (Nat.coprime_primes hq hp).mpr (by omega)
  have comp : N.IsComplement' H := Subgroup.isComplement'_of_coprime
    (by rw [hsize,nsize,size,mul_comm]) (by rwa [nsize,hsize])
  refine ⟨comp,?_⟩
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  let : NeZero p := ⟨hp.ne_zero⟩
  let : NeZero q := ⟨hq.ne_zero⟩
  let α : N ≃* Multiplicative (ZMod q) := mulEquivOfPrimeCardEq nsize (ispExCyclicCard q)
  let β : H ≃* Multiplicative (ZMod p) := mulEquivOfPrimeCardEq hsize (ispExCyclicCard p)
  obtain ⟨factor,meet⟩ := ispExFactorsOfComplement comp
  exact ⟨_,⟨(internalSemidirectByMoving N H factor meet).symm.trans
    (SemidirectProduct.congr' α β)⟩⟩

theorem internalSemidirectEx04ImageTrivialAndCyclic [Finite G] (p q : ℕ)
    (hp : p.Prime) (hq : q.Prime) (order : p<q) (size : Nat.card G=p*q)
    (N : Subgroup G) [N.Normal] (nsize : Nat.card N=q) (x : G) (xorder : orderOf x=p)
    (notDvd : ¬ p∣q-1) :
    (internalConjugationAction N (Subgroup.zpowers x)).range=⊥ ∧
      Nonempty (G ≃* Multiplicative (ZMod (q*p))) := by
  let H := Subgroup.zpowers x
  let φ := internalConjugationAction N H
  have hsize : Nat.card H=p := (Nat.card_zpowers x).trans xorder
  have coprime : q.Coprime p := (Nat.coprime_primes hq hp).mpr (by omega)
  let : Fact q.Prime := ⟨hq⟩
  have nc : IsCyclic N := isCyclic_of_prime_card nsize
  let := nc
  let : NeZero q := ⟨hq.ne_zero⟩
  let : NeZero p := ⟨hp.ne_zero⟩
  have cardAut : Nat.card (MulAut N)=q-1 := by
    rw [IsCyclic.card_mulAut,nsize,Nat.totient_prime hq]
  have dvdP : Nat.card φ.range∣p := by rw [← hsize]; exact Subgroup.card_range_dvd φ
  have dvdQ : Nat.card φ.range∣q-1 := by rw [← cardAut]; exact φ.range.card_subgroup_dvd_card
  have small : Nat.card φ.range=1 := (hp.eq_one_or_self_of_dvd _ dvdP).resolve_right (fun e => notDvd (e ▸ dvdQ))
  have trivial : φ.range=⊥ := Subgroup.card_eq_one.mp small
  refine ⟨trivial,?_⟩
  have act : ∀ h : H, φ h=1 := by
    intro h
    have hmem : φ h∈φ.range := ⟨h,rfl⟩
    rwa [trivial,Subgroup.mem_bot] at hmem
  have comp : N.IsComplement' H := (internalSemidirectEx04PrimeOrderFactors p q hp hq order
    size N nsize x xorder).1
  obtain ⟨factor,meet⟩ := ispExFactorsOfComplement comp
  let : H.Normal := (internalSemidirectEx03NormalIffOtherConditions N H factor meet).2.1.mpr act
  have join : (N : Set G) * (H : Set G) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro g
    obtain ⟨n,h,eq⟩ := factor g
    exact ⟨n,n.property,h,h.property,eq⟩
  let iso := Arche.Lessons.Products.InternalDirectProduct.internalIsoByMultiplication N H meet join
  let : Fact q.Prime := ⟨hq⟩
  let : Fact p.Prime := ⟨hp⟩
  let α : N ≃* Multiplicative (ZMod q) := mulEquivOfPrimeCardEq nsize (ispExCyclicCard q)
  let β : H ≃* Multiplicative (ZMod p) := mulEquivOfPrimeCardEq hsize (ispExCyclicCard p)
  let crt := Arche.Lessons.Products.ChineseRemainder.crtRingIsoByExplicitCoprimeInverse q p coprime
  let split : Multiplicative (ZMod (q*p)) ≃* (Multiplicative (ZMod q) × Multiplicative (ZMod p)) :=
    crt.toAddEquiv.toMultiplicative.trans (MulEquiv.prodMultiplicative _ _)
  exact ⟨iso.symm.trans ((MulEquiv.prodCongr α β).trans split.symm)⟩

theorem internalSemidirectEx06ComplementsIsoThroughQuotient (N H K : Subgroup G) [N.Normal]
    (hH : N.IsComplement' H) (hK : N.IsComplement' K) : Nonempty (H ≃* K) :=
  ⟨hH.symm.QuotientMulEquiv.symm.trans hK.symm.QuotientMulEquiv⟩

theorem internalSemidirectEx06ComplementConjugation (N H : Subgroup G) [N.Normal]
    (comp : N.IsComplement' H) (g : G) :
    N.IsComplement' (H.map (MulAut.conj g).toMonoidHom) := by
  let cg := (MulAut.conj g).toMonoidHom
  have inverse (x : G) : cg (g⁻¹*x*g)=x := by
    change g*(g⁻¹*x*g)*g⁻¹=x
    rw [← mul_assoc g (g⁻¹*x) g,← mul_assoc g g⁻¹ x,mul_inv_cancel,one_mul,mul_inv_cancel_right]
  obtain ⟨factor,meet⟩ := ispExFactorsOfComplement comp
  apply ispExComplementOfFactors
  · intro x
    obtain ⟨n,h,eq⟩ := factor (g⁻¹*x*g)
    refine ⟨⟨cg n,‹N.Normal›.conj_mem _ n.property g⟩,⟨cg h,⟨h,h.property,rfl⟩⟩,?_⟩
    exact (cg.map_mul n h).symm.trans ((congrArg cg eq).trans (inverse x))
  · apply bot_unique
    rintro x ⟨hx,hy⟩
    obtain ⟨h,hH,he⟩ := hy
    have hN : h∈N := by
      have inside := ‹N.Normal›.conj_mem x hx g⁻¹
      rwa [← he,show g⁻¹*cg h*(g⁻¹)⁻¹=h by
        change g⁻¹*(g*h*g⁻¹)*(g⁻¹)⁻¹=h
        simp [← mul_assoc]] at inside
    have both : h∈N⊓H := ⟨hN,hH⟩
    rw [meet,Subgroup.mem_bot] at both
    rw [← he,both,map_one,Subgroup.mem_bot]

theorem internalSemidirectEx07InfiniteCyclicLift (N : Subgroup G) [N.Normal] (g : G)
    (spans : Subgroup.zpowers (QuotientGroup.mk' N g)=⊤)
    (infinite : orderOf (QuotientGroup.mk' N g)=0) : N.IsComplement' (Subgroup.zpowers g) := by
  apply ispExComplementOfFactors
  · intro x
    have mem : QuotientGroup.mk' N x ∈ Subgroup.zpowers (QuotientGroup.mk' N g) :=
      spans ▸ Subgroup.mem_top _
    obtain ⟨k,e⟩ := Subgroup.mem_zpowers_iff.mp mem
    let h : Subgroup.zpowers g := ⟨g^k,Subgroup.zpow_mem_zpowers _ _⟩
    have nmem : x*(g^k)⁻¹∈N := by
      apply (QuotientGroup.eq_one_iff _).mp
      change QuotientGroup.mk' N (x*(g^k)⁻¹)=1
      rw [map_mul,map_inv,map_zpow,e,mul_inv_cancel]
    exact ⟨⟨x*(g^k)⁻¹,nmem⟩,h,inv_mul_cancel_right _ _⟩
  · apply bot_unique
    rintro x ⟨hx,hy⟩
    obtain ⟨k,rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
    have kills : ((QuotientGroup.mk' N g)^k)=1 := by
      rw [← map_zpow]
      exact (QuotientGroup.eq_one_iff _).mpr hx
    have modZero := (zpow_eq_one_iff_modEq.mp kills)
    rw [infinite,Int.natCast_zero] at modZero
    have zero := Int.modEq_zero_iff_dvd.mp modZero
    have : k=0 := by simpa using zero
    rw [this,zpow_zero,Subgroup.mem_bot]

theorem internalSemidirectEx07CoprimeComplementsAreTheIndexSubgroups [Finite G]
    (N H : Subgroup G) [N.Normal] (coprime : (Nat.card N).Coprime N.index) :
    N.IsComplement' H ↔ Nat.card H=N.index := by
  constructor
  · exact fun h => h.symm.index_eq_card.symm
  · intro size
    apply Subgroup.isComplement'_of_coprime
    · rw [size,mul_comm,N.index_mul_card]
    · rwa [size]

theorem internalSemidirectEx07SchurZassenhaus (N : Subgroup G) [N.Normal]
    (coprime : (Nat.card N).Coprime N.index) : ∃ H, N.IsComplement' H :=
  Subgroup.exists_right_complement'_of_coprime coprime

theorem internalSemidirectEx07PrimePowerIndexBySylow [Finite G] (N : Subgroup G) [N.Normal]
    (p b : ℕ) (prime : p.Prime) (index : N.index=p^b)
    (coprime : (Nat.card N).Coprime N.index) : ∃ H, N.IsComplement' H := by
  let : Fact p.Prime := ⟨prime⟩
  have div : p^b ∣ Nat.card G := index ▸ N.index_dvd_card
  obtain ⟨H,h⟩ := Sylow.exists_subgroup_card_pow_prime p div
  exact ⟨H,(internalSemidirectEx07CoprimeComplementsAreTheIndexSubgroups N H coprime).mpr (h.trans index.symm)⟩

end InternalSemidirectExercisesExistence

end

section

section InternalSemidirectExercisesGeneralLinear

open Matrix

variable {ι F : Type*} [Fintype ι] [DecidableEq ι] [Field F]

private def ispEx09Transvection {i j : ι} (h : i≠j) (b : F) : GL ι F :=
  SpecialLinearGroup.toGL (SpecialLinearGroup.transvection h b)

private theorem ispEx09TransvectionVal {i j : ι} (h : i≠j) (b : F) :
    (↑(ispEx09Transvection h b) : Matrix ι ι F)=Matrix.transvection i j b := rfl

private theorem ispEx09TransvectionInSL {i j : ι} (h : i≠j) (b : F) :
    ispEx09Transvection h b ∈ InternalSemiSL := by
  apply MonoidHom.mem_ker.mpr
  apply Units.ext
  exact Matrix.det_transvection_of_ne i j h b

private theorem ispEx09TransvectionInv {i j : ι} (h : i≠j) (b : F) :
    (ispEx09Transvection h b)⁻¹ = ispEx09Transvection h (-b) := by
  symm
  apply eq_inv_of_mul_eq_one_right
  apply Units.ext
  change Matrix.transvection i j b * Matrix.transvection i j (-b) = 1
  rw [Matrix.transvection_mul_transvection_same i j h,add_neg_cancel]
  simp [Matrix.transvection]

private theorem ispEx09FirstEntryVal (i : ι) (a : Fˣ) :
    (↑(internalSemiGLFirstEntry i a) : Matrix ι ι F)=diagonal (fun k => if k=i then (a : F) else 1) := by
  change (↑(internalSemiMatrixDiagonal (fun k => if k=i then a else 1)) : Matrix ι ι F) = _
  rw [internalSemiMatrixDiagonalVal]
  congr 1
  funext k
  split <;> rfl

theorem internalSemidirectEx09DiagonalConjugationEntry {i j : ι} (h : i≠j) (a : Fˣ) :
    (↑(ispEx09Transvection h (1 : F) * internalSemiGLFirstEntry i a *
      (ispEx09Transvection h (1 : F))⁻¹) : Matrix ι ι F) i j=1-(a : F) := by
  rw [ispEx09TransvectionInv]
  let D : Matrix ι ι F := ↑(internalSemiGLFirstEntry i a)
  change (((Matrix.transvection i j 1 * D) * Matrix.transvection i j (-1) : Matrix ι ι F) i j)=_
  rw [Matrix.mul_transvection_apply_same i j,Matrix.transvection_mul_apply_same i j,
    Matrix.transvection_mul_apply_same i j]
  dsimp only [D]
  rw [ispEx09FirstEntryVal]
  simp [h,h.symm,sub_eq_add_neg]

theorem internalSemidirectEx09DiagonalNotNormal {i j : ι} (h : i≠j) (a : Fˣ) (nontrivial : a≠1) :
    ¬ (InternalSemiGLFirstDiagonal (F:=F) i).Normal := by
  intro normal
  have conj := normal.conj_mem _ (show internalSemiGLFirstEntry i a∈InternalSemiGLFirstDiagonal i from ⟨a,rfl⟩)
    (ispEx09Transvection h (1 : F))
  obtain ⟨a',eq⟩ := conj
  have entry := congrArg (fun A : GL ι F => (A : Matrix ι ι F) i j) eq
  rw [internalSemidirectEx09DiagonalConjugationEntry h a] at entry
  rw [ispEx09FirstEntryVal,Matrix.diagonal_apply_ne _ h] at entry
  exact nontrivial (Units.ext (sub_eq_zero.mp entry.symm).symm)

private def ispEx09Scalar : Fˣ →* GL ι F :=
  internalSemiMatrixDiagonal.comp
    { toFun := fun a _ => a
      map_one' := rfl
      map_mul' := fun _ _ => rfl }

private theorem ispEx09ScalarVal (a : Fˣ) :
    (↑(ispEx09Scalar (ι:=ι) a) : Matrix ι ι F)=diagonal (fun _ => (a : F)) := rfl

private theorem ispEx09ScalarDet (a : Fˣ) :
    GeneralLinearGroup.det (ispEx09Scalar (ι:=ι) a)=a^Fintype.card ι := by
  apply Units.ext
  rw [GeneralLinearGroup.val_det_apply,ispEx09ScalarVal,det_diagonal,Finset.prod_const,
    Finset.card_univ,Units.val_pow_eq_pow_val]

private theorem ispEx09ScalarInjective [Nonempty ι] :
    Function.Injective (ispEx09Scalar (ι:=ι) (F:=F)) := by
  intro a b eq
  obtain ⟨i⟩ : Nonempty ι := inferInstance
  have entry := congrArg (fun A : GL ι F => (A : Matrix ι ι F) i i) eq
  change diagonal (fun _ : ι => (a : F)) i i = diagonal (fun _ : ι => (b : F)) i i at entry
  rw [Matrix.diagonal_apply_eq,Matrix.diagonal_apply_eq] at entry
  exact Units.ext entry

private theorem ispEx09ScalarCentral (a : Fˣ) :
    ispEx09Scalar (ι:=ι) a ∈ Subgroup.center (GL ι F) := by
  apply Subgroup.mem_center_iff.mpr
  intro A
  change A * ispEx09Scalar a = ispEx09Scalar a * A
  apply Units.ext
  ext i j
  let D : Matrix ι ι F := diagonal (fun _ => (a : F))
  change (((A : Matrix ι ι F)*D : Matrix ι ι F) i j) =
    ((D*(A : Matrix ι ι F) : Matrix ι ι F) i j)
  dsimp only [D]
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul,mul_comm]

private theorem ispEx09CentralizerTransvections [Nonempty ι] (A : GL ι F)
    (commute : ∀ i j (ne : i≠j), Commute (ispEx09Transvection ne (1 : F)) A) :
    ∃ a : Fˣ, ispEx09Scalar a=A := by
  let M := (A : Matrix ι ι F)
  have matrixCommute (i j : ι) (ne : i≠j) :
      Matrix.transvection i j 1*M=M*Matrix.transvection i j 1 :=
    congrArg Units.val (commute i j ne).eq
  have off (i j : ι) (ne : i≠j) : M i j=0 := by
    have entry := congrFun (congrFun (matrixCommute j i ne.symm) i) i
    rw [Matrix.transvection_mul_apply_of_ne j i i i ne,Matrix.mul_transvection_apply_same j i,one_mul] at entry
    exact (add_left_cancel ((add_zero (M i i)).trans entry)).symm
  have equal (i j : ι) : M i i=M j j := by
    by_cases ne : i≠j
    · have entry := congrFun (congrFun (matrixCommute i j ne) i) j
      rw [Matrix.transvection_mul_apply_same,Matrix.mul_transvection_apply_same,one_mul,one_mul] at entry
      exact (add_left_cancel entry).symm
    · simp [not_not.mp ne]
  obtain ⟨i⟩ : Nonempty ι := inferInstance
  have scalar : M=diagonal (fun _ => M i i) := by
    ext j k
    by_cases e : j=k
    · subst k
      rw [Matrix.diagonal_apply_eq,equal j i]
    · rw [Matrix.diagonal_apply_ne _ e,off j k e]
  have nonzero : M i i≠0 := by
    intro zero
    have isZero : M=0 := by rw [scalar,zero,Matrix.diagonal_zero]
    exact GeneralLinearGroup.det_ne_zero A (by change M.det=0; rw [isZero,Matrix.det_zero])
  refine ⟨Units.mk0 (M i i) nonzero,Units.ext ?_⟩
  rw [ispEx09ScalarVal]
  exact scalar.symm

private theorem ispEx09DetRestriction [Nonempty ι] (K : Subgroup (GL ι F)) (comp : InternalSemiSL.IsComplement' K) :
    Function.Bijective ((GeneralLinearGroup.det : GL ι F →* Fˣ).comp K.subtype) := by
  constructor
  · intro a b same
    have kernel : ((a : GL ι F)*(b : GL ι F)⁻¹)∈InternalSemiSL := by
      apply MonoidHom.mem_ker.mpr
      change GeneralLinearGroup.det (a : GL ι F)=GeneralLinearGroup.det (b : GL ι F) at same
      rw [map_mul,map_inv,same,mul_inv_cancel]
    have both : (a : GL ι F)*(b : GL ι F)⁻¹∈InternalSemiSL ⊓ K :=
      ⟨kernel,K.mul_mem a.property (K.inv_mem b.property)⟩
    rw [disjoint_iff.mp comp.disjoint,Subgroup.mem_bot] at both
    exact Subtype.ext (mul_inv_eq_one.mp both)
  · intro a
    obtain ⟨i⟩ : Nonempty ι := inferInstance
    obtain ⟨⟨s,k⟩,eq⟩ := comp.2 (internalSemiGLFirstEntry i a)
    refine ⟨k,?_⟩
    have det := congrArg GeneralLinearGroup.det eq
    change GeneralLinearGroup.det ((s : GL ι F)*(k : GL ι F))=GeneralLinearGroup.det (internalSemiGLFirstEntry i a) at det
    rwa [map_mul,MonoidHom.mem_ker.mp s.property,one_mul,internalSemiGLFirstEntryDet] at det

theorem internalSemidirectEx09NormalComplementByPowerBijection [Nonempty ι] :
    (∃ K : Subgroup (GL ι F), K.Normal ∧ InternalSemiSL.IsComplement' K) ↔
      Function.Bijective (fun a : Fˣ => a^Fintype.card ι) := by
  constructor
  · rintro ⟨K,normal,comp⟩
    let := normal
    have meet : InternalSemiSL ⊓ K=⊥ := disjoint_iff.mp comp.disjoint
    have scalar (k : K) : ∃ a : Fˣ, ispEx09Scalar a=(k : GL ι F) := by
      apply ispEx09CentralizerTransvections
      intro i j ne
      exact (internalSemidirectEx03TwoNormalForceCommutation InternalSemiSL K meet k
        ⟨_,ispEx09TransvectionInSL ne 1⟩).symm
    have det := ispEx09DetRestriction K comp
    have liftAll (b : Fˣ) : ∃ a : Fˣ, ispEx09Scalar (ι:=ι) a∈K ∧ a^Fintype.card ι=b := by
      obtain ⟨k,hk⟩ := det.2 b
      obtain ⟨a,ha⟩ := scalar k
      refine ⟨a,ha ▸ k.property,?_⟩
      change GeneralLinearGroup.det (k : GL ι F)=b at hk
      rw [← ha,ispEx09ScalarDet] at hk
      exact hk
    have roots (b : Fˣ) (hb : b^Fintype.card ι=1) : b=1 := by
      obtain ⟨a,inK,pow⟩ := liftAll b
      have bK : ispEx09Scalar (ι:=ι) b∈K := by rw [← pow,map_pow]; exact K.pow_mem inK _
      have eq : (⟨ispEx09Scalar b,bK⟩ : K)=1 := by
        apply det.1
        change GeneralLinearGroup.det (ispEx09Scalar (ι:=ι) b)=GeneralLinearGroup.det (1 : GL ι F)
        rw [ispEx09ScalarDet,hb,map_one]
      apply ispEx09ScalarInjective (ι:=ι)
      rw [map_one]
      exact congrArg Subtype.val eq
    constructor
    · intro a b equal
      apply div_eq_one.mp
      apply roots
      change a^Fintype.card ι=b^Fintype.card ι at equal
      rw [div_pow,equal,div_self']
    · intro b
      obtain ⟨a,_,ha⟩ := liftAll b
      exact ⟨a,ha⟩
  · intro power
    refine ⟨ispEx09Scalar.range,?_,?_⟩
    · constructor
      intro B h A
      obtain ⟨b,rfl⟩ := h
      refine ⟨b,?_⟩
      rw [Subgroup.mem_center_iff.mp (ispEx09ScalarCentral b) A,mul_inv_cancel_right]
    · apply ispExComplementOfFactors
      · intro A
        obtain ⟨c,hc⟩ := power.2 (GeneralLinearGroup.det A)
        have lower : A*(ispEx09Scalar c)⁻¹ ∈ InternalSemiSL := by
          apply MonoidHom.mem_ker.mpr
          change c^Fintype.card ι=GeneralLinearGroup.det A at hc
          rw [map_mul,map_inv,ispEx09ScalarDet,hc,mul_inv_cancel]
        exact ⟨⟨_,lower⟩,⟨_,⟨c,rfl⟩⟩,inv_mul_cancel_right _ _⟩
      · apply bot_unique
        rintro A ⟨sl,asScalar⟩
        obtain ⟨a,rfl⟩ := asScalar
        have detOne := MonoidHom.mem_ker.mp sl
        rw [ispEx09ScalarDet] at detOne
        have aOne : a=1 := power.1 (detOne.trans (one_pow _).symm)
        rw [aOne,map_one,Subgroup.mem_bot]

theorem internalSemidirectEx09NormalComplementIsScalar [Nonempty ι] (K : Subgroup (GL ι F))
    (normal : K.Normal) (comp : InternalSemiSL.IsComplement' K) :
    K=(ispEx09Scalar (ι:=ι) (F:=F)).range := by
  let := normal
  have meet : InternalSemiSL ⊓ K=⊥ := disjoint_iff.mp comp.disjoint
  have scalar (A : GL ι F) (inK : A∈K) : ∃ a, ispEx09Scalar a=A :=
    ispEx09CentralizerTransvections A (fun i j ne =>
      (internalSemidirectEx03TwoNormalForceCommutation InternalSemiSL K meet ⟨A,inK⟩
        ⟨_,ispEx09TransvectionInSL ne 1⟩).symm)
  have powers := internalSemidirectEx09NormalComplementByPowerBijection.mp ⟨K,normal,comp⟩
  apply le_antisymm (fun A inK => scalar A inK)
  rintro A ⟨b,rfl⟩
  obtain ⟨k,h⟩ := (ispEx09DetRestriction K comp).2 (b^Fintype.card ι)
  obtain ⟨a,eq⟩ := scalar k k.property
  change GeneralLinearGroup.det (k : GL ι F)=_ at h
  rw [← eq,ispEx09ScalarDet] at h
  rw [← powers.1 h,eq]
  exact k.property

end InternalSemidirectExercisesGeneralLinear

section InternalSemidirectExerciseScalarDecisions

private theorem ispEx09PowerInjectiveByNoRoots {A : Type*} [CommGroup A] (n : ℕ) :
    Function.Injective (fun a : A => a^n) ↔ ∀ b : A, b^n=1 → b=1 := by
  constructor
  · intro inj b root
    exact inj (root.trans (one_pow _).symm)
  · intro only a b eq
    exact div_eq_one.mp (only (a/b) (by change a^n=b^n at eq; rw [div_pow,eq,div_self']))

theorem internalSemidirectEx09FiniteFieldCriterion (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    Function.Bijective (fun a : Fˣ => a^n) ↔ n.Coprime (Fintype.card F-1) := by
  classical
  have count : Nat.card Fˣ=Fintype.card F-1 := by rw [Nat.card_eq_fintype_card,Fintype.card_units]
  rw [← Finite.injective_iff_bijective,ispEx09PowerInjectiveByNoRoots]
  constructor
  · intro only
    by_contra notCo
    obtain ⟨p,hp,pdiv⟩ := Nat.exists_prime_and_dvd (show n.gcd (Fintype.card F-1)≠1 from notCo)
    have pn := pdiv.trans (Nat.gcd_dvd_left _ _)
    have pc := pdiv.trans (Nat.gcd_dvd_right _ _)
    let : Fact p.Prime := ⟨hp⟩
    obtain ⟨b,hb⟩ := exists_prime_orderOf_dvd_card' p (count.symm ▸ pc : p∣Nat.card Fˣ)
    have root : b^n=1 := orderOf_dvd_iff_pow_eq_one.mp (hb.symm ▸ pn)
    rw [only b root,orderOf_one] at hb
    exact hp.ne_one hb.symm
  · intro co b root
    have d1 := orderOf_dvd_iff_pow_eq_one.mpr root
    have d2 : orderOf b ∣ Fintype.card F-1 := count ▸ orderOf_dvd_natCard b
    have ord := Nat.eq_one_of_dvd_coprimes co d1 d2
    exact orderOf_eq_one_iff.mp ord

private theorem ispEx09CubesOfRealUnitsBijective : Function.Bijective (fun a : ℝˣ => a^3) := by
  constructor
  · intro a b eq
    apply Units.ext
    have realEq : (a : ℝ)^3=(b : ℝ)^3 := congrArg Units.val eq
    exact (Odd.strictMono_pow (by decide : Odd 3)).injective realEq
  · intro a
    have nonzero : (a : ℝ)≠0 := Units.ne_zero a
    let x := |(a : ℝ)| ^ (1/3 : ℝ)
    have pos : 0 < x := Real.rpow_pos_of_pos (abs_pos.mpr nonzero) _
    have absCube : x^3=|(a : ℝ)| := by
      change ((|(a : ℝ)| ^ (1/3 : ℝ)) ^ (3 : ℕ)) = _
      rw [← Real.rpow_natCast,← Real.rpow_mul (abs_nonneg _)]
      norm_num
    by_cases nonneg : 0 ≤ (a : ℝ)
    · exact ⟨Units.mk0 x pos.ne',Units.ext (absCube.trans (abs_of_nonneg nonneg))⟩
    · have neg : (a : ℝ)<0 := lt_of_not_ge nonneg
      refine ⟨Units.mk0 (-x) (neg_ne_zero.mpr pos.ne'),Units.ext ?_⟩
      change (-x)^3=(a : ℝ)
      rw [(by decide : Odd 3).neg_pow,absCube,abs_of_neg neg,neg_neg]

private theorem ispEx09ComplexSquareNotInjective : ¬ Function.Injective (fun a : ℂˣ => a^2) := by
  intro inj
  have eq : (-1 : ℂˣ)^2=(1 : ℂˣ)^2 := by simp
  have bad : (-1 : ℂ)=(1 : ℂ) := congrArg Units.val (inj eq)
  norm_num at bad

theorem internalSemidirectEx09FourFields :
    (¬ ∃ K : Subgroup (GL (Fin 2) (ZMod 3)), K.Normal ∧ InternalSemiSL.IsComplement' K) ∧
    (∃ K : Subgroup (GL (Fin 3) (ZMod 3)), K.Normal ∧ InternalSemiSL.IsComplement' K) ∧
    (∃ K : Subgroup (GL (Fin 3) ℝ), K.Normal ∧ InternalSemiSL.IsComplement' K) ∧
    (¬ ∃ K : Subgroup (GL (Fin 2) ℂ), K.Normal ∧ InternalSemiSL.IsComplement' K) := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  simp only [internalSemidirectEx09NormalComplementByPowerBijection,Fintype.card_fin]
  rw [internalSemidirectEx09FiniteFieldCriterion,internalSemidirectEx09FiniteFieldCriterion,ZMod.card]
  exact ⟨by decide,by decide,ispEx09CubesOfRealUnitsBijective,
    fun h => ispEx09ComplexSquareNotInjective h.1⟩

end InternalSemidirectExerciseScalarDecisions

end

section

section InternalSemidirectExerciseTriangular

open Matrix

private abbrev IspF5 := ZMod 5
private instance ispF5Prime : Fact (Nat.Prime 5) := ⟨by decide⟩
abbrev InternalEx10B := internalSemiUpperTriangular (ι:=Fin 2) (F:=IspF5)

private abbrev IspF5Matrix := Matrix (Fin 2) (Fin 2) IspF5
private abbrev IspEx10T : Subgroup InternalEx10B := InternalSemiUpperDiagonal
private abbrev IspEx10U : Subgroup InternalEx10B := internalSemiUpperRetraction.ker

private def ispEx10u (b : IspF5) : InternalEx10B :=
  ⟨ispEx09Transvection (by decide : (0 : Fin 2)≠1) b,by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [ispEx09TransvectionVal,Matrix.transvection]⟩

private def ispEx10t (a d : IspF5ˣ) : InternalEx10B := internalSemiUpperEmbedDiag ![a,d]

private theorem ispEx10uVal (b : IspF5) (i j : Fin 2) :
    (↑(ispEx10u b).val : IspF5Matrix) i j =
      if i=j then 1 else if i=0 then b else 0 := by
  fin_cases i <;> fin_cases j <;> simp [ispEx10u,ispEx09TransvectionVal,Matrix.transvection]

private theorem ispEx10tVal (a d : IspF5ˣ) :
    (↑(ispEx10t a d).val : IspF5Matrix)=Matrix.diagonal ![(a:IspF5),(d:IspF5)] := by
  change Matrix.diagonal (fun i => (↑(![a,d] i) : IspF5)) = _
  congr 1
  funext i
  fin_cases i <;> rfl

private theorem ispEx10uInU (b : IspF5) : ispEx10u b∈IspEx10U :=
  (internalSemiUpperRetractionProps.2.2 _).mpr (fun i => by rw [ispEx10uVal,ite_eq_left rfl])

private theorem ispEx10uOnto (A : InternalEx10B) (hA : A∈IspEx10U) :
    ispEx10u ((A.val : IspF5Matrix) 0 1)=A := by
  have diag := (internalSemiUpperRetractionProps.2.2 A).mp hA
  have below := A.property (by decide : (0 : Fin 2)<1)
  apply Subtype.ext
  apply Units.ext
  ext i j
  rw [ispEx10uVal]
  fin_cases i <;> fin_cases j
  · exact (diag 0).symm
  · rfl
  · exact below.symm
  · exact (diag 1).symm

private def ispEx10uHom : Multiplicative IspF5 →* IspEx10U where
  toFun b := ⟨ispEx10u b.toAdd,ispEx10uInU _⟩
  map_one' := by
    apply Subtype.ext
    apply Subtype.ext
    apply Units.ext
    exact Matrix.transvection_zero _ _
  map_mul' b c := by
    apply Subtype.ext
    apply Subtype.ext
    apply Units.ext
    exact (Matrix.transvection_mul_transvection_same 0 1 (by decide) b.toAdd c.toAdd).symm

private noncomputable def ispEx10uIso : Multiplicative IspF5 ≃* IspEx10U :=
  MulEquiv.ofBijective ispEx10uHom
    ⟨fun b c eq => by
      apply Multiplicative.toAdd.injective
      have off := congrArg (fun A : IspEx10U => (A.val.val : IspF5Matrix) 0 1) eq
      change (↑(ispEx10u b.toAdd).val : IspF5Matrix) 0 1 =
        (↑(ispEx10u c.toAdd).val : IspF5Matrix) 0 1 at off
      rw [ispEx10uVal,ispEx10uVal] at off
      simpa using off,
     fun A => ⟨Multiplicative.ofAdd ((A.val.val : IspF5Matrix) 0 1),Subtype.ext (ispEx10uOnto _ A.property)⟩⟩

private theorem ispEx10UnitsCount : Nat.card IspF5ˣ=4 := by
  rw [Nat.card_eq_fintype_card,ZMod.card_units_eq_totient]; decide

private def ispEx10TwoUnit : IspF5ˣ := ⟨2,3,by decide,by decide⟩

theorem internalSemidirectEx10UnitGenerator : orderOf ispEx10TwoUnit=4 := by
  apply (orderOf_eq_iff (by decide : 0<4)).mpr
  refine ⟨by decide,?_⟩
  intro j hj positive
  interval_cases j <;> decide

private noncomputable def ispEx10tIso : (Fin 2 → IspF5ˣ) ≃* IspEx10T :=
  MonoidHom.ofInjective (f:=internalSemiUpperEmbedDiag) (fun d e eq => by
    simpa only [internalSemiUpperEmbedDiag_retract] using congrArg internalSemiUpperDiagUnit eq)

private theorem ispEx10UCard : Nat.card IspEx10U=5 :=
  (Nat.card_congr ispEx10uIso.symm.toEquiv).trans (ispExCyclicCard 5)

private theorem ispEx10TCard : Nat.card IspEx10T=16 := by
  rw [Nat.card_congr ispEx10tIso.symm.toEquiv,Nat.card_fun,ispEx10UnitsCount,Nat.card_fin]
  decide

private theorem ispEx10Complement : IspEx10U.IsComplement' IspEx10T := by
  have retract := internalSemiUpperRetractionProps (ι:=Fin 2) (F:=IspF5)
  apply ispExComplementOfFactors
  · intro A
    let d := internalSemiUpperRetraction A
    have ker : A*d⁻¹∈IspEx10U := by
      apply MonoidHom.mem_ker.mpr
      rw [map_mul,map_inv,retract.1 A,mul_inv_cancel]
    refine ⟨⟨A*d⁻¹,ker⟩,⟨d,?_⟩,inv_mul_cancel_right _ _⟩
    change d∈InternalSemiUpperDiagonal
    rw [← retract.2.1]
    exact ⟨A,rfl⟩
  · apply bot_unique
    rintro A ⟨ker,ran⟩
    change A∈InternalSemiUpperDiagonal at ran
    rw [← retract.2.1] at ran
    obtain ⟨B,rfl⟩ := ran
    have killed := MonoidHom.mem_ker.mp ker
    rw [retract.1 B] at killed
    exact Subgroup.mem_bot.mpr killed

theorem internalSemidirectEx10CardAndFactors :
    Nat.card InternalEx10B=80 ∧ IspEx10U.IsComplement' IspEx10T ∧
    Nonempty (IspEx10U ≃* Multiplicative (ZMod 5)) ∧
    Nonempty (IspEx10T ≃* (Multiplicative (ZMod 4) × Multiplicative (ZMod 4))) := by
  have card := ispEx10Complement.card_mul_card
  rw [ispEx10UCard,ispEx10TCard] at card
  have top : Subgroup.zpowers ispEx10TwoUnit=⊤ :=
    (Subgroup.card_eq_iff_eq_top (H:=Subgroup.zpowers ispEx10TwoUnit)).mp
      ((Nat.card_zpowers ispEx10TwoUnit).trans
        (internalSemidirectEx10UnitGenerator.trans ispEx10UnitsCount.symm))
  let e : IspF5ˣ ≃* Multiplicative (ZMod 4) :=
    (zmodMulEquivOfGenerator (fun a => by rw [top]; exact Subgroup.mem_top a) ispEx10UnitsCount).symm
  let split : (Fin 2 → IspF5ˣ) ≃* IspF5ˣ × IspF5ˣ :=
    { toFun := fun f => (f 0,f 1)
      invFun := fun p => ![p.1,p.2]
      left_inv := fun f => by funext i; fin_cases i <;> rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }
  exact ⟨card.symm,ispEx10Complement,⟨ispEx10uIso.symm⟩,
    ⟨ispEx10tIso.symm.trans (split.trans (MulEquiv.prodCongr e e))⟩⟩

private theorem ispEx10uInv (b : IspF5) : (ispEx10u b)⁻¹=ispEx10u (-b) := by
  apply Subtype.ext
  exact ispEx09TransvectionInv _ _

private theorem ispEx10tInv (a d : IspF5ˣ) : (ispEx10t a d)⁻¹=ispEx10t a⁻¹ d⁻¹ := by
  unfold ispEx10t
  rw [← map_inv]
  congr 1
  funext i
  fin_cases i <;> rfl

theorem internalSemidirectEx10DiagonalAction (a d : IspF5ˣ) (b : IspF5) :
    ispEx10t a d * ispEx10u b * (ispEx10t a d)⁻¹ = ispEx10u ((a : IspF5)*b*(↑d⁻¹ : IspF5)) := by
  rw [ispEx10tInv]
  apply Subtype.ext
  apply Units.ext
  ext i j
  change ((((ispEx10t a d).val : IspF5Matrix) * ((ispEx10u b).val : IspF5Matrix)) *
    ((ispEx10t a⁻¹ d⁻¹).val : IspF5Matrix)) i j = _
  rw [ispEx10tVal,ispEx10tVal,Matrix.mul_diagonal,Matrix.diagonal_mul,ispEx10uVal,ispEx10uVal]
  fin_cases i <;> fin_cases j
  · change (a : IspF5)*1*(↑a⁻¹ : IspF5)=1
    rw [mul_one,Units.mul_inv]
  · rfl
  · change (d : IspF5)*0*(↑a⁻¹ : IspF5)=0
    rw [mul_zero,zero_mul]
  · change (d : IspF5)*1*(↑d⁻¹ : IspF5)=1
    rw [mul_one,Units.mul_inv]

theorem internalSemidirectEx10ActionKernel (a d : IspF5ˣ) :
    (∀ b, ispEx10t a d * ispEx10u b * (ispEx10t a d)⁻¹=ispEx10u b) ↔ a=d := by
  constructor
  · intro fixed
    have eq := fixed 1
    rw [internalSemidirectEx10DiagonalAction] at eq
    have off := congrArg (fun A : InternalEx10B => (A.val : IspF5Matrix) 0 1) eq
    change (↑(ispEx10u ((a : IspF5)*1*(↑d⁻¹ : IspF5))).val : IspF5Matrix) 0 1 =
      (↑(ispEx10u 1).val : IspF5Matrix) 0 1 at off
    rw [ispEx10uVal,ispEx10uVal] at off
    change (a : IspF5)*1*(↑d⁻¹ : IspF5)=1 at off
    rw [mul_one] at off
    have eq' : a*d⁻¹=1 := Units.ext off
    exact mul_inv_eq_one.mp eq'
  · rintro rfl b
    rw [internalSemidirectEx10DiagonalAction,
      mul_comm (a : IspF5) b,mul_assoc,Units.mul_inv,mul_one]

theorem internalSemidirectEx10ConjugateDiagonalEntry (a d : IspF5ˣ) (b : IspF5) :
    (↑(ispEx10u b*ispEx10t a d*(ispEx10u b)⁻¹ : InternalEx10B).val : IspF5Matrix) 0 1 =
      b*((d : IspF5)-(a : IspF5)) := by
  rw [ispEx10uInv]
  change ((Matrix.transvection 0 1 b * ((ispEx10t a d).val : IspF5Matrix)) *
    Matrix.transvection 0 1 (-b) : IspF5Matrix) 0 1 = _
  rw [ispEx10tVal,Matrix.mul_transvection_apply_same,Matrix.transvection_mul_apply_same,
    Matrix.transvection_mul_apply_same]
  change 0+b*(d : IspF5)+ -b*((a : IspF5)+b*0) = _
  ring

theorem internalSemidirectEx10DiagonalNormalizer : (Subgroup.normalizer (IspEx10T : Set InternalEx10B))=IspEx10T := by
  apply le_antisymm _ Subgroup.le_normalizer
  intro A hA
  obtain ⟨u,t,eq⟩ := (ispExFactorsOfComplement ispEx10Complement).1 A
  have uh : (u : InternalEx10B) ∈ (Subgroup.normalizer (IspEx10T : Set InternalEx10B)) :=
    (eq.symm ▸ hA : (u : InternalEx10B)*t∈(Subgroup.normalizer (IspEx10T : Set InternalEx10B))) |> fun h =>
      (by
        have h' := (Subgroup.normalizer (IspEx10T : Set InternalEx10B)).mul_mem h ((Subgroup.normalizer (IspEx10T : Set InternalEx10B)).inv_mem (Subgroup.le_normalizer t.property))
        rwa [mul_inv_cancel_right] at h')
  let b := ((u.val.val : IspF5Matrix) 0 1)
  have bu : ispEx10u b=(u : InternalEx10B) := ispEx10uOnto u u.property
  have conjugated := (Subgroup.mem_normalizer_iff.mp uh (ispEx10t 1 ispEx10TwoUnit)).mp
    (show ispEx10t 1 ispEx10TwoUnit∈IspEx10T from ⟨_,rfl⟩)
  obtain ⟨d,diagEq⟩ := conjugated
  have entry := congrArg (fun A : InternalEx10B => (A.val : IspF5Matrix) 0 1) diagEq
  rw [← bu,internalSemidirectEx10ConjugateDiagonalEntry] at entry
  change (diagonal (fun i => (d i : IspF5))) 0 1 = _ at entry
  rw [Matrix.diagonal_apply_ne _ (by decide)] at entry
  have zero : b=0 := by
    change 0=b*((2 : IspF5)-1) at entry
    rw [show (2 : IspF5)-1=1 by decide,mul_one] at entry
    exact entry.symm
  have uOne : (u : InternalEx10B)=1 := by rw [← bu,zero]; exact congrArg Subtype.val ispEx10uHom.map_one
  rw [← eq,uOne,one_mul]
  exact t.property

end InternalSemidirectExerciseTriangular

section InternalSemidirectExerciseSylowComplements

private theorem ispEx10BCard : Nat.card InternalEx10B=80 :=
  internalSemidirectEx10CardAndFactors.1

private instance ispEx10BFinite : Finite InternalEx10B :=
  Finite.of_injective _ Subtype.val_injective

private theorem ispEx10Index {K : Subgroup InternalEx10B} (size : Nat.card K=16) :
    K.index=5 := by
  have product := K.index_mul_card
  rw [size,ispEx10BCard] at product
  omega

private def ispEx10AsSylow (K : Subgroup InternalEx10B) (size : Nat.card K=16) :
    Sylow 2 InternalEx10B := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  apply IsPGroup.toSylow (P:=K)
  · exact IsPGroup.iff_card.mpr ⟨4,size⟩
  · rw [ispEx10Index size]
    decide

private theorem ispEx10SylowCard (P : Sylow 2 InternalEx10B) : Nat.card ↥(P : Subgroup InternalEx10B)=16 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [Sylow.card_eq_multiplicity,ispEx10BCard]
  have fact : (80 : ℕ).factorization 2 = 4 := by
    rw [show (80 : ℕ) = 2^4*5 by decide,Nat.factorization_mul (by decide) (by decide),
      Finsupp.add_apply,Nat.factorization_pow_self Nat.prime_two]
    rw [Nat.Prime.factorization (by decide : Nat.Prime 5), Finsupp.single_eq_of_ne (by decide),add_zero]
  rw [fact]
  decide

private theorem ispEx10ComplementIffOrder (K : Subgroup InternalEx10B) :
    IspEx10U.IsComplement' K ↔ Nat.card K=16 := by
  constructor
  · intro comp
    have mul := comp.card_mul_card
    rw [ispEx10UCard,ispEx10BCard] at mul
    omega
  · intro size
    apply Subgroup.isComplement'_of_coprime
    · rw [ispEx10UCard,size,ispEx10BCard]
    · rw [ispEx10UCard,size]; decide

private def ispEx10SylowEquiv :
    {K : Subgroup InternalEx10B // IspEx10U.IsComplement' K} ≃ Sylow 2 InternalEx10B where
  toFun K := ispEx10AsSylow K.val ((ispEx10ComplementIffOrder _).mp K.property)
  invFun P := ⟨P,(ispEx10ComplementIffOrder _).mpr (ispEx10SylowCard P)⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem internalSemidirectEx10FiveComplements :
    Nat.card {K : Subgroup InternalEx10B // IspEx10U.IsComplement' K}=5 := by
  let T := ispEx10AsSylow IspEx10T ispEx10TCard
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [Nat.card_congr ispEx10SylowEquiv,Sylow.card_eq_index_normalizer T]
  change (Subgroup.normalizer (IspEx10T : Set InternalEx10B)).index=5
  rw [internalSemidirectEx10DiagonalNormalizer]
  exact ispEx10Index ispEx10TCard

theorem internalSemidirectEx10NoNormalComplement :
    ¬ ∃ K : Subgroup InternalEx10B, IspEx10U.IsComplement' K ∧ K.Normal := by
  rintro ⟨K,comp,normal⟩
  let P := ispEx10AsSylow K ((ispEx10ComplementIffOrder _).mp comp)
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have index : (Subgroup.normalizer (K : Set InternalEx10B)).index=5 := by
    calc
      _ = Nat.card (Sylow 2 InternalEx10B) := (Sylow.card_eq_index_normalizer P).symm
      _ = _ := (Nat.card_congr ispEx10SylowEquiv).symm.trans internalSemidirectEx10FiveComplements
  rw [Subgroup.normalizer_eq_top_iff.mpr normal,Subgroup.index_top] at index
  omega

end InternalSemidirectExerciseSylowComplements

end

section

section InternalSemidirectExerciseDihedral

open DihedralGroup
open Arche.Lessons.Homomorphisms.Automorphisms

private def ispEx08Rotations (m : ℕ) : Subgroup (DihedralGroup m) :=
  Subgroup.zpowers (r (1 : ZMod m))

private theorem ispEx08Rotations_mem (m : ℕ) (g : DihedralGroup m) :
    g ∈ ispEx08Rotations m ↔ ∃ k : ZMod m, r k=g := by
  constructor
  · intro hg
    obtain ⟨k,eq⟩ := Subgroup.mem_zpowers_iff.mp hg
    exact ⟨k,(r_one_zpow k).symm.trans eq⟩
  · rintro ⟨k,rfl⟩
    obtain ⟨j,rfl⟩ := ZMod.intCast_surjective k
    rw [← r_one_zpow]
    exact Subgroup.zpow_mem_zpowers _ _

private theorem ispEx08OrderTwoSubgroup {G : Type*} [Group G] (x : G) (order : orderOf x=2) :
    ∀ z, z∈Subgroup.zpowers x ↔ z=1 ∨ z=x := by
  intro z
  constructor
  · intro hz
    obtain ⟨j,rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
    have rem := Int.emod_nonneg j (by decide : (2 : ℤ)≠0)
    have bound := Int.emod_lt_of_pos j (by decide : (0 : ℤ)<2)
    have powers : x^j=x^(j%2) := by
      have canon := zpow_mod_orderOf x j
      rw [order] at canon
      exact canon.symm
    rw [powers]
    rcases (show j%2=0 ∨ j%2=1 by omega) with h|h
    · exact Or.inl (h ▸ zpow_zero _)
    · exact Or.inr (h ▸ zpow_one _)
  · rintro (rfl|rfl)
    · exact Subgroup.one_mem _
    · exact Subgroup.mem_zpowers _

theorem internalSemidirectEx08RotationsAndReflection (m : ℕ) (size : 2 ≤ m) :
    (ispEx08Rotations m).Normal ∧
    (ispEx08Rotations m).IsComplement' (Subgroup.zpowers (sr (0 : ZMod m))) ∧
    ∀ k : ℤ, sr (0 : ZMod m)*(r (1 : ZMod m))^k*(sr (0 : ZMod m))⁻¹ = (r (1 : ZMod m))^(-k) := by
  let : NeZero m := ⟨by omega⟩
  let N := ispEx08Rotations m
  let H := Subgroup.zpowers (sr (0 : ZMod m))
  have cardN : Nat.card N=m := (Nat.card_zpowers _).trans orderOf_r_one
  have cardH : Nat.card H=2 := (Nat.card_zpowers _).trans (orderOf_sr _)
  have idx : N.index=2 := by
    have h := N.index_mul_card
    rw [cardN,DihedralGroup.nat_card] at h
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < m) h
  refine ⟨Subgroup.normal_of_index_eq_two idx,?_,?_⟩
  · apply Subgroup.isComplement'_of_card_mul_and_disjoint
    · rw [cardN,cardH,DihedralGroup.nat_card,mul_comm]
    · apply disjoint_iff_inf_le.mpr
      rintro x ⟨hN,hH⟩
      rcases (ispEx08OrderTwoSubgroup _ (orderOf_sr _) x).mp hH with rfl|rfl
      · exact Subgroup.one_mem _
      · obtain ⟨k,hk⟩ := (ispEx08Rotations_mem _ _).mp hN
        cases hk
  · intro k
    simp

private def ispEx08IntegerDouble (n : ℕ) : ℤ →+ ZMod (2*n) where
  toFun k := 2*(k : ZMod (2*n))
  map_zero' := by simp
  map_add' x y := by rw [Int.cast_add,mul_add]

private theorem ispEx08IntegerDoubleKills (n : ℕ) : ispEx08IntegerDouble n n=0 := by
  change (2 : ZMod (2*n)) * (↑(n : ℤ) : ZMod (2*n))=0
  rw [Int.cast_natCast]
  change ((↑(2 : ℕ) : ZMod (2*n)) * (↑n : ZMod (2*n)))=0
  rw [← Nat.cast_mul,ZMod.natCast_self]

private def ispEx08Double (n : ℕ) : ZMod n →+ ZMod (2*n) :=
  ZMod.lift n ⟨ispEx08IntegerDouble n,ispEx08IntegerDoubleKills n⟩

private theorem ispEx08DoubleVal (n : ℕ) [NeZero n] (a : ZMod n) :
    (ispEx08Double n a).val=2*a.val := by
  have nd : NeZero (2*n) := ⟨by have nz := NeZero.ne n; omega⟩
  conv_lhs => rw [← ZMod.natCast_zmod_val a,← Int.cast_natCast]
  rw [ispEx08Double,ZMod.lift_coe]
  change ((2 : ZMod (2*n)) * (↑(a.val : ℤ) : ZMod (2*n))).val=_
  rw [Int.cast_natCast]
  change (((↑(2 : ℕ) : ZMod (2*n)) * ↑a.val) : ZMod (2*n)).val=_
  rw [← Nat.cast_mul,ZMod.val_natCast,Nat.mod_eq_of_lt]
  have lt := ZMod.val_lt a
  omega

private theorem ispEx08DoubleInjective (n : ℕ) [NeZero n] : Function.Injective (ispEx08Double n) := by
  intro a b eq
  have vals := congrArg ZMod.val eq
  simp only [ispEx08DoubleVal] at vals
  exact ZMod.val_injective n (by omega)

private theorem ispEx08DoubleImage (n : ℕ) [NeZero n] (b : ZMod (2*n)) :
    b ∈ Set.range (ispEx08Double n) ↔ Even b.val := by
  have nd : NeZero (2*n) := ⟨by have nz := NeZero.ne n; omega⟩
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨a.val,by rw [ispEx08DoubleVal]; omega⟩
  · rintro ⟨k,eq⟩
    have bound := ZMod.val_lt b
    have lt : k<n := by omega
    refine ⟨(k : ZMod n),ZMod.val_injective _ ?_⟩
    rw [ispEx08DoubleVal,ZMod.val_natCast,Nat.mod_eq_of_lt lt]
    omega

private def ispEx08EmbedEven (n : ℕ) : DihedralGroup n →* DihedralGroup (2*n) where
  toFun
  | r k => r (ispEx08Double n k)
  | sr k => sr (ispEx08Double n k)
  map_one' := by change r (ispEx08Double n 0)=r 0; rw [map_zero]
  map_mul' x y := by cases x <;> cases y <;> simp only [r_mul_r,r_mul_sr,sr_mul_r,sr_mul_sr,map_add,map_sub]

private theorem ispEx08EmbedEvenInjective (n : ℕ) [NeZero n] : Function.Injective (ispEx08EmbedEven n) := by
  rintro (a|a) (b|b) equality
  · exact congrArg r (ispEx08DoubleInjective n (r.inj equality))
  · cases equality
  · cases equality
  · exact congrArg sr (ispEx08DoubleInjective n (sr.inj equality))

def internalSemidirectEx08EvenSubgroup (n : ℕ) : Subgroup (DihedralGroup (2*n)) :=
  (ispEx08EmbedEven n).range

theorem internalSemidirectEx08EvenSubgroupCoordinates (n : ℕ) [NeZero n] (k : ZMod (2*n)) :
    (r k ∈ internalSemidirectEx08EvenSubgroup n ↔ Even k.val) ∧
    (sr k ∈ internalSemidirectEx08EvenSubgroup n ↔ Even k.val) := by
  constructor
  · rw [← ispEx08DoubleImage]
    constructor
    · rintro ⟨x,h⟩
      cases x with
      | r a => exact ⟨a,r.inj h⟩
      | sr a => cases h
    · rintro ⟨a,h⟩
      exact ⟨r a,congrArg r h⟩
  · rw [← ispEx08DoubleImage]
    constructor
    · rintro ⟨x,h⟩
      cases x with
      | r a => cases h
      | sr a => exact ⟨a,sr.inj h⟩
    · rintro ⟨a,h⟩
      exact ⟨sr a,congrArg sr h⟩

private theorem ispEx08EvenCard (n : ℕ) [NeZero n] :
    Nat.card (internalSemidirectEx08EvenSubgroup n)=2*n :=
  (Nat.card_congr (MonoidHom.ofInjective (f:=ispEx08EmbedEven n)
    (ispEx08EmbedEvenInjective n)).symm.toEquiv).trans DihedralGroup.nat_card

theorem internalSemidirectEx08EvenSubgroupComplements (n : ℕ) (bound : 2≤n) :
    (internalSemidirectEx08EvenSubgroup n).Normal ∧
    Nonempty (DihedralGroup n ≃* internalSemidirectEx08EvenSubgroup n) ∧
    (internalSemidirectEx08EvenSubgroup n).IsComplement'
      (Subgroup.zpowers (r (1 : ZMod (2*n))*sr 0)) := by
  let : NeZero n := ⟨by omega⟩
  let : NeZero (2*n) := ⟨by omega⟩
  let E := internalSemidirectEx08EvenSubgroup n
  let H := Subgroup.zpowers (r (1 : ZMod (2*n))*sr 0)
  have size := ispEx08EvenCard n
  have idx : E.index=2 := by
    have h := E.index_mul_card
    rw [show Nat.card E=2*n from size,DihedralGroup.nat_card] at h
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0<2*n) h
  have hOrder : orderOf (r (1 : ZMod (2*n))*sr 0)=2 := by rw [r_mul_sr,orderOf_sr]
  have hcard : Nat.card H=2 := (Nat.card_zpowers _).trans hOrder
  refine ⟨Subgroup.normal_of_index_eq_two idx,⟨MonoidHom.ofInjective (ispEx08EmbedEvenInjective n)⟩,?_⟩
  apply Subgroup.isComplement'_of_card_mul_and_disjoint
  · rw [show Nat.card E=2*n from size,hcard,DihedralGroup.nat_card,mul_comm]
  · apply disjoint_iff_inf_le.mpr
    rintro z ⟨hE,hH⟩
    rcases (ispEx08OrderTwoSubgroup _ hOrder z).mp hH with rfl|rfl
    · exact Subgroup.one_mem _
    · exfalso
      rw [r_mul_sr,zero_sub] at hE
      have parity := (internalSemidirectEx08EvenSubgroupCoordinates n (-1)).2.mp hE
      have hval : (-1 : ZMod (2*n)).val=2*n-1 := by
        have : Fact (1 < 2*n) := ⟨by omega⟩
        rw [ZMod.val_neg_of_ne_zero (1 : ZMod (2*n)),ZMod.val_one]
      obtain ⟨k,hk⟩ := parity
      omega

private theorem ispEx08UniqueNonidentityCentralOfNormalOrderTwo
    {G : Type*} [Group G] (K : Subgroup G) [K.Normal] (size : Nat.card K=2) :
    ∃ z : K, z≠1 ∧ (z : G)∈Subgroup.center G := by
  obtain ⟨z,hz,unique⟩ := (Nat.card_eq_two_iff' (1 : K)).mp size
  refine ⟨z,hz,Subgroup.mem_center_iff.mpr (fun g => ?_)⟩
  let w : K := ⟨g*z*g⁻¹,‹K.Normal›.conj_mem _ z.property g⟩
  have nonone : w≠1 := by
    intro eq
    apply hz
    apply Subtype.ext
    have we := congrArg (fun x : K => (x : G)) eq
    change g*(z : G)*g⁻¹=1 at we
    have eq1 := (eq_mul_inv_iff_mul_eq.mp we.symm)
    change (z : G)=1
    apply mul_left_cancel (a:=g)
    simpa only [one_mul,mul_one] using eq1.symm
  have equality := congrArg (fun x : K => (x : G)) (unique w nonone)
  change g*(z : G)*g⁻¹=z at equality
  exact (eq_mul_inv_iff_mul_eq.mp equality.symm).symm

theorem internalSemidirectEx08NormalComplementIffOdd (n : ℕ) (bound : 2≤n) :
    (∃ K : Subgroup (DihedralGroup (2*n)), K.Normal ∧
      (internalSemidirectEx08EvenSubgroup n).IsComplement' K) ↔ Odd n := by
  let : NeZero n := ⟨by omega⟩
  let : NeZero (2*n) := ⟨by omega⟩
  let E := internalSemidirectEx08EvenSubgroup n
  let z := r (↑n : ZMod (2*n))
  have hval : (↑n : ZMod (2*n)).val=n := by rw [ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]
  have heven : Even (2*n) := ⟨n,by omega⟩
  have central := dihedralCentreEven (n:=2*n) (by omega) heven
  rw [show 2*n/2=n by omega] at central
  have zCentral : z∈Subgroup.center (DihedralGroup (2*n)) := by rw [← SetLike.mem_coe,central]; simp [z]
  have zOrder : orderOf z=2 := by
    rw [show z=r (↑n : ZMod (2*n)) from rfl,DihedralGroup.orderOf_r,hval]
    rw [Nat.gcd_mul_left_left,Nat.mul_div_cancel _ (by omega : 0<n)]
  constructor
  · rintro ⟨K,hn,hK⟩
    let := hn
    have size : Nat.card K=2 := by
      have mul := hK.card_mul_card
      rw [ispEx08EvenCard n,DihedralGroup.nat_card] at mul
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0<2*n) (mul.trans (mul_comm _ _))
    obtain ⟨c,notOne,hc⟩ := ispEx08UniqueNonidentityCentralOfNormalOrderTwo K size
    rw [← SetLike.mem_coe,central] at hc
    rcases (show (c : DihedralGroup (2*n))=1 ∨ (c : DihedralGroup (2*n))=z by simpa [z] using hc) with h|h
    · exact (notOne (Subtype.ext h)).elim
    · by_contra notOdd
      have even : Even n := Nat.not_odd_iff_even.mp notOdd
      have zE := (internalSemidirectEx08EvenSubgroupCoordinates n (↑n)).1.mpr (hval.symm ▸ even)
      have both : (c : DihedralGroup (2*n)) ∈ E ⊓ K := ⟨h.symm ▸ zE,c.property⟩
      rw [disjoint_iff.mp hK.disjoint,Subgroup.mem_bot] at both
      exact notOne (Subtype.ext both)
  · intro odd
    refine ⟨Subgroup.zpowers z,?_,?_⟩
    · exact Subgroup.normal_of_le_center ((Subgroup.zpowers_le).mpr zCentral)
    · apply Subgroup.isComplement'_of_card_mul_and_disjoint
      · rw [ispEx08EvenCard n,Nat.card_zpowers,zOrder,DihedralGroup.nat_card,mul_comm]
      · apply disjoint_iff_inf_le.mpr
        rintro x ⟨hE,hK⟩
        rcases (ispEx08OrderTwoSubgroup z zOrder x).mp hK with rfl|rfl
        · exact Subgroup.one_mem _
        · exfalso
          have parity := (internalSemidirectEx08EvenSubgroupCoordinates n (↑n)).1.mp hE
          rw [hval] at parity
          exact (Nat.not_even_iff_odd.mpr odd) parity

end InternalSemidirectExerciseDihedral

end

section

section InternalSemidirectExerciseDihedralDetails

open DihedralGroup
open Arche.Lessons.Homomorphisms.Automorphisms

theorem internalSemidirectEx08EvenGeneratedBySquareAndReflection (n : ℕ) (bound : 2≤n) :
    internalSemidirectEx08EvenSubgroup n =
      Subgroup.closure ({(r (1 : ZMod (2*n)))^2,sr 0} : Set (DihedralGroup (2*n))) := by
  let : NeZero n := ⟨by omega⟩
  let : NeZero (2*n) := ⟨by omega⟩
  let K := Subgroup.closure ({(r (1 : ZMod (2*n)))^2,sr 0} : Set (DihedralGroup (2*n)))
  have two : ispEx08Double n (1 : ZMod n)=2 := by
    apply ZMod.val_injective (2*n)
    have : Fact (1 < n) := ⟨by omega⟩
    rw [ispEx08DoubleVal,ZMod.val_one]
    rw [show (2 : ZMod (2*n)) = (↑(2 : ℕ) : ZMod (2*n)) from rfl,ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]
  have z : ispEx08Double n 0=0 := map_zero _
  have xK : (r (1 : ZMod (2*n)))^2 ∈ K := Subgroup.subset_closure (Set.mem_insert _ _)
  have yK : (sr 0 : DihedralGroup (2*n))∈K := Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
  have allK (a : ZMod n) : r (ispEx08Double n a)∈K := by
    obtain ⟨k,rfl⟩ := ZMod.intCast_surjective a
    have result : ispEx08Double n (k : ZMod n) = (2 : ZMod (2*n)) * (k : ZMod (2*n)) := by
      rw [ispEx08Double,ZMod.lift_coe]; rfl
    rw [result,← r_zpow]
    exact K.zpow_mem (r_one_pow 2 ▸ xK) k
  apply le_antisymm
  · rintro x ⟨g,rfl⟩
    cases g with
    | r a => exact allK a
    | sr a =>
      change sr (ispEx08Double n a)∈K
      have prod := K.mul_mem yK (allK a)
      rwa [sr_mul_r,zero_add] at prod
  · apply (Subgroup.closure_le _).mpr
    intro g hg
    rcases (show g=(r (1 : ZMod (2*n)))^2 ∨ g=sr 0 by simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using hg)
      with rfl|rfl
    · exact ⟨r 1,by change r (ispEx08Double n 1) = _; rw [two,r_one_pow]; rfl⟩
    · exact ⟨sr 0,by change sr (ispEx08Double n 0) = _; rw [z]⟩

private theorem ispEx08CentreCardEven (m : ℕ) (size : 3 ≤ m) (even : Even m) :
    Nat.card (Subgroup.center (DihedralGroup m))=2 := by
  let : NeZero m := ⟨by omega⟩
  have neq : (1 : DihedralGroup m)≠r (↑(m/2) : ZMod m) := by
    intro eq
    have e : (0 : ZMod m)=(↑(m/2) : ZMod m) := r.inj eq
    have vals := congrArg ZMod.val e
    rw [ZMod.val_zero,ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)] at vals
    omega
  change (Subgroup.center (DihedralGroup m) : Set (DihedralGroup m)).ncard=2
  rw [dihedralCentreEven size even,Set.ncard_pair neq]

theorem internalSemidirectEx08EvenDihedralNotDirectProduct (n : ℕ) (size : 2≤n) (even : Even n) :
    ¬ Nonempty (DihedralGroup (2*n) ≃* (DihedralGroup n × Multiplicative (ZMod 2))) := by
  rintro ⟨e⟩
  by_cases ntwo : n=2
  · subst n
    have D2comm : IsMulCommutative (DihedralGroup 2) := DihedralGroup.commutative_iff.mpr (Or.inr rfl)
    have commute (x y : DihedralGroup 2 × Multiplicative (ZMod 2)) : x*y=y*x := by
      exact Prod.ext (D2comm.is_comm.comm x.1 y.1) (mul_comm x.2 y.2)
    have c : IsMulCommutative (DihedralGroup 4) :=
      ⟨⟨fun x y => e.injective ((e.map_mul x y).trans ((commute (e x) (e y)).trans (e.map_mul y x).symm))⟩⟩
    exact DihedralGroup.not_commutative (by decide : (4 : ℕ)≠1) (by decide : (4 : ℕ)≠2) c
  · have card := Nat.card_congr (Subgroup.centerCongr e).toEquiv
    rw [ispEx08CentreCardEven (2*n) (by omega) ⟨n,by omega⟩,Subgroup.center_prod,
      Nat.card_congr (Subgroup.prodEquiv _ _).toEquiv,Nat.card_prod,ispEx08CentreCardEven n (by omega) even,Subgroup.center_eq_top,
      Subgroup.card_top,ispExCyclicCard 2] at card
    omega

end InternalSemidirectExerciseDihedralDetails

end

section

section InternalSemidirectExercisesSmallCatalogues

open Arche.Lessons.Homomorphisms.Automorphisms
open Arche.Lessons.Homomorphisms.CharacteristicSubgroups
open Arche.Lessons.Homomorphisms.SimpleGroups

private theorem ispExPrimeSubgroupGenerator {G : Type*} [Group G] {p : ℕ} (prime : p.Prime)
    (H : Subgroup G) (size : Nat.card H=p) {x : G} (hx : x∈H) (ne : x≠1) :
    orderOf x=p ∧ Subgroup.zpowers x=H := by
  have div : orderOf x∣p := size ▸ H.orderOf_dvd_natCard hx
  have order := ((Nat.dvd_prime prime).mp div).resolve_left (fun h => ne (orderOf_eq_one_iff.mp h))
  have : Finite H := Nat.finite_of_card_ne_zero (size ▸ prime.ne_zero)
  exact ⟨order,Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hx) (by rw [Nat.card_zpowers,order,size])⟩

private theorem ispExOrderTwoGenerator {G : Type*} [Group G] (H : Subgroup G) (size : Nat.card H=2) :
    ∃ x : G, orderOf x=2 ∧ Subgroup.zpowers x=H := by
  obtain ⟨x,ne,_⟩ := (Nat.card_eq_two_iff' (1 : H)).mp size
  exact ⟨x,ispExPrimeSubgroupGenerator Nat.prime_two H size x.property (fun e => ne (Subtype.ext e))⟩

private theorem ispExOrderTwoLabelInj {G : Type*} [Group G] {x y : G}
    (hx : orderOf x=2) (hy : orderOf y=2) (eq : Subgroup.zpowers x=Subgroup.zpowers y) : x=y := by
  have mem : x∈Subgroup.zpowers y := eq ▸ Subgroup.mem_zpowers x
  exact ((ispEx08OrderTwoSubgroup y hy x).mp mem).resolve_left (fun h => by rw [h,orderOf_one] at hx; omega)

private theorem ispEx05S3Card : Nat.card AutomorphismsS3=6 := by rw [Nat.card_eq_fintype_card]; decide

private theorem ispEx05A3Card : Nat.card (alternatingGroup (Fin 3))=3 := by
  rw [Nat.card_eq_fintype_card]; decide

private def ispExS3Transposition (i : Fin 3) : AutomorphismsS3 :=
  ![Equiv.swap 0 1,Equiv.swap 0 2,Equiv.swap 1 2] i

def internalSemidirectEx05S3Complement (i : Fin 3) : Subgroup AutomorphismsS3 :=
  Subgroup.zpowers (ispExS3Transposition i)

private theorem ispExS3TranspositionOrder (i : Fin 3) : orderOf (ispExS3Transposition i)=2 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  apply orderOf_eq_prime
  · exact (by decide : ∀ i, (ispExS3Transposition i)^2=1) i
  · exact (by decide : ∀ i, ispExS3Transposition i≠1) i

theorem internalSemidirectEx05S3Complements (H : Subgroup AutomorphismsS3) :
    (alternatingGroup (Fin 3)).IsComplement' H ↔
      ∃ i : Fin 3, H=internalSemidirectEx05S3Complement i := by
  constructor
  · intro comp
    have card := comp.card_mul_card
    rw [ispEx05A3Card,ispEx05S3Card] at card
    change 3 * Nat.card H=3*2 at card
    obtain ⟨x,hx,eq⟩ := ispExOrderTwoGenerator H (Nat.eq_of_mul_eq_mul_left (by decide) card)
    have ne : x≠1 := fun e => by rw [e,orderOf_one] at hx; omega
    have sq : x^2=1 := orderOf_dvd_iff_pow_eq_one.mp (by rw [hx])
    obtain ⟨i,hi⟩ := (by decide : ∀ x : AutomorphismsS3, x≠1 → x^2=1 →
      ∃ i : Fin 3, x=ispExS3Transposition i) x ne sq
    exact ⟨i,eq.symm.trans (congrArg Subgroup.zpowers hi)⟩
  · rintro ⟨i,rfl⟩
    have card : Nat.card (internalSemidirectEx05S3Complement i)=2 :=
      (Nat.card_zpowers _).trans (ispExS3TranspositionOrder _)
    apply Subgroup.isComplement'_of_coprime
    · rw [ispEx05A3Card,card,ispEx05S3Card]
    · rw [ispEx05A3Card,card]; decide

theorem internalSemidirectEx05S3OnlyProperNormal (N : Subgroup AutomorphismsS3)
    (hN : N.Normal) (nontrivial : N≠⊥) (proper : N≠⊤) :
    N=alternatingGroup (Fin 3) := by
  have canonical := (simpleExamplesS3NormalsAndMaximal N).1.mp hN
  have coincide : simpleExamplesS3Alternating=alternatingGroup (Fin 3) := by
    ext x
    change x ∈ ({1,automorphismsS3cycle,automorphismsS3cycle⁻¹} : Finset AutomorphismsS3) ↔ Equiv.Perm.sign x=1
    revert x
    decide
  exact ((canonical.resolve_left nontrivial).resolve_right proper).trans coincide

theorem internalSemidirectEx05S3ThreeComplements :
    Nat.card {H : Subgroup AutomorphismsS3 // (alternatingGroup (Fin 3)).IsComplement' H}=3 := by
  let f (i : Fin 3) : {H : Subgroup AutomorphismsS3 // (alternatingGroup (Fin 3)).IsComplement' H} :=
    ⟨internalSemidirectEx05S3Complement i,(internalSemidirectEx05S3Complements _).mpr ⟨i,rfl⟩⟩
  have inj : Function.Injective f := by
    intro i j eq
    have same := ispExOrderTwoLabelInj (ispExS3TranspositionOrder i) (ispExS3TranspositionOrder j)
      (congrArg Subtype.val eq)
    exact (by decide : ∀ i j, ispExS3Transposition i=ispExS3Transposition j → i=j) i j same
  have surj : Function.Surjective f := by
    intro H
    obtain ⟨i,hi⟩ := (internalSemidirectEx05S3Complements H.val).mp H.property
    exact ⟨i,Subtype.ext hi.symm⟩
  exact (Nat.card_congr (Equiv.ofBijective f ⟨inj,surj⟩).symm).trans (Nat.card_fin 3)

theorem internalSemidirectEx06S3SingleConjugacyClass (H K : Subgroup AutomorphismsS3)
    (hH : (alternatingGroup (Fin 3)).IsComplement' H) (hK : (alternatingGroup (Fin 3)).IsComplement' K) :
    ∃ x : AutomorphismsS3, H.map (MulAut.conj x).toMonoidHom=K := by
  obtain ⟨i,rfl⟩ := (internalSemidirectEx05S3Complements H).mp hH
  obtain ⟨j,rfl⟩ := (internalSemidirectEx05S3Complements K).mp hK
  obtain ⟨x,hx⟩ := (by decide : ∀ i j, ∃ x : AutomorphismsS3,
    x*ispExS3Transposition i*x⁻¹=ispExS3Transposition j) i j
  refine ⟨x,?_⟩
  unfold internalSemidirectEx05S3Complement
  rw [MonoidHom.map_zpowers]
  exact congrArg Subgroup.zpowers hx

private abbrev IspExQ8 := QuaternionGroup 2
private def ispExQuaternionI : IspExQ8 := QuaternionGroup.a 1
private def ispExQuaternionMinusOne : IspExQ8 := QuaternionGroup.a 2

private theorem ispExQ8Card : Nat.card IspExQ8=8 := by rw [Nat.card_eq_fintype_card,QuaternionGroup.card]

private theorem ispExQ8OnlyInvolution (x : IspExQ8) :
    orderOf x=2 ↔ x=ispExQuaternionMinusOne := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [orderOf_eq_prime_iff]
  exact (by decide : ∀ x : IspExQ8, x^2=1 ∧ x≠1 ↔ x=ispExQuaternionMinusOne) x

theorem internalSemidirectEx05QuaternionNoComplement (N H : Subgroup IspExQ8)
    (nNe : N≠⊥) (hNe : H≠⊥) : ¬ N.IsComplement' H := by
  intro comp
  have product := comp.card_mul_card
  rw [ispExQ8Card] at product
  have nlow : 1<Nat.card N := lt_of_le_of_ne (Nat.succ_le_iff.mpr Nat.card_pos)
    (fun e => nNe (Subgroup.card_eq_one.mp e.symm))
  have hlow : 1<Nat.card H := lt_of_le_of_ne (Nat.succ_le_iff.mpr Nat.card_pos)
    (fun e => hNe (Subgroup.card_eq_one.mp e.symm))
  have ndvd : 2∣Nat.card N := by
    have aux (n h : ℕ) (p : n*h=8) (ln : 1<n) (lh : 1<h) : 2∣n := by
      have nle : n≤8 := Nat.le_of_dvd (by decide) ⟨h,p.symm⟩
      interval_cases n <;> omega
    exact aux _ _ product nlow hlow
  have hdvd : 2∣Nat.card H := by
    have : Nat.card H*Nat.card N=8 := by rwa [mul_comm]
    have aux (n h : ℕ) (p : n*h=8) (ln : 1<n) (lh : 1<h) : 2∣n := by
      have nle : n≤8 := Nat.le_of_dvd (by decide) ⟨h,p.symm⟩
      interval_cases n <;> omega
    exact aux _ _ this hlow nlow
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have lies (K : Subgroup IspExQ8) (dvd : 2∣Nat.card K) : ispExQuaternionMinusOne∈K := by
    obtain ⟨k,hk⟩ := exists_prime_orderOf_dvd_card' 2 dvd
    have ord : orderOf (k : IspExQ8)=2 := (orderOf_injective K.subtype Subtype.val_injective k).trans hk
    exact (ispExQ8OnlyInvolution k).mp ord ▸ k.property
  have both : ispExQuaternionMinusOne∈N⊓H := ⟨lies N ndvd,lies H hdvd⟩
  rw [disjoint_iff.mp comp.disjoint,Subgroup.mem_bot] at both
  exact (by decide : ispExQuaternionMinusOne≠1) both

theorem internalSemidirectEx07QuaternionPrimeIndexNoComplement :
    (Subgroup.zpowers ispExQuaternionI).Normal ∧ (Subgroup.zpowers ispExQuaternionI).index=2 ∧
    (∀ x : IspExQ8, x∉Subgroup.zpowers ispExQuaternionI → orderOf x=4) ∧
    ¬ ∃ H, (Subgroup.zpowers ispExQuaternionI).IsComplement' H := by
  let N := Subgroup.zpowers ispExQuaternionI
  have nsize : Nat.card N=4 := (Nat.card_zpowers _).trans QuaternionGroup.orderOf_a_one
  have nidx : N.index=2 := by
    have h := N.index_mul_card
    rw [ispExQ8Card,nsize] at h
    omega
  have allA (k : ZMod 4) : QuaternionGroup.a k∈N := by
    have eq : QuaternionGroup.a k = ispExQuaternionI^k.val := by
      unfold ispExQuaternionI
      rw [QuaternionGroup.a_one_pow,ZMod.natCast_zmod_val]
    rw [eq]
    exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _
  refine ⟨Subgroup.normal_of_index_eq_two nidx,nidx,?_,?_⟩
  · rintro (k|k) out
    · exact (out (allA k)).elim
    · exact QuaternionGroup.orderOf_xa k
  · rintro ⟨H,comp⟩
    have hsize := comp.symm.index_eq_card
    rw [nidx] at hsize
    apply internalSemidirectEx05QuaternionNoComplement N H
    · intro eq
      rw [eq,Subgroup.card_bot] at nsize
      omega
    · intro eq
      rw [eq,Subgroup.card_bot] at hsize
      omega
    · exact comp

end InternalSemidirectExercisesSmallCatalogues

end

section

section InternalSemidirectExerciseReflectionCatalogues

open DihedralGroup
open Arche.Lessons.Homomorphisms.Automorphisms
open Arche.Lessons.Homomorphisms.CharacteristicSubgroups

private def ispExOutsideInvolutions {G : Type*} [Group G] (N : Subgroup G) :=
  {x : G // x^2=1 ∧ x≠1 ∧ x∉N}

private noncomputable def ispExComplementEquivOutsideInvolutions {G : Type*} [Group G]
    (N : Subgroup G) (idx : N.index=2) :
    ispExOutsideInvolutions N ≃ {H : Subgroup G // N.IsComplement' H} := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let f (x : ispExOutsideInvolutions N) : {H : Subgroup G // N.IsComplement' H} :=
    ⟨Subgroup.zpowers x.val,by
      have order := orderOf_eq_prime x.property.1 x.property.2.1
      apply ispExComplementOfFactors
      · intro g
        let := Subgroup.normal_of_index_eq_two idx
        have card : Nat.card (G ⧸ N)=2 := idx
        have xq : (QuotientGroup.mk' N x.val)≠1 :=
          fun e => x.property.2.2 ((QuotientGroup.eq_one_iff _).mp e)
        obtain ⟨q,hq,unique⟩ := (Nat.card_eq_two_iff' (1 : G ⧸ N)).mp card
        have options : QuotientGroup.mk' N g=1 ∨ QuotientGroup.mk' N g=QuotientGroup.mk' N x.val := by
          by_cases h : QuotientGroup.mk' N g=1
          · exact Or.inl h
          · exact Or.inr ((unique _ h).trans (unique _ xq).symm)
        rcases options with one|other
        · exact ⟨⟨g,(QuotientGroup.eq_one_iff _).mp one⟩,1,mul_one _⟩
        · have mem : g*x.val⁻¹∈N := by
            apply (QuotientGroup.eq_one_iff _).mp
            change QuotientGroup.mk' N (g*x.val⁻¹)=1
            rw [map_mul,map_inv,other,mul_inv_cancel]
          exact ⟨⟨_,mem⟩,⟨x.val,Subgroup.mem_zpowers _⟩,inv_mul_cancel_right _ _⟩
      · apply bot_unique
        rintro y ⟨hN,hH⟩
        rcases (ispEx08OrderTwoSubgroup x.val order y).mp hH with rfl|rfl
        · exact Subgroup.one_mem _
        · exact (x.property.2.2 hN).elim⟩
  apply Equiv.ofBijective f
  constructor
  · intro x y eq
    exact Subtype.ext (ispExOrderTwoLabelInj (orderOf_eq_prime x.property.1 x.property.2.1)
      (orderOf_eq_prime y.property.1 y.property.2.1) (congrArg Subtype.val eq))
  · intro H
    have size : Nat.card H.val=2 := H.property.symm.index_eq_card.symm.trans idx
    obtain ⟨x,order,eq⟩ := ispExOrderTwoGenerator H.val size
    have sq : x^2=1 := orderOf_dvd_iff_pow_eq_one.mp (by rw [order])
    have ne : x≠1 := fun e => by rw [e,orderOf_one] at order; omega
    have out : x∉N := by
      intro hx
      have both : x∈N⊓H.val := ⟨hx,eq ▸ Subgroup.mem_zpowers x⟩
      rw [disjoint_iff.mp H.property.disjoint,Subgroup.mem_bot] at both
      exact ne both
    exact ⟨⟨x,sq,ne,out⟩,Subtype.ext eq⟩

private abbrev IspD4R := characteristicD4Rotations
private abbrev IspD4K0 := characteristicD4K₁
private abbrev IspD4K1 := characteristicD4K₂
private abbrev IspD4Z := characteristicD4Centre

private def ispExD4RotSet : Finset AutomorphismsD4 :=
  {1,automorphismsD4r,automorphismsD4r^2,automorphismsD4r^3}
private def ispExD4K0Set : Finset AutomorphismsD4 :=
  {1,automorphismsD4r^2,automorphismsD4s,automorphismsD4r^2*automorphismsD4s}
private def ispExD4K1Set : Finset AutomorphismsD4 :=
  {1,automorphismsD4r^2,automorphismsD4r*automorphismsD4s,automorphismsD4r^3*automorphismsD4s}
private def ispExD4CentreSet : Finset AutomorphismsD4 := {1,automorphismsD4r^2}

private theorem ispExD4Size : Nat.card AutomorphismsD4=8 := DihedralGroup.nat_card

private theorem ispExD4NormalFourIndex (H : Subgroup AutomorphismsD4) (h : Nat.card H=4) :
    H.index=2 := by
  have eq := H.index_mul_card
  rw [h,ispExD4Size] at eq
  omega

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 15000 in
theorem internalSemidirectEx05DihedralOrderFourSubgroups (H : Subgroup AutomorphismsD4) :
    Nat.card H=4 ↔ H=IspD4R ∨ H=IspD4K0 ∨ H=IspD4K1 := by
  classical
  constructor
  · intro size
    let hs : (H : Set AutomorphismsD4).Finite := Set.toFinite _
    let S := hs.toFinset
    have hS : (S : Set AutomorphismsD4)=(H : Set AutomorphismsD4) := hs.coe_toFinset
    have sCard : S.card=4 := (Set.ncard_coe_finset S).symm.trans ((congrArg Set.ncard hS).trans size)
    have mem (x : AutomorphismsD4) : x∈S ↔ x∈H :=
      Iff.trans Finset.mem_coe.symm (Set.ext_iff.mp hS x)
    have closed : ∀ a ∈ S, ∀ b ∈ S, a*b⁻¹∈S :=
      fun x hx y hy => (mem _).mpr (H.mul_mem ((mem _).mp hx) (H.inv_mem ((mem _).mp hy)))
    have all : ∀ S ∈ (Finset.univ : Finset AutomorphismsD4).powerset, S.card=4 → 1∈S →
        (∀ x∈S, ∀ y∈S, x*y⁻¹∈S) → S=ispExD4RotSet ∨ S=ispExD4K0Set ∨ S=ispExD4K1Set := by decide
    have cases := all S (Finset.mem_powerset.mpr (Finset.subset_univ _)) sCard ((mem 1).mpr H.one_mem) closed
    have cast (T : Finset AutomorphismsD4) (K : Subgroup AutomorphismsD4) (e : S=T)
        (k : (K : Set AutomorphismsD4)=T) : H=K :=
      SetLike.coe_injective (hS.symm.trans ((congrArg (fun t : Finset AutomorphismsD4 => (t : Set AutomorphismsD4)) e).trans k.symm))
    exact cases.imp (fun e => cast _ _ e rfl) (Or.imp (fun e => cast _ _ e rfl) (fun e => cast _ _ e rfl))
  · rintro (rfl|rfl|rfl)
    · exact (Nat.card_eq_finsetCard ispExD4RotSet).trans (by decide)
    · exact (Nat.card_eq_finsetCard ispExD4K0Set).trans (by decide)
    · exact (Nat.card_eq_finsetCard ispExD4K1Set).trans (by decide)

theorem internalSemidirectEx05DihedralNormalSubgroups (H : Subgroup AutomorphismsD4)
    (hH : H.Normal) (nOne : H≠⊥) (nAll : H≠⊤) :
    H=IspD4Z ∨ H=IspD4R ∨ H=IspD4K0 ∨ H=IspD4K1 := by
  have d := H.card_subgroup_dvd_card
  rw [ispExD4Size] at d
  have low : 1<Nat.card H := lt_of_le_of_ne (Nat.succ_le_iff.mpr Nat.card_pos)
    (fun e => nOne (Subgroup.card_eq_one.mp e.symm))
  have high : Nat.card H<8 := by
    have bound := Nat.le_of_dvd (by decide) d
    exact lt_of_le_of_ne bound (fun e => nAll ((Subgroup.card_eq_iff_eq_top (H:=H)).mp (e.trans ispExD4Size.symm)))
  have cases : Nat.card H=2 ∨ Nat.card H=4 := by
    have hc : ∀ k : Fin 8, 1<k.val → k.val∣8 → k.val=2 ∨ k.val=4 := by decide
    exact hc ⟨_,high⟩ low d
  rcases cases with two|four
  · left
    let := hH
    obtain ⟨z,nonzero,central⟩ := ispEx08UniqueNonidentityCentralOfNormalOrderTwo H two
    have inCentre := central
    rw [← SetLike.mem_coe,
      Arche.Lessons.Homomorphisms.Automorphisms.dihedralCentreEven (n:=4) (by decide) (by decide)] at inCentre
    have alternatives : (z : AutomorphismsD4)=1 ∨ (z : AutomorphismsD4)=automorphismsD4r^2 := by
      simpa [automorphismsD4r,r_pow] using inCentre
    have zname := alternatives.resolve_left (fun e => nonzero (Subtype.ext e))
    have order := ispExPrimeSubgroupGenerator Nat.prime_two H two z.property
      (fun e => nonzero (Subtype.ext e))
    refine order.2.symm.trans ?_
    rw [zname]
    apply SetLike.coe_injective
    ext x
    change x∈Subgroup.zpowers (automorphismsD4r^2) ↔ x∈ispExD4CentreSet
    rw [ispEx08OrderTwoSubgroup _ (zname ▸ order.1)]
    simp [ispExD4CentreSet]
  · exact Or.inr ((internalSemidirectEx05DihedralOrderFourSubgroups H).mp four)

theorem internalSemidirectEx05DihedralCentreNoComplement :
    ¬ ∃ H, IspD4Z.IsComplement' H := by
  rintro ⟨H,comp⟩
  have eq := comp.card_mul_card
  have zcard : Nat.card IspD4Z=2 := (Nat.card_eq_finsetCard ispExD4CentreSet).trans (by decide)
  rw [zcard,ispExD4Size] at eq
  change 2 * Nat.card H=2*4 at eq
  have contains : automorphismsD4r^2∈H := by
    rcases (internalSemidirectEx05DihedralOrderFourSubgroups H).mp (Nat.eq_of_mul_eq_mul_left (by decide) eq) with rfl|rfl|rfl
    · change automorphismsD4r^2∈ispExD4RotSet
      decide
    · change automorphismsD4r^2∈ispExD4K0Set
      decide
    · change automorphismsD4r^2∈ispExD4K1Set
      decide
  have both : automorphismsD4r^2∈IspD4Z⊓H := ⟨(by decide : automorphismsD4r^2∈ispExD4CentreSet),contains⟩
  rw [disjoint_iff.mp comp.disjoint,Subgroup.mem_bot] at both
  exact (by decide : automorphismsD4r^2≠1) both

theorem internalSemidirectEx05DihedralComplementCounts :
    Nat.card {H : Subgroup AutomorphismsD4 // IspD4R.IsComplement' H}=4 ∧
    Nat.card {H : Subgroup AutomorphismsD4 // IspD4K0.IsComplement' H}=2 ∧
    Nat.card {H : Subgroup AutomorphismsD4 // IspD4K1.IsComplement' H}=2 := by
  have rsize : Nat.card IspD4R=4 := (Nat.card_eq_finsetCard ispExD4RotSet).trans (by decide)
  have k0size : Nat.card IspD4K0=4 := (Nat.card_eq_finsetCard ispExD4K0Set).trans (by decide)
  have k1size : Nat.card IspD4K1=4 := (Nat.card_eq_finsetCard ispExD4K1Set).trans (by decide)
  rw [Nat.card_congr (ispExComplementEquivOutsideInvolutions _ (ispExD4NormalFourIndex _ rsize)).symm,
    Nat.card_congr (ispExComplementEquivOutsideInvolutions _ (ispExD4NormalFourIndex _ k0size)).symm,
    Nat.card_congr (ispExComplementEquivOutsideInvolutions _ (ispExD4NormalFourIndex _ k1size)).symm]
  change Nat.card {x : AutomorphismsD4 // x^2=1 ∧ x≠1 ∧ x∉ispExD4RotSet}=4 ∧
    Nat.card {x : AutomorphismsD4 // x^2=1 ∧ x≠1 ∧ x∉ispExD4K0Set}=2 ∧
    Nat.card {x : AutomorphismsD4 // x^2=1 ∧ x≠1 ∧ x∉ispExD4K1Set}=2
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  decide

theorem internalSemidirectEx06DihedralReflectionClasses :
    (∀ i : ZMod 4, (∃ g : AutomorphismsD4, g*(sr 0)*g⁻¹=sr i) ↔ i=0 ∨ i=2) ∧
    (∀ i : ZMod 4, (∃ g : AutomorphismsD4, g*(r 1*sr 0)*g⁻¹=sr i) ↔ i=1 ∨ i=3) ∧
    automorphismsD4r*automorphismsD4s*automorphismsD4r⁻¹=automorphismsD4r^2*automorphismsD4s ∧
    automorphismsD4r*(automorphismsD4r*automorphismsD4s)*automorphismsD4r⁻¹=
      automorphismsD4r^3*automorphismsD4s := by decide

end InternalSemidirectExerciseReflectionCatalogues

end

section

section InternalSemidirectExercisePermutationCatalogues

open Arche.Lessons.Homomorphisms.CharacteristicSubgroups
open Arche.Lessons.Homomorphisms.SimpleGroups

private abbrev IspS4 := Equiv.Perm (Fin 4)
private abbrev IspA4 := alternatingGroup (Fin 4)
private abbrev IspS4Klein := simpleExamplesS4Klein

private theorem ispExS4Card : Nat.card IspS4=24 := by
  rw [Nat.card_eq_fintype_card]; decide

private theorem ispExA4Card : Nat.card IspA4=12 := by
  rw [Nat.card_eq_fintype_card]; decide

private def ispExA4RepresentativePerm (i : Fin 4) : IspS4 :=
  ![Equiv.swap 1 2 * Equiv.swap 2 3, Equiv.swap 0 2 * Equiv.swap 2 3,
    Equiv.swap 0 1 * Equiv.swap 1 3, Equiv.swap 0 1 * Equiv.swap 1 2] i

private def ispExA4Representative (i : Fin 4) : IspA4 :=
  ⟨ispExA4RepresentativePerm i,Equiv.Perm.mem_alternatingGroup.mpr
    ((by decide : ∀ i : Fin 4, Equiv.Perm.sign (ispExA4RepresentativePerm i)=1) i)⟩

private def ispExA4Double (a b c d : Fin 4) (sign :
    Equiv.Perm.sign (Equiv.swap a b * Equiv.swap c d)=1) : IspA4 :=
  ⟨_,Equiv.Perm.mem_alternatingGroup.mpr sign⟩

private def ispExA4KleinSet : Finset IspA4 :=
  {1,ispExA4Double 0 1 2 3 (by decide),ispExA4Double 0 2 1 3 (by decide),
    ispExA4Double 0 3 1 2 (by decide)}

private theorem ispExA4KleinCard : Nat.card characteristicA4Klein=4 :=
  (Nat.card_eq_finsetCard ispExA4KleinSet).trans (by decide)

private theorem ispExA4RepOrder (i : Fin 4) : orderOf (ispExA4Representative i)=3 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  apply orderOf_eq_prime
  · exact (by decide : ∀ i, (ispExA4Representative i)^3=1) i
  · exact (by decide : ∀ i, ispExA4Representative i≠1) i

private theorem ispExA4CyclicMembership (i : Fin 4) (x : IspA4) :
    x ∈ Subgroup.zpowers (ispExA4Representative i) ↔
      x=1 ∨ x=ispExA4Representative i ∨ x=(ispExA4Representative i)⁻¹ := by
  let c := ispExA4Representative i
  have inv : c^(2 : ℤ)=c⁻¹ := by
    change (ispExA4Representative i)^2=(ispExA4Representative i)⁻¹
    exact (by decide : ∀ i, (ispExA4Representative i)^2=(ispExA4Representative i)⁻¹) i
  constructor
  · intro hx
    obtain ⟨k,rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    have reduce : c^k=c^(k%3) := by
      have h := zpow_mod_orderOf c k
      rw [show orderOf c=3 from ispExA4RepOrder i] at h
      exact h.symm
    rw [reduce]
    have low := Int.emod_nonneg k (by decide : (3 : ℤ)≠0)
    have high := Int.emod_lt_of_pos k (by decide : (0 : ℤ)<3)
    rcases (show k%3=0 ∨ k%3=1 ∨ k%3=2 by omega) with h|h|h
    · exact Or.inl (h ▸ zpow_zero _)
    · exact Or.inr (Or.inl (h ▸ zpow_one _))
    · exact Or.inr (Or.inr (h ▸ inv))
  · rintro (rfl|rfl|rfl)
    · exact Subgroup.one_mem _
    · exact Subgroup.mem_zpowers _
    · exact Subgroup.inv_mem _ (Subgroup.mem_zpowers _)

theorem internalSemidirectEx05A4NormalComplementCatalogue (N H : Subgroup IspA4)
    (hN : N.Normal) (nOne : N≠⊥) (nAll : N≠⊤) :
    N=characteristicA4Klein ∧
    (N.IsComplement' H ↔ ∃ i : Fin 4, Subgroup.zpowers (ispExA4Representative i)=H) := by
  have isKlein := (((characteristicA4Types N).1.mp hN).resolve_left nOne).resolve_right nAll
  refine ⟨isKlein,?_⟩
  subst N
  have ksize := ispExA4KleinCard
  constructor
  · intro comp
    have mul := comp.card_mul_card
    rw [ksize,ispExA4Card] at mul
    have size : Nat.card H=3 := by omega
    let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    obtain ⟨x,ord⟩ := exists_prime_orderOf_dvd_card' 3 (by rw [size])
    have realOrd : orderOf (x : IspA4)=3 :=
      (orderOf_injective H.subtype Subtype.val_injective x).trans ord
    have ne : (x : IspA4)≠1 := fun e => by rw [e,orderOf_one] at realOrd; omega
    have cube : (x : IspA4)^3=1 := orderOf_dvd_iff_pow_eq_one.mp (by rw [realOrd])
    obtain ⟨i,hi⟩ := (by decide : ∀ x : IspA4, x≠1 → x^3=1 →
      ∃ i, x=ispExA4Representative i ∨ x=(ispExA4Representative i)⁻¹) x ne cube
    have gen := (ispExPrimeSubgroupGenerator Nat.prime_three H size x.property ne).2
    exact ⟨i,by
      rcases hi with eq|eq
      · rwa [eq] at gen
      · rwa [eq,Subgroup.zpowers_inv] at gen⟩
  · rintro ⟨i,rfl⟩
    have size : Nat.card (Subgroup.zpowers (ispExA4Representative i))=3 :=
      (Nat.card_zpowers _).trans (ispExA4RepOrder _)
    apply Subgroup.isComplement'_of_coprime
    · rw [ksize,size,ispExA4Card]
    · rw [ksize,size]; decide

theorem internalSemidirectEx05A4FourComplements :
    Nat.card {H : Subgroup IspA4 // characteristicA4Klein.IsComplement' H}=4 := by
  have hN := (characteristicA4Types characteristicA4Klein).1.mpr (.inr (.inl rfl))
  have card := ispExA4KleinCard
  have nOne : characteristicA4Klein≠⊥ := by intro e; rw [e,Subgroup.card_bot] at card; omega
  have nAll : characteristicA4Klein≠⊤ := by intro e; rw [e,Subgroup.card_top,ispExA4Card] at card; omega
  let list (H : Subgroup IspA4) := (internalSemidirectEx05A4NormalComplementCatalogue
    characteristicA4Klein H hN nOne nAll).2
  let f (i : Fin 4) : {H : Subgroup IspA4 // characteristicA4Klein.IsComplement' H} :=
    ⟨_,(list _).mpr ⟨i,rfl⟩⟩
  have inj : Function.Injective f := by
    intro i j eq
    have same := congrArg Subtype.val eq
    change Subgroup.zpowers (ispExA4Representative i)=Subgroup.zpowers (ispExA4Representative j) at same
    have mem : ispExA4Representative i∈Subgroup.zpowers (ispExA4Representative j) :=
      same ▸ Subgroup.mem_zpowers _
    have choices := (ispExA4CyclicMembership j _).mp mem
    exact (by decide : ∀ i j, (ispExA4Representative i=1 ∨
      ispExA4Representative i=ispExA4Representative j ∨
      ispExA4Representative i=(ispExA4Representative j)⁻¹) → i=j) i j choices
  have surj : Function.Surjective f := fun H => by
    obtain ⟨i,eq⟩ := (list H.val).mp H.property
    exact ⟨i,Subtype.ext eq⟩
  exact (Nat.card_congr (Equiv.ofBijective f ⟨inj,surj⟩).symm).trans (Nat.card_fin 4)

private def ispExS4Stabiliser (i : Fin 4) : Subgroup IspS4 where
  carrier := {g | g i=i}
  one_mem' := rfl
  mul_mem' {g h} hg hh := by change g (h i)=i; rw [hh]; exact hg
  inv_mem' {g} hg := by change g i=i at hg; change g.symm i=i; exact (congrArg g.symm hg).symm.trans (g.symm_apply_apply i)

private theorem ispExS4StabiliserCard (i : Fin 4) : Nat.card (ispExS4Stabiliser i)=6 := by
  change Nat.card {g : IspS4 // g i=i}=6
  exact (by decide : ∀ i, Fintype.card {g : IspS4 // g i=i}=6) i |> (Nat.card_eq_fintype_card.trans ·)

private def ispExS4KleinSet : Finset IspS4 :=
  {1,Equiv.swap 0 1*Equiv.swap 2 3,Equiv.swap 0 2*Equiv.swap 1 3,Equiv.swap 0 3*Equiv.swap 1 2}

private theorem ispExS4KleinCard : Nat.card IspS4Klein=4 :=
  (Nat.card_eq_finsetCard ispExS4KleinSet).trans (by decide)

private theorem ispExS4UniqueSylowThree (H : Subgroup IspS4) (size : Nat.card H=6)
    (x : H) (order : orderOf x=3) : (Subgroup.zpowers x).Normal := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let P := Subgroup.zpowers x
  have card : Nat.card P=3 := (Nat.card_zpowers _).trans order
  have idx : P.index=2 := by
    have mul := P.index_mul_card
    rw [card,size] at mul
    omega
  exact Subgroup.normal_of_index_eq_two idx

theorem internalSemidirectEx05S4OrderSixStabilisers (H : Subgroup IspS4) (size : Nat.card H=6) :
    ∃ i : Fin 4, H=ispExS4Stabiliser i := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨x,order⟩ := exists_prime_orderOf_dvd_card' 3 (by rw [size]; decide)
  have ord : orderOf (x : IspS4)=3 := (orderOf_injective H.subtype Subtype.val_injective x).trans order
  have ne : (x : IspS4)≠1 := fun eq => by rw [eq,orderOf_one] at ord; omega
  have cube : (x : IspS4)^3=1 := orderOf_dvd_iff_pow_eq_one.mp (by rw [ord])
  obtain ⟨i,fix,unique⟩ := (by decide : ∀ x : IspS4, x≠1 → x^3=1 → ∃ i : Fin 4, x i=i ∧ ∀ j, x j=j → j=i) x ne cube
  have normal := ispExS4UniqueSylowThree H size x order
  refine ⟨i,Subgroup.eq_of_le_of_card_ge ?_ ((ispExS4StabiliserCard i).trans size.symm).le⟩
  intro g gH
  let h : H := ⟨g,gH⟩
  obtain ⟨k,eq⟩ := Subgroup.mem_zpowers_iff.mp (normal.conj_mem x (Subgroup.mem_zpowers x) h)
  have ambient := congrArg (fun y : H => (y : IspS4)) eq
  change (x : IspS4)^k=g * (x : IspS4)*g⁻¹ at ambient
  have fixes (y : IspS4) (hy : y i=i) (k : ℤ) : (y^k) i=i := by
    have : y∈ispExS4Stabiliser i := hy
    exact (ispExS4Stabiliser i).zpow_mem this k
  have xFixGp : (x : IspS4) (g i)=g i := by
    have conjFix : (g * (x : IspS4)*g⁻¹) (g i)=g i := by
      change g ((x : IspS4) (g.symm (g i)))=g i
      rw [Equiv.symm_apply_apply,fix]
    rw [← ambient] at conjFix
    have notOne : (x : IspS4)^k≠1 := by
      intro one
      rw [ambient] at one
      apply ne
      have eq := congrArg (fun a : IspS4 => g⁻¹*a*g) one
      simpa only [mul_assoc,inv_mul_cancel_left,inv_mul_cancel,one_mul,mul_one] using eq
    have powFixed := (by decide : ∀ c : IspS4, ∀ e : Fin 3, ∀ j : Fin 4,
      c^3=1 → c^e.val≠1 → (c^e.val) j=j → c j=j) x
    have reduce : (x : IspS4)^k=(x : IspS4)^(k%3).toNat := by
      have h := zpow_mod_orderOf (x : IspS4) k
      rw [ord] at h
      change (x : IspS4)^(k%3)=(x : IspS4)^k at h
      rw [← show (↑(k%3).toNat : ℤ)=k%3 by omega,zpow_natCast] at h
      exact h.symm
    let e : Fin 3 := ⟨(k%3).toNat,by omega⟩
    rw [reduce] at conjFix notOne
    exact powFixed e (g i) cube notOne conjFix
  exact unique (g i) xFixGp

theorem internalSemidirectEx05S4KleinFourComplements (H : Subgroup IspS4) :
    IspS4Klein.IsComplement' H ↔ ∃ i, H=ispExS4Stabiliser i := by
  constructor
  · intro comp
    have eq := comp.card_mul_card
    rw [ispExS4KleinCard,ispExS4Card] at eq
    change 4*Nat.card H=4*6 at eq
    exact internalSemidirectEx05S4OrderSixStabilisers H (Nat.eq_of_mul_eq_mul_left (by decide) eq)
  · rintro ⟨i,rfl⟩
    apply Subgroup.isComplement'_of_card_mul_and_disjoint
    · rw [ispExS4KleinCard,ispExS4StabiliserCard,ispExS4Card]
    · apply disjoint_iff_inf_le.mpr
      rintro x ⟨hx,fix⟩
      change x i=i at fix
      apply Subgroup.mem_bot.mpr
      exact (by decide : ∀ x : IspS4, ∀ i : Fin 4, x∈ispExS4KleinSet → x i=i → x=1) x i hx fix

theorem internalSemidirectEx05S4ComplementCounts :
    Nat.card {H : Subgroup IspS4 // IspS4Klein.IsComplement' H}=4 ∧
    Nat.card {H : Subgroup IspS4 // (alternatingGroup (Fin 4)).IsComplement' H}=6 := by
  constructor
  · let f (i : Fin 4) : {H : Subgroup IspS4 // IspS4Klein.IsComplement' H} :=
      ⟨_,(internalSemidirectEx05S4KleinFourComplements _).mpr ⟨i,rfl⟩⟩
    have inj : Function.Injective f := by
      intro i j eq
      by_contra ne
      obtain ⟨g,hi,hj⟩ := (by decide : ∀ i j : Fin 4, i≠j → ∃ g : IspS4, g i=i ∧ g j≠j) i j ne
      have mem : g ∈ ispExS4Stabiliser i := hi
      have setEq : ispExS4Stabiliser i=ispExS4Stabiliser j := congrArg Subtype.val eq
      exact hj (show g∈ispExS4Stabiliser j from setEq ▸ mem)
    have surj : Function.Surjective f := fun H => by
      obtain ⟨i,eq⟩ := (internalSemidirectEx05S4KleinFourComplements H.val).mp H.property
      exact ⟨i,Subtype.ext eq.symm⟩
    exact (Nat.card_congr (Equiv.ofBijective f ⟨inj,surj⟩).symm).trans (Nat.card_fin 4)
  · have idx : (alternatingGroup (Fin 4)).index=2 := by
      have mul := (alternatingGroup (Fin 4)).index_mul_card
      rw [ispExA4Card,ispExS4Card] at mul
      omega
    rw [Nat.card_congr (ispExComplementEquivOutsideInvolutions _ idx).symm]
    change Nat.card {x : IspS4 // x^2=1 ∧ x≠1 ∧ Equiv.Perm.sign x≠1}=6
    rw [Nat.card_eq_fintype_card]
    decide

theorem internalSemidirectEx05S4OnlyProperNormals (N : Subgroup IspS4)
    (normal : N.Normal) (nOne : N≠⊥) (nAll : N≠⊤) :
    N=IspS4Klein ∨ N=alternatingGroup (Fin 4) := by
  rcases (simpleExamplesS4NormalList N).mp normal with z|k|a|o
  · exact (nOne z).elim
  · exact .inl k
  · exact .inr a
  · exact (nAll o).elim

end InternalSemidirectExercisePermutationCatalogues

end

section

section InternalSemidirectExerciseSplittingWitnesses

open Arche.Lessons.Homomorphisms.Automorphisms

private def ispExKleinAxis : Subgroup AutomorphismsV4 := Subgroup.zpowers automorphismsV4a

private theorem ispExKleinAxisTwo : orderOf automorphismsV4a=2 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact orderOf_eq_prime (by decide) (by decide)

theorem internalSemidirectEx06KleinComplements (H : Subgroup AutomorphismsV4) :
    ispExKleinAxis.IsComplement' H ↔
      H=Subgroup.zpowers automorphismsV4b ∨ H=Subgroup.zpowers automorphismsV4c := by
  have card : Nat.card AutomorphismsV4=4 := by rw [Nat.card_eq_fintype_card]; decide
  have axis : Nat.card ispExKleinAxis=2 := (Nat.card_zpowers _).trans ispExKleinAxisTwo
  have idx : ispExKleinAxis.index=2 := by
    have mul := ispExKleinAxis.index_mul_card
    rw [card,axis] at mul
    omega
  let e := ispExComplementEquivOutsideInvolutions ispExKleinAxis idx
  have letters (x : AutomorphismsV4) :
      x^2=1 ∧ x≠1 ∧ x∉ispExKleinAxis ↔ x=automorphismsV4b ∨ x=automorphismsV4c := by
    change x^2=1 ∧ x≠1 ∧ x∉Subgroup.zpowers automorphismsV4a ↔ _
    rw [ispEx08OrderTwoSubgroup _ ispExKleinAxisTwo]
    exact (by decide : ∀ x : AutomorphismsV4, x^2=1 ∧ x≠1 ∧ ¬(x=1 ∨ x=automorphismsV4a) ↔
      x=automorphismsV4b ∨ x=automorphismsV4c) x
  constructor
  · intro comp
    let x := e.symm ⟨H,comp⟩
    have eq : Subgroup.zpowers x.val=H := congrArg Subtype.val (e.apply_symm_apply ⟨H,comp⟩)
    exact ((letters x.val).mp x.property).imp
      (fun h => eq.symm.trans (congrArg _ h)) (fun h => eq.symm.trans (congrArg _ h))
  · rintro (rfl|rfl)
    · exact (e ⟨automorphismsV4b,(letters _).mpr (Or.inl rfl)⟩).property
    · exact (e ⟨automorphismsV4c,(letters _).mpr (Or.inr rfl)⟩).property

theorem internalSemidirectEx06KleinComplementsNotConjugate :
    ¬ ∃ g : AutomorphismsV4,
      (Subgroup.zpowers automorphismsV4b).map (MulAut.conj g).toMonoidHom =
        Subgroup.zpowers automorphismsV4c := by
  rintro ⟨g,eq⟩
  rw [MonoidHom.map_zpowers] at eq
  have identity : (MulAut.conj g) automorphismsV4b = automorphismsV4b := by
    change g*automorphismsV4b*g⁻¹=automorphismsV4b
    rw [mul_comm g automorphismsV4b,mul_inv_cancel_right]
  change Subgroup.zpowers ((MulAut.conj g) automorphismsV4b) = _ at eq
  rw [identity] at eq
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have b : orderOf automorphismsV4b=2 := orderOf_eq_prime (by decide) (by decide)
  have c : orderOf automorphismsV4c=2 := orderOf_eq_prime (by decide) (by decide)
  exact (by decide : automorphismsV4b≠automorphismsV4c) (ispExOrderTwoLabelInj b c eq)

private abbrev IspC4 := Multiplicative (ZMod 4)
private abbrev IspC2 := Multiplicative (ZMod 2)
private def ispExC4Reduce : IspC4 →* IspC2 :=
  (ZMod.castHom (by decide : 2∣4) (ZMod 2)).toAddMonoidHom.toMultiplicative

theorem internalSemidirectEx07CyclicQuotientC4Witness :
    Nonempty ((IspC4 ⧸ ispExC4Reduce.ker) ≃* IspC2) ∧
    ¬ ∃ H, ispExC4Reduce.ker.IsComplement' H := by
  have onto : Function.Surjective ispExC4Reduce := by
    intro x
    exact ZMod.castHom_surjective (by decide : 2∣4) x
  refine ⟨⟨QuotientGroup.quotientKerEquivOfSurjective ispExC4Reduce onto⟩,?_⟩
  have idx : ispExC4Reduce.ker.index=2 := by
    rw [Subgroup.index_ker,ispExC4Reduce.range_eq_top_of_surjective onto,Subgroup.card_top]
    exact ispExCyclicCard 2
  rintro ⟨H,h⟩
  let x := (ispExComplementEquivOutsideInvolutions _ idx).symm ⟨H,h⟩
  have only : ∀ x : IspC4, x^2=1 → x∈ispExC4Reduce.ker := by decide
  exact x.property.2.2 (only x.val x.property.1)

private def ispExIntReduce : Multiplicative ℤ →* IspC2 := (Int.castAddHom (ZMod 2)).toMultiplicative

theorem internalSemidirectEx07CyclicQuotientIntegersWitness :
    Nonempty ((Multiplicative ℤ ⧸ ispExIntReduce.ker) ≃* IspC2) ∧
    ¬ ∃ H, ispExIntReduce.ker.IsComplement' H := by
  have onto : Function.Surjective ispExIntReduce := by
    intro x
    exact ZMod.intCast_surjective x
  refine ⟨⟨QuotientGroup.quotientKerEquivOfSurjective ispExIntReduce onto⟩,?_⟩
  have idx : ispExIntReduce.ker.index=2 := by
    rw [Subgroup.index_ker,ispExIntReduce.range_eq_top_of_surjective onto,Subgroup.card_top]
    exact ispExCyclicCard 2
  rintro ⟨H,h⟩
  let x := (ispExComplementEquivOutsideInvolutions _ idx).symm ⟨H,h⟩
  have square := x.property.1
  rw [pow_two] at square
  have two := congrArg Multiplicative.toAdd square
  change x.val.toAdd+x.val.toAdd=0 at two
  have zero : x.val.toAdd=0 := by omega
  exact x.property.2.1 (Multiplicative.toAdd.injective zero)

end InternalSemidirectExerciseSplittingWitnesses

end

section

section PlaneIsometries
noncomputable section
open Subgroup

abbrev Exercise11Plane := EuclideanSpace ℝ (Fin 2)
abbrev Exercise11PlaneIsometries := Exercise11Plane ≃ᵃⁱ[ℝ] Exercise11Plane

private abbrev Is11V := Exercise11Plane
private abbrev Is11E := Exercise11PlaneIsometries

private def is11Shift (a : Is11V) : Is11E :=
  AffineIsometryEquiv.constVAdd ℝ Is11V a

private theorem is11ShiftApply (a x : Is11V) : is11Shift a x=x+a :=
  add_comm _ _

private def is11ShiftHom : Multiplicative Is11V →* Is11E where
  toFun a := is11Shift a.toAdd
  map_one' := by
    apply AffineIsometryEquiv.ext
    intro x
    change 0+x=x
    rw [zero_add]
  map_mul' a b := by
    apply AffineIsometryEquiv.ext
    intro x
    change (a.toAdd+b.toAdd)+x=a.toAdd+(b.toAdd+x)
    rw [add_assoc]

abbrev exercise11Translations : Subgroup Is11E := is11ShiftHom.range

def exercise11OriginStabilizer : Subgroup Is11E where
  carrier := {f | f 0=0}
  one_mem' := rfl
  mul_mem' {f g} hf hg := by
    change f (g 0)=0
    rw [show g 0=0 from hg]
    exact hf
  inv_mem' {f} hf := by
    change f.symm 0=0
    apply f.injective
    rw [f.apply_symm_apply]
    exact hf.symm

/-- The known linearity of origin-fixing isometries supplies an affine model for every plane isometry. -/
theorem exercise11EveryPlaneIsometryIsAffine
    (linearAtOrigin : ∀ f : Equiv.Perm Is11V, Isometry f → f 0=0 →
      ∃ s : Is11V ≃ₗᵢ[ℝ] Is11V, ∀ x, s x=f x)
    (f : Equiv.Perm Is11V) (hf : Isometry f) : ∃ a : Is11E, ∀ x, a x=f x := by
  let t := is11Shift (-f 0)
  let g : Equiv.Perm Is11V := t.toEquiv * f
  have ig : Isometry g := t.isometry.comp hf
  have zg : g 0=0 := by
    change is11Shift (-f 0) (f 0)=0
    rw [is11ShiftApply,add_neg_cancel]
  obtain ⟨s,hs⟩ := linearAtOrigin g ig zg
  refine ⟨is11Shift (f 0) * s.toAffineIsometryEquiv,fun x => ?_⟩
  change is11Shift (f 0) (s.toAffineIsometryEquiv x)=f x
  rw [LinearIsometryEquiv.coe_toAffineIsometryEquiv,hs]
  change is11Shift (f 0) (is11Shift (-f 0) (f x))=f x
  rw [is11ShiftApply,is11ShiftApply,neg_add_cancel_right]

theorem exercise11PlaneFactorisation :
    internalFactorises exercise11Translations exercise11OriginStabilizer := by
  intro f
  let a := f 0
  let s := is11Shift (-a)*f
  have ss : s∈exercise11OriginStabilizer := by
    change is11Shift (-a) (f 0)=0
    rw [is11ShiftApply]
    exact add_neg_cancel a
  refine ⟨⟨is11Shift a,Multiplicative.ofAdd a,rfl⟩,⟨s,ss⟩,?_⟩
  apply AffineIsometryEquiv.ext
  intro x
  change is11Shift a (is11Shift (-a) (f x))=f x
  rw [is11ShiftApply,is11ShiftApply,neg_add_cancel_right]

theorem exercise11PlaneFactorsDisjoint :
    exercise11Translations ⊓ exercise11OriginStabilizer=⊥ := by
  apply bot_unique
  intro f hf
  have h1 := hf.1
  obtain ⟨a,rfl⟩ := h1
  have z : a.toAdd=0 := by
    have e : is11Shift a.toAdd 0=0 := hf.2
    rwa [is11ShiftApply,zero_add] at e
  exact mem_bot.mpr (by change is11Shift a.toAdd=1; rw [z]; exact AffineIsometryEquiv.constVAdd_zero)

theorem exercise11ConjugatingPlaneTranslations (f : Is11E) (b : Is11V) :
    f*is11Shift b*f⁻¹=is11Shift (f.linearIsometryEquiv b) := by
  apply AffineIsometryEquiv.ext
  intro x
  change f (is11Shift b (f.symm x))=is11Shift (f.linearIsometryEquiv b) x
  rw [is11ShiftApply,is11ShiftApply]
  rw [add_comm (f.symm x) b]
  have e := f.map_vadd (f.symm x) b
  change f (b+f.symm x)=f.linearIsometryEquiv b+f (f.symm x) at e
  rw [e,f.apply_symm_apply,add_comm]

instance exercise11TranslationsNormal : exercise11Translations.Normal where
  conj_mem f hf g := by
    obtain ⟨b,rfl⟩ := hf
    exact ⟨Multiplicative.ofAdd (g.linearIsometryEquiv b.toAdd), (exercise11ConjugatingPlaneTranslations g b.toAdd).symm⟩

noncomputable def exercise11PlaneSemidirect :
    exercise11Translations ⋊[internalConjugationAction exercise11Translations exercise11OriginStabilizer]
      exercise11OriginStabilizer ≃* Is11E :=
  internalSemidirectByMoving _ _ exercise11PlaneFactorisation exercise11PlaneFactorsDisjoint

theorem exercise11OriginAction (s : exercise11OriginStabilizer) (b : Is11V) :
    s.val*is11Shift b*s.val⁻¹=is11Shift (s.val b) := by
  have e := s.val.map_vadd 0 b
  change s.val (b+0)=s.val.linearIsometryEquiv b+s.val 0 at e
  have fix : s.val 0=0 := s.property
  rw [fix,add_zero,add_zero] at e
  rw [exercise11ConjugatingPlaneTranslations,← e]

private def is11LinearPart : exercise11OriginStabilizer →* (Is11V ≃ₗ[ℝ] Is11V) where
  toFun s := s.val.linearIsometryEquiv.toLinearEquiv
  map_one' := rfl
  map_mul' _ _ := rfl

noncomputable def exercise11Orientation : Is11E →* ℝˣ :=
  (LinearEquiv.det.comp is11LinearPart).comp
    (internalProjectionByFactorisation exercise11Translations exercise11OriginStabilizer
      exercise11PlaneFactorisation exercise11PlaneFactorsDisjoint)

abbrev exercise11OrientationPreserving : Subgroup Is11E := exercise11Orientation.ker

theorem exercise11OrientationFactorFormula (a : Is11V) (s : exercise11OriginStabilizer) :
    exercise11Orientation (is11Shift a*s.val) =
      LinearEquiv.det s.val.linearIsometryEquiv.toLinearEquiv := by
  unfold exercise11Orientation
  change (LinearEquiv.det.comp is11LinearPart)
    (internalProjectionByFactorisation exercise11Translations exercise11OriginStabilizer
      exercise11PlaneFactorisation exercise11PlaneFactorsDisjoint (is11Shift a*s.val))=_
  rw [show internalProjectionByFactorisation exercise11Translations exercise11OriginStabilizer
      exercise11PlaneFactorisation exercise11PlaneFactorsDisjoint (is11Shift a*s.val)=s from
    internalProjectionByFactorisation_apply _ _ exercise11PlaneFactorisation exercise11PlaneFactorsDisjoint
      ⟨is11Shift a,Multiplicative.ofAdd a,rfl⟩ s]
  rfl

abbrev exercise11PlaneSpecialOrthogonal :=
  exercise11OriginStabilizer.subgroupOf exercise11OrientationPreserving

abbrev exercise11OrientedTranslations :=
  exercise11Translations.subgroupOf exercise11OrientationPreserving

theorem exercise11TranslationOrientation (a : Is11V) : exercise11Orientation (is11Shift a)=1 := by
  have e := exercise11OrientationFactorFormula a (1 : exercise11OriginStabilizer)
  change exercise11Orientation (is11Shift a*1) = LinearEquiv.det (LinearEquiv.refl ℝ Is11V) at e
  rwa [mul_one,LinearEquiv.det_refl] at e

theorem exercise11OrientedFactorisation :
    internalFactorises exercise11OrientedTranslations exercise11PlaneSpecialOrthogonal := by
  intro f
  obtain ⟨n,h,form⟩ := exercise11PlaneFactorisation f.val
  obtain ⟨a,ha⟩ := n.property
  have tn : n.val ∈ exercise11OrientationPreserving := by
    change exercise11Orientation n.val=1
    rw [← ha]
    exact exercise11TranslationOrientation a.toAdd
  have th : h.val∈exercise11OrientationPreserving := by
    change exercise11Orientation h.val=1
    have eq := congrArg exercise11Orientation form
    rw [map_mul,show exercise11Orientation n.val=1 from tn,one_mul] at eq
    exact eq.trans f.property
  exact ⟨⟨⟨n.val,tn⟩,n.property⟩,⟨⟨h.val,th⟩,h.property⟩,Subtype.ext form⟩

theorem exercise11OrientedFactorsDisjoint :
    exercise11OrientedTranslations ⊓ exercise11PlaneSpecialOrthogonal=⊥ := by
  apply bot_unique
  intro f hf
  have e : f.val ∈ exercise11Translations ⊓ exercise11OriginStabilizer := hf
  rw [exercise11PlaneFactorsDisjoint,mem_bot] at e
  exact mem_bot.mpr (Subtype.ext e)

noncomputable def exercise11OrientedPlaneSemidirect :
    exercise11OrientedTranslations ⋊[internalConjugationAction
      exercise11OrientedTranslations exercise11PlaneSpecialOrthogonal]
      exercise11PlaneSpecialOrthogonal ≃* exercise11OrientationPreserving :=
  internalSemidirectByMoving _ _ exercise11OrientedFactorisation exercise11OrientedFactorsDisjoint

end
end PlaneIsometries

end

section

section Exercise12

open Subgroup
open scoped Pointwise

local notation "P" => InternalSemiS4FixFour
local notation "V" => InternalSemiS4Klein
local notation "S4" => InternalSemiS4

private instance is12Pmem : DecidablePred (· ∈ P) :=
  fun p => inferInstanceAs (Decidable (p (3 : Fin 4)=3))

private instance is12PFintype : Fintype P :=
  Fintype.subtype (Finset.univ.filter (fun p : S4 => p (3 : Fin 4)=3))
    (fun p => by simp)

private def is12P12 : P := ⟨Equiv.swap 0 1,by decide⟩
private def is12P13 : P := ⟨Equiv.swap 0 2,by decide⟩
private def is12P23 : P := ⟨Equiv.swap 1 2,by decide⟩
private def is12P123 : P := is12P12 * is12P23

private def is12PCarrier (i : Fin 6) : Finset P :=
  ![{1}, {1,is12P12}, {1,is12P13}, {1,is12P23}, {1,is12P123,is12P123⁻¹}, Finset.univ] i

private theorem is12PCarrierOne : ∀ i : Fin 6, 1 ∈ is12PCarrier i := by decide

private theorem is12PCarrierMul :
    ∀ i : Fin 6, ∀ a b : P, a ∈ is12PCarrier i → b ∈ is12PCarrier i →
      a*b ∈ is12PCarrier i := by decide

private theorem is12PCarrierInv :
    ∀ i : Fin 6, ∀ a : P, a ∈ is12PCarrier i → a⁻¹ ∈ is12PCarrier i := by decide

private def is12PSubgroup (i : Fin 6) : Subgroup P where
  carrier := is12PCarrier i
  one_mem' := is12PCarrierOne i
  mul_mem' {a b} := is12PCarrierMul i a b
  inv_mem' {a} := is12PCarrierInv i a

private theorem is12POrders (i : Fin 6) :
    Nat.card (is12PSubgroup i) = (![1,2,2,2,3,6] : Fin 6 → ℕ) i := by
  have card : Nat.card (is12PSubgroup i) = (is12PCarrier i).card := by
    change Nat.card (↑(is12PCarrier i) : Set P) = (is12PCarrier i).card
    rw [← Set.ncard_coe_finset]
    rfl
  rw [card]
  exact (by decide : ∀ i : Fin 6, (is12PCarrier i).card = (![1,2,2,2,3,6] : Fin 6 → ℕ) i) i

private theorem is12PAllSubgroups (L : Subgroup P) : ∃ i : Fin 6, L = is12PSubgroup i := by
  have divides : Nat.card L ∣ 6 := internalSemiS4FixFourSize ▸ L.card_subgroup_dvd_card
  have cases : Nat.card L = 1 ∨ Nat.card L = 2 ∨ Nat.card L = 3 ∨ Nat.card L = 6 := by
    have le : Nat.card L ≤ 6 := Nat.le_of_dvd (by decide) divides
    have pos : 0 < Nat.card L := Nat.card_pos
    interval_cases h : Nat.card L <;> omega
  rcases cases with h | h | h | h
  · have Lbot := (Subgroup.eq_bot_iff_card L).mpr h
    have Rbot := (Subgroup.eq_bot_iff_card (is12PSubgroup 0)).mpr (is12POrders 0)
    exact ⟨0,Lbot.trans Rbot.symm⟩
  · obtain ⟨x,ne,_⟩ := (Nat.card_eq_two_iff' (1 : L)).mp h
    let a : P := x
    have n : a ≠ 1 := fun e => ne (Subtype.ext e)
    have order : orderOf a = 2 := ((Nat.dvd_prime Nat.prime_two).mp
      (h ▸ L.orderOf_dvd_natCard x.property)).resolve_left (fun o => n (orderOf_eq_one_iff.mp o))
    have candidates : ∀ a : P, a ≠ 1 → a^2=1 →
        ∃ i : Fin 6, a ∈ is12PCarrier i ∧ (![1,2,2,2,3,6] : Fin 6 → ℕ) i = 2 := by decide
    obtain ⟨i,ai,ci⟩ := candidates a n (order ▸ pow_orderOf_eq_one a)
    have left : zpowers a = L := Subgroup.eq_of_le_of_card_ge (zpowers_le.mpr x.property) (by
      rw [h,Nat.card_zpowers,order])
    have right : zpowers a = is12PSubgroup i :=
      Subgroup.eq_of_le_of_card_ge (zpowers_le.mpr ai) (by rw [is12POrders,ci,Nat.card_zpowers,order])
    exact ⟨i,left.symm.trans right⟩
  · let : Nontrivial L := Finite.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨x,ne⟩ := exists_ne (1 : L)
    let a : P := x
    have n : a ≠ 1 := fun e => ne (Subtype.ext e)
    have order : orderOf a = 3 := ((Nat.dvd_prime Nat.prime_three).mp
      (h ▸ L.orderOf_dvd_natCard x.property)).resolve_left (fun o => n (orderOf_eq_one_iff.mp o))
    have candidates : ∀ a : P, a ≠ 1 → a^3=1 → a ∈ is12PCarrier 4 := by decide
    have left : zpowers a = L := Subgroup.eq_of_le_of_card_ge (zpowers_le.mpr x.property) (by
      rw [h,Nat.card_zpowers,order])
    have right : zpowers a = is12PSubgroup 4 := Subgroup.eq_of_le_of_card_ge
      (zpowers_le.mpr (candidates a n (order ▸ pow_orderOf_eq_one a))) (by
        rw [is12POrders,Nat.card_zpowers,order]; decide)
    exact ⟨4,left.symm.trans right⟩
  · have all : L = ⊤ := (Subgroup.card_eq_iff_eq_top L).mp (h.trans internalSemiS4FixFourSize.symm)
    have Rall : is12PSubgroup 5 = ⊤ := (Subgroup.card_eq_iff_eq_top _).mp
      ((is12POrders 5).trans internalSemiS4FixFourSize.symm)
    exact ⟨5,all.trans Rall.symm⟩

private theorem is12NormalInP (i : Fin 6) : (is12PSubgroup i).Normal ↔ i=0 ∨ i=4 ∨ i=5 := by
  have check : ∀ i : Fin 6, (∀ a b : P, a ∈ is12PCarrier i →
      b*a*b⁻¹ ∈ is12PCarrier i) ↔ i=0 ∨ i=4 ∨ i=5 := by decide
  exact ⟨fun h => (check i).mp (fun a b ha => h.conj_mem a ha b),
    fun h => ⟨fun a ha b => (check i).mpr h a b ha⟩⟩

private def is12L (i : Fin 6) : Subgroup S4 := (is12PSubgroup i).map (P).subtype

def internalEx12OverKlein (i : Fin 6) : Subgroup S4 := V ⊔ is12L i

private theorem is12LleP (i : Fin 6) : is12L i ≤ P := fun _ ⟨p,_,eq⟩ => eq ▸ p.property

private theorem is12ProjectionFull : internalFactorises V P :=
  (internalFactorisesIffFullProduct V P).mpr internalSemiS4KleinComplement.mul_eq

private theorem is12ProjectionMeet : V ⊓ P = ⊥ :=
  disjoint_iff.mp internalSemiS4KleinComplement.disjoint

theorem internalEx12OverKleinIntersection (i : Fin 6) :
    internalEx12OverKlein i ⊓ P = is12L i :=
  internalComplementIntersectionAfterJoin V P is12ProjectionMeet (is12LleP i)

theorem internalEx12OverKleinComplete (K : Subgroup S4) (inc : V ≤ K) :
    ∃ i, K = internalEx12OverKlein i := by
  obtain ⟨i,eq⟩ := is12PAllSubgroups (K.subgroupOf P)
  refine ⟨i,?_⟩
  have byIntersection := (internalJoinAfterComplementIntersection V P is12ProjectionFull inc).symm
  rw [inf_comm P K, ← Subgroup.subgroupOf_map_subtype K P, eq] at byIntersection
  exact byIntersection

theorem internalEx12OverKleinNormal (i : Fin 6) :
    (internalEx12OverKlein i).Normal ↔ i=0 ∨ i=4 ∨ i=5 := by
  have restricted : (is12L i).subgroupOf P = is12PSubgroup i :=
    Subgroup.comap_map_eq_self_of_injective (f := (P).subtype) Subtype.val_injective _
  constructor
  · intro h
    apply (is12NormalInP i).mp
    have hh := internalIntermediateNormalRestricts P h
    have eq : (internalEx12OverKlein i).subgroupOf P = is12PSubgroup i := by
      rw [← restricted,← internalEx12OverKleinIntersection i]
      ext p
      exact ⟨fun hp => ⟨hp,p.property⟩,fun hp => hp.1⟩
    rwa [eq] at hh
  · intro h
    apply internalIntermediateNormalFromComplement V P is12ProjectionFull (is12LleP i)
    rw [restricted]
    exact (is12NormalInP i).mpr h

theorem internalEx12OverKleinOrders (i : Fin 6) :
    Nat.card (internalEx12OverKlein i) = (![4,8,8,8,12,24] : Fin 6 → ℕ) i := by
  have prod : ((↑(internalEx12OverKlein i) : Set S4)) = (V : Set S4)*(is12L i : Set S4) := by
    unfold internalEx12OverKlein
    rw [sup_comm, Arche.Lessons.Homomorphisms.SecondIsomorphism.normalProductByProjectionIsJoin,
      Arche.Lessons.Homomorphisms.SecondIsomorphism.normalProductPermutesByProjection]
  have meet : V ⊓ is12L i = ⊥ := bot_unique
    ((inf_le_inf_left V (is12LleP i)).trans (le_of_eq is12ProjectionMeet))
  have card := (Arche.Lessons.Cosets.SubgroupProducts.productCountByMultiplicationFibres V (is12L i)).1
  rw [← prod,meet,Subgroup.card_bot,mul_one] at card
  have Lcard : Nat.card (is12L i) = Nat.card (is12PSubgroup i) := by
    have eq : ((P).subtype.comp (is12PSubgroup i).subtype).range = is12L i := by
      rw [MonoidHom.range_comp, Subgroup.range_subtype]
      rfl
    rw [← eq]
    exact (Nat.card_congr (MonoidHom.ofInjective
      (f := (P).subtype.comp (is12PSubgroup i).subtype) (Subtype.val_injective.comp Subtype.val_injective)).toEquiv).symm
  change Nat.card V * Nat.card (is12L i) = Nat.card (internalEx12OverKlein i) at card
  rw [internalSemiS4KleinSize,Lcard,is12POrders] at card
  rw [← card]
  exact (by decide : ∀ i : Fin 6, 4 * (![1,2,2,2,3,6] : Fin 6 → ℕ) i =
    (![4,8,8,8,12,24] : Fin 6 → ℕ) i) i

private def is12S4FirstEight : Finset S4 :=
  let ab := (Equiv.swap 0 1 : S4)
  let cd := (Equiv.swap 2 3 : S4)
  let ac := (Equiv.swap 0 2 : S4)
  let bd := (Equiv.swap 1 3 : S4)
  let ad := (Equiv.swap 0 3 : S4)
  let bc := (Equiv.swap 1 2 : S4)
  let word := ac * bc * bd
  {1,ab,cd,ab*cd,ac*bd,ad*bc,word,word⁻¹}

theorem internalEx12FirstEight_exact :
    (↑(internalEx12OverKlein 1) : Set S4) = is12S4FirstEight := by
  have product : (↑(internalEx12OverKlein 1) : Set S4) = (V : Set S4)*(is12L 1 : Set S4) := by
    unfold internalEx12OverKlein
    rw [sup_comm, Arche.Lessons.Homomorphisms.SecondIsomorphism.normalProductByProjectionIsJoin,
      Arche.Lessons.Homomorphisms.SecondIsomorphism.normalProductPermutesByProjection]
  have finite : ∀ y : S4, (∃ (v : S4) (p : P), v ∈ V ∧ p ∈ is12PCarrier 1 ∧ v*(p : S4)=y) ↔
      y ∈ is12S4FirstEight := by decide
  rw [product]
  ext y
  refine Iff.trans ?_ (finite y)
  constructor
  · intro hm
    obtain ⟨v,hv,l,⟨p,hp,rfl⟩,eq⟩ := Set.mem_mul.mp hm
    exact ⟨v,p,hv,hp,eq⟩
  · rintro ⟨v,p,hv,hp,eq⟩
    exact Set.mem_mul.mpr ⟨v,hv,p,⟨p,hp,rfl⟩,eq⟩

private def is12FirstRotation : S4 := Equiv.swap 0 2 * Equiv.swap 1 2 * Equiv.swap 1 3

private def is12DihedralWord : DihedralGroup 4 → S4
  | .r i => is12FirstRotation^i.val
  | .sr i => Equiv.swap 0 1 * is12FirstRotation^i.val

noncomputable def internalEx12FirstEightDihedral : DihedralGroup 4 ≃* internalEx12OverKlein 1 := by
  let f : DihedralGroup 4 →* S4 :=
    { toFun := is12DihedralWord
      map_one' := by decide
      map_mul' := by decide }
  let F : DihedralGroup 4 →* internalEx12OverKlein 1 := f.codRestrict _ (fun d => by
    change f d ∈ (↑(internalEx12OverKlein 1) : Set S4)
    rw [internalEx12FirstEight_exact]
    exact (by decide : ∀ x : DihedralGroup 4, is12DihedralWord x ∈ is12S4FirstEight) d)
  apply MulEquiv.ofBijective F
  constructor
  · intro x y he
    exact (by decide : ∀ a b, is12DihedralWord a = is12DihedralWord b → a=b) x y
      (congrArg Subtype.val he)
  · intro x
    have mem : (x : S4) ∈ (↑(internalEx12OverKlein 1) : Set S4) := x.property
    rw [internalEx12FirstEight_exact] at mem
    obtain ⟨d,hd⟩ := (by decide : ∀ p : S4, p ∈ is12S4FirstEight →
      ∃ d : DihedralGroup 4, is12DihedralWord d=p) x mem
    exact ⟨d,Subtype.ext hd⟩

theorem internalEx12OrderTwelveIsAlternating :
    internalEx12OverKlein 4 = alternatingGroup (Fin 4) := by
  apply Subgroup.eq_of_le_of_card_ge
  · apply sup_le
    · exact fun g hg => Equiv.Perm.mem_alternatingGroup.mpr
        ((by decide : ∀ x : S4, x∈V → Equiv.Perm.sign x = 1) g hg)
    · rintro _ ⟨g,hg,rfl⟩
      exact Equiv.Perm.mem_alternatingGroup.mpr
        ((by decide : ∀ x : P, x ∈ is12PCarrier 4 → Equiv.Perm.sign (x : S4) = 1) g hg)
  · rw [internalEx12OverKleinOrders,Nat.card_eq_fintype_card]
    decide

theorem internalEx12ExtremeCases :
    internalEx12OverKlein 0 = V ∧ internalEx12OverKlein 5 = ⊤ := by
  have zero : is12PSubgroup 0 = ⊥ := by
    ext x
    change x ∈ is12PCarrier 0 ↔ x = 1
    exact (by decide : ∀ p : P, p ∈ is12PCarrier 0 ↔ p = 1) x
  have five : is12PSubgroup 5 = ⊤ := by
    ext x
    change x ∈ is12PCarrier 5 ↔ True
    exact (by decide : ∀ p : P, p ∈ is12PCarrier 5 ↔ True) x
  constructor
  · unfold internalEx12OverKlein is12L
    rw [zero,Subgroup.map_bot,sup_bot_eq]
  · unfold internalEx12OverKlein is12L
    rw [five,Subgroup.map_top,Subgroup.range_subtype,sup_comm]
    exact internalFactorJoinTop V P is12ProjectionFull


theorem internalEx12OtherEightConjugates :
    (internalEx12OverKlein 1).map (MulAut.conj (Equiv.swap (1 : Fin 4) 2)).toMonoidHom =
      internalEx12OverKlein 2 ∧
    (internalEx12OverKlein 1).map (MulAut.conj (Equiv.swap (0 : Fin 4) 2)).toMonoidHom =
      internalEx12OverKlein 3 := by
  have move (t : S4) (i : Fin 6)
      (table : ∀ p : S4, (∃ h : P, h ∈ is12PCarrier 1 ∧ t*(h : S4)*t⁻¹=p) ↔
        ∃ h : P, h ∈ is12PCarrier i ∧ (h : S4)=p) :
      (internalEx12OverKlein 1).map (MulAut.conj t).toMonoidHom =
        internalEx12OverKlein i := by
    unfold internalEx12OverKlein
    have preserve : (V).map (MulAut.conj t).toMonoidHom = V :=
      Subgroup.normal_iff_map_conj_eq.mp internalSemiS4KleinNormal t
    rw [Subgroup.map_sup,preserve]
    apply congrArg ((V) ⊔ ·)
    ext p
    have lhs : p ∈ (is12L 1).map (MulAut.conj t).toMonoidHom ↔
        ∃ h : P, h ∈ is12PCarrier 1 ∧ t*(h : S4)*t⁻¹=p := by
      constructor
      · rintro ⟨_,⟨h,hh,rfl⟩,eq⟩
        exact ⟨h,hh,eq⟩
      · rintro ⟨h,hh,eq⟩
        exact ⟨h,⟨h,hh,rfl⟩,eq⟩
    exact lhs.trans (table p)
  exact ⟨move (Equiv.swap 1 2) 2 (by decide),move (Equiv.swap 0 2) 3 (by decide)⟩


private abbrev Is12S3 := Equiv.Perm (Fin 3)
private abbrev is12A3 := alternatingGroup (Fin 3)
private abbrev is12T := InternalSemiTransposition (0 : Fin 3) 1

theorem internalEx12OverAlternating (K : Subgroup Is12S3) (inc : is12A3 ≤ K) :
    (K = is12A3 ∨ K = ⊤) ∧ K.Normal := by
  have comp : is12A3.IsComplement' is12T := internalSemiSymmetricAlternatingComplement (by decide)
  have full := (internalFactorisesIffFullProduct is12A3 is12T).mpr comp.mul_eq
  have split := internalJoinAfterComplementIntersection is12A3 is12T full inc
  have enumeration (g : Is12S3) (hg : g ∈ is12T) : g=1 ∨ g=Equiv.swap 0 1 := by
    have order : orderOf (Equiv.swap (0 : Fin 3) 1)=2 := by
      let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      exact orderOf_eq_prime (by decide) (by decide)
    obtain ⟨k,hk⟩ := mem_zpowers_iff.mp hg
    by_cases even : k % 2 = 0
    · left
      have powOne : (Equiv.swap (0 : Fin 3) 1)^k=1 :=
        orderOf_dvd_iff_zpow_eq_one.mp (by rw [order]; exact Int.dvd_of_emod_eq_zero even)
      exact hk.symm.trans powOne
    · right
      have same : k ≡ 1 [ZMOD (orderOf (Equiv.swap (0 : Fin 3) 1) : ℤ)] := by
        rw [order]
        change k % 2 = 1 % 2
        omega
      exact hk.symm.trans ((zpow_eq_zpow_iff_modEq.mpr same).trans (zpow_one _))
  by_cases contained : (Equiv.swap (0 : Fin 3) 1) ∈ K
  · have eq : is12T ⊓ K = is12T := inf_eq_left.mpr (zpowers_le.mpr contained)
    rw [eq, sup_comm] at split
    have top := internalFactorJoinTop is12A3 is12T full
    rw [top] at split
    exact ⟨Or.inr split.symm,split ▸ inferInstance⟩
  · have eq : is12T ⊓ K = ⊥ := by
      apply bot_unique
      intro g hg
      rcases enumeration g hg.1 with h | h
      · exact mem_bot.mpr h
      · exact False.elim (contained (h ▸ hg.2))
    rw [eq,sup_bot_eq] at split
    exact ⟨Or.inl split.symm,split ▸ inferInstance⟩

end Exercise12

end

section

section ComplementChoiceExamples
open Subgroup

private abbrev Is13C (n : ℕ) := Multiplicative (ZMod n)
private abbrev Is13A := Is13C 4 × Is13C 2

private def is13Axy (x : ZMod 4) (y : ZMod 2) : Is13A :=
  (Multiplicative.ofAdd x,Multiplicative.ofAdd y)

private abbrev is13First := zpowers (is13Axy 1 0)
private abbrev is13Complementable := zpowers (is13Axy 0 1)
private abbrev is13NotComplementable := zpowers (is13Axy 2 0)
private abbrev is13Twisted := zpowers (is13Axy 1 1)
private abbrev is13Even := (powMonoidHom (α := Is13A) 2).ker

private theorem is13OrderTwo (g : Is13A) (sq : g^2=1) (nontrivial : g≠1) : orderOf g=2 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact orderOf_eq_prime sq nontrivial

private theorem is13OrderFour (g : Is13A) (sq : g^2≠1) : orderOf g=4 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact orderOf_eq_prime_pow (p := 2) (n := 1) sq ((by decide : ∀ g : Is13A, g^4=1) g)

private theorem is13EvenCard : Nat.card is13Even=4 := by
  let S : Finset Is13A := {is13Axy 0 0,is13Axy 2 0,is13Axy 0 1,is13Axy 2 1}
  have eq : (is13Even : Set Is13A)=S := by
    ext x
    change x^2=1 ↔ x∈S
    exact (by decide : ∀ x : Is13A, x^2=1 ↔ x∈S) x
  change Nat.card ↥(is13Even : Set Is13A)=4
  rw [eq,Nat.card_coe_set_eq,Set.ncard_coe_finset]
  decide

theorem exercise13OrderFourCatalogue (K : Subgroup Is13A) (card : Nat.card K=4) :
    K=is13First ∨ K=is13Twisted ∨ K=is13Even := by
  by_cases h : ∃ g ∈ K, g^2≠1
  · obtain ⟨g,mg,ng⟩ := h
    have gg : zpowers g=K := by
      apply eq_of_le_of_card_ge (zpowers_le.mpr mg)
      rw [card,Nat.card_zpowers,is13OrderFour _ ng]
    have options : g=is13Axy 1 0 ∨ g=(is13Axy 1 0)⁻¹ ∨
        g=is13Axy 1 1 ∨ g=(is13Axy 1 1)⁻¹ :=
      (by decide : ∀ g : Is13A, g^2≠1 → g=is13Axy 1 0 ∨ g=(is13Axy 1 0)⁻¹ ∨
        g=is13Axy 1 1 ∨ g=(is13Axy 1 1)⁻¹) g ng
    rcases options with rfl|rfl|rfl|rfl
    · exact Or.inl gg.symm
    · exact Or.inl (gg.symm.trans zpowers_inv)
    · exact Or.inr (Or.inl gg.symm)
    · exact Or.inr (Or.inl (gg.symm.trans zpowers_inv))
  · right;right
    apply eq_of_le_of_card_ge (K := is13Even)
    · intro g hg
      exact not_not.mp fun ng => h ⟨g,hg,ng⟩
    · rw [card,is13EvenCard]

theorem exercise13IsomorphicNormalsDifferentComplementStatus :
    Nonempty (is13Complementable ≃* is13NotComplementable) ∧
    (internalFactorises is13Complementable is13First ∧ is13Complementable ⊓ is13First=⊥) ∧
    ¬ ∃ H : Subgroup Is13A, internalFactorises is13NotComplementable H ∧ is13NotComplementable ⊓ H=⊥ := by
  have twoA : Nat.card is13Complementable=2 := by
    rw [Nat.card_zpowers]
    exact is13OrderTwo _ (by decide) (by decide)
  have twoB : Nat.card is13NotComplementable=2 := by
    rw [Nat.card_zpowers]
    exact is13OrderTwo _ (by decide) (by decide)
  have four : Nat.card is13First=4 := by
    rw [Nat.card_zpowers]
    exact is13OrderFour _ (by decide)
  have card : Nat.card Is13A=8 := by
    rw [Nat.card_prod,show Nat.card (Is13C 4)=4 from Nat.card_zmod 4,show Nat.card (Is13C 2)=2 from Nat.card_zmod 2]
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have overlap : is13Complementable ⊓ is13First=⊥ := by
    apply bot_unique
    rintro ⟨x,y⟩ ⟨h1,h2⟩
    obtain ⟨k,ek⟩ := mem_zpowers_iff.mp h1
    obtain ⟨l,el⟩ := mem_zpowers_iff.mp h2
    have x0 : x=1 := (congrArg Prod.fst ek).symm.trans (by
      change (1 : Is13C 4)^k=1
      rw [one_zpow])
    have y0 : y=1 := (congrArg Prod.snd el).symm.trans (by
      change (1 : Is13C 2)^l=1
      rw [one_zpow])
    exact mem_bot.mpr (Prod.ext x0 y0)
  refine ⟨⟨mulEquivOfPrimeCardEq twoA twoB⟩,⟨?_,overlap⟩,?_⟩
  · intro g
    refine ⟨⟨is13Axy 0 g.2.toAdd,?_⟩,⟨is13Axy g.1.toAdd 0,?_⟩,?_⟩
    · exact mem_zpowers_iff.mpr ⟨g.2.toAdd.val,by
        ext <;> simp [is13Axy]⟩
    · exact mem_zpowers_iff.mpr ⟨g.1.toAdd.val,by
        ext <;> simp [is13Axy]⟩
    · exact Prod.ext (one_mul _) (mul_one _)
  · rintro ⟨H,fac,meet⟩
    let eq := internalChosenPair is13NotComplementable H fac meet
    have hcard := Nat.card_congr eq
    rw [card,Nat.card_prod,twoB] at hcard
    have hFour : Nat.card H=4 := by omega
    have contained : is13Axy 2 0 ∈ H := by
      rcases exercise13OrderFourCatalogue H hFour with e|e|e
      · rw [e]
        exact mem_zpowers_iff.mpr ⟨2,by decide⟩
      · rw [e]
        exact mem_zpowers_iff.mpr ⟨2,by decide⟩
      · rw [e]
        exact (by decide : (is13Axy 2 0)^2=1)
    have mem : is13Axy 2 0 ∈ is13NotComplementable ⊓ H :=
      ⟨mem_zpowers _,contained⟩
    rw [meet,mem_bot] at mem
    exact (by decide : is13Axy 2 0≠1) mem

private abbrev Is13C4 := Is13C 4
private abbrev Is13V4 := Is13C 2 × Is13C 2
private abbrev Is13Group := Is13C4 × Is13V4
private abbrev is13C4Factor : Subgroup Is13Group := (MonoidHom.inl Is13C4 Is13V4).range
private abbrev is13V4Factor : Subgroup Is13Group := (MonoidHom.inr Is13C4 Is13V4).range

theorem exercise13SwappedNonisomorphicNormalFactors :
    (internalFactorises is13C4Factor is13V4Factor ∧ is13C4Factor ⊓ is13V4Factor=⊥) ∧
    (internalFactorises is13V4Factor is13C4Factor ∧ is13V4Factor ⊓ is13C4Factor=⊥) ∧
    Nat.card is13C4Factor=4 ∧ Nat.card is13V4Factor=4 ∧
    ¬ Nonempty (is13C4Factor ≃* is13V4Factor) := by
  have meet : is13C4Factor ⊓ is13V4Factor=⊥ := by
    apply bot_unique
    rintro ⟨x,y⟩ ⟨⟨a,ha⟩,⟨b,hb⟩⟩
    exact mem_bot.mpr (Prod.ext (congrArg Prod.fst hb).symm (congrArg Prod.snd ha).symm)
  have full : internalFactorises is13C4Factor is13V4Factor := by
    rintro ⟨a,b⟩
    exact ⟨⟨(a,1),⟨a,rfl⟩⟩,⟨(1,b),⟨b,rfl⟩⟩,Prod.ext (mul_one _) (one_mul _)⟩
  have full' : internalFactorises is13V4Factor is13C4Factor := by
    intro g
    obtain ⟨a,b,h⟩ := full g
    exact ⟨b,a,(mul_comm _ _).trans h⟩
  let e1 : Is13C4 ≃* is13C4Factor := MonoidHom.ofInjective (f := MonoidHom.inl Is13C4 Is13V4)
    (fun _ _ h => congrArg Prod.fst h)
  let e2 : Is13V4 ≃* is13V4Factor := MonoidHom.ofInjective (f := MonoidHom.inr Is13C4 Is13V4)
    (fun _ _ h => congrArg Prod.snd h)
  refine ⟨⟨full,meet⟩,⟨full',by rw [inf_comm]; exact meet⟩,?_,?_,?_⟩
  · exact (Nat.card_congr e1.symm.toEquiv).trans (Nat.card_zmod 4)
  · rw [Nat.card_congr e2.symm.toEquiv,Nat.card_prod,show Nat.card (Is13C 2)=2 from Nat.card_zmod 2]
  · rintro ⟨e⟩
    let f := (e1.trans e).trans e2.symm
    have hp : ∀ x : Is13V4, x^2=1 := by decide
    have eq := hp (f (Multiplicative.ofAdd 1))
    rw [← map_pow,← map_one f] at eq
    exact (by decide : (Multiplicative.ofAdd (1 : ZMod 4))^2≠1) (f.injective eq)

end ComplementChoiceExamples

end

section

section QuaternionRepresentativeFlaw
open Subgroup
open Arche.Lessons.Homomorphisms.SimpleGroups

theorem exercise14QuaternionRepresentativeData :
    let j := internalSemiQ8J
    let N := InternalSemiQ8IGroup
    let H := InternalSemiQ8JGroup
    N.index=2 ∧ j∉N ∧ j^2=internalSemiQ8MinusOne ∧ j^2∈N ∧
      orderOf j=4 ∧ H=zpowers j ∧ N ⊓ H=simpleExamplesQuaternionCentre := by
  intro j N H
  have full : Nat.card InternalSemiQ8=8 := Nat.card_eq_fintype_card.trans (by decide)
  have sizeN : Nat.card N=4 := internalSemiQ8DropDisjointWitness.2.1
  have sizeH : Nat.card H=4 := internalSemiQ8DropDisjointWitness.2.2.1
  have idx := N.card_mul_index
  rw [sizeN,full] at idx
  have jn : j∉N := by decide
  have j2 : j^2=internalSemiQ8MinusOne := by decide
  have m : j^2∈N := by decide
  have ord : orderOf j=4 := by
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact orderOf_eq_prime_pow (p := 2) (n := 1) (by decide) (by decide)
  have h : H=zpowers j := by
    symm
    apply eq_of_le_of_card_ge (zpowers_le.mpr (by decide : internalSemiQ8J ∈ InternalSemiQ8JGroup))
    rw [sizeH,Nat.card_zpowers,ord]
  exact ⟨by omega,jn,j2,m,ord,h,internalSemiQ8IJMeet⟩

theorem exercise14QuaternionCosetOfRepresentativeOrderTwo :
    orderOf (QuotientGroup.mk' InternalSemiQ8IGroup internalSemiQ8J)=2 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  apply orderOf_eq_prime
  · rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr exercise14QuaternionRepresentativeData.2.2.2.1
  · exact (QuotientGroup.eq_one_iff _).not.mpr exercise14QuaternionRepresentativeData.2.1

theorem exercise14QuaternionNoComplement :
    ¬ ∃ H : Subgroup InternalSemiQ8, internalFactorises InternalSemiQ8IGroup H ∧
      InternalSemiQ8IGroup ⊓ H=⊥ := by
  rintro ⟨H,fac,meet⟩
  have eq := Nat.card_congr (internalChosenPair InternalSemiQ8IGroup H fac meet)
  have full : Nat.card InternalSemiQ8=8 := Nat.card_eq_fintype_card.trans (by decide)
  rw [full,Nat.card_prod,internalSemiQ8DropDisjointWitness.2.1] at eq
  change 8=4*Nat.card H at eq
  have two : Nat.card H=2 := by omega
  have nt : H≠⊥ := by intro h; rw [h,Subgroup.card_bot] at two; omega
  exact internalSemiQ8NontrivialMeet InternalSemiQ8IGroup H
    (by intro h; have c := internalSemiQ8DropDisjointWitness.2.1; rw [h,Subgroup.card_bot] at c; omega) nt meet

theorem exercise14QuaternionNotC4SemidirectC2
    (φ : Multiplicative (ZMod 2) →* MulAut (Multiplicative (ZMod 4))) :
    ¬ Nonempty ((Multiplicative (ZMod 4) ⋊[φ] Multiplicative (ZMod 2)) ≃* InternalSemiQ8) := by
  rintro ⟨e⟩
  let a := (SemidirectProduct.inl (Multiplicative.ofAdd (2 : ZMod 4)) :
    Multiplicative (ZMod 4) ⋊[φ] Multiplicative (ZMod 2))
  let b := (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod 2)) :
    Multiplicative (ZMod 4) ⋊[φ] Multiplicative (ZMod 2))
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have ao : orderOf a=2 := by
    change orderOf (SemidirectProduct.inl _ : Multiplicative (ZMod 4) ⋊[φ] Multiplicative (ZMod 2))=2
    rw [orderOf_injective _ SemidirectProduct.inl_injective]
    exact orderOf_eq_prime (by decide) (by decide)
  have bo : orderOf b=2 := by
    change orderOf (SemidirectProduct.inr _ : Multiplicative (ZMod 4) ⋊[φ] Multiplicative (ZMod 2))=2
    rw [orderOf_injective _ SemidirectProduct.inr_injective]
    exact orderOf_eq_prime (by decide) (by decide)
  have ea := (internalSemiQ8UniqueInvolution (e a)).mp
    ((orderOf_injective e.toMonoidHom e.injective a).trans ao)
  have eb := (internalSemiQ8UniqueInvolution (e b)).mp
    ((orderOf_injective e.toMonoidHom e.injective b).trans bo)
  have eq := congrArg (fun z : Multiplicative (ZMod 4) ⋊[φ] Multiplicative (ZMod 2) => z.right.toAdd)
    (e.injective (ea.trans eb.symm))
  exact (by decide : (0 : ZMod 2)≠1) eq

end QuaternionRepresentativeFlaw

end

section

section FurtherComplementClaims
open Subgroup
open scoped Pointwise

variable {G : Type*} [Group G]

theorem exercise15ComplementsIso {N H K : Subgroup G} [N.Normal]
    (nh : internalFactorises N H) (meetH : N ⊓ H=⊥)
    (nk : internalFactorises N K) (meetK : N ⊓ K=⊥) : Nonempty (K ≃* H) :=
  ⟨(internalQuotientByProjection N K nk meetK).symm.trans (internalQuotientByProjection N H nh meetH)⟩

theorem exercise15IntermediateContainingComplement {N H K : Subgroup G} [N.Normal]
    (nh : internalFactorises N H) (meet : N ⊓ H=⊥) (contains : H ≤ K) :
    (N.subgroupOf K).Normal ∧ (N.subgroupOf K ⊓ H.subgroupOf K=⊥) ∧
      internalFactorises (N.subgroupOf K) (H.subgroupOf K) := by
  refine ⟨inferInstance,?_,?_⟩
  · apply bot_unique
    intro g hg
    have e : g.val ∈ N ⊓ H := hg
    rw [meet,mem_bot] at e
    exact mem_bot.mpr (Subtype.ext e)
  · intro g
    have eq := (Arche.Lessons.Cosets.DedekindLaw.dedekindByChasingAnElement H N K contains).2
    rw [(internalFactorisesIffFullProduct N H).mp nh,Set.univ_inter] at eq
    have p : g.val ∈ (↑(N ⊓ K) : Set G) * H := eq.symm ▸ g.property
    obtain ⟨n,hn,h,hh,form⟩ := Set.mem_mul.mp p
    exact ⟨⟨⟨n,hn.2⟩,hn.1⟩,⟨⟨h,contains hh⟩,hh⟩,Subtype.ext form⟩

theorem exercise15ProjectionRestrictsToEmbedding {N H K : Subgroup G} [N.Normal]
    (nh : internalFactorises N H) (meetH : N ⊓ H=⊥) (meetK : K ⊓ N=⊥) :
    let π := internalProjectionByFactorisation N H nh meetH
    Nonempty (K ≃* (π.comp K.subtype).range) := by
  intro π
  let f := π.comp K.subtype
  have inj : Function.Injective f := (MonoidHom.ker_eq_bot_iff f).mp (by
    apply bot_unique
    intro k hk
    have m : k.val ∈ π.ker := hk
    rw [show π.ker=N from internalProjectionByFactorisation_kernel N H nh meetH] at m
    have hit : k.val ∈ K ⊓ N := ⟨k.property,m⟩
    rw [meetK,mem_bot] at hit
    exact mem_bot.mpr (Subtype.ext hit))
  exact ⟨MonoidHom.ofInjective inj⟩

private abbrev Is15D4 := DihedralGroup 4
private abbrev is15Rotation := (DihedralGroup.r 1 : Is15D4)
private abbrev is15Square := (DihedralGroup.r 2 : Is15D4)
private abbrev is15M := zpowers is15Square

private theorem is15D4Card : Nat.card Is15D4=8 :=
  Nat.card_eq_fintype_card.trans (DihedralGroup.card.trans rfl)

theorem exercise15D4EachOrderFourContainsRotationSquare (L : Subgroup Is15D4) (size : Nat.card L=4) :
    is15Square ∈ L := by
  have c := L.card_mul_index
  rw [size,is15D4Card] at c
  have index : L.index=2 := by omega
  let : L.Normal := L.normal_of_index_eq_two index
  let q := QuotientGroup.mk' L
  have qc : Nat.card (Is15D4 ⧸ L)=2 := index
  have sq := pow_card_eq_one' (x := q is15Rotation)
  rw [qc] at sq
  rw [← map_pow] at sq
  exact (QuotientGroup.eq_one_iff _).mp sq

theorem exercise15D4SmallerNormalDoesNotSplit :
    is15M.Normal ∧ is15M ≤ zpowers is15Rotation ∧
      ¬ ∃ L : Subgroup Is15D4, internalFactorises is15M L ∧ is15M ⊓ L=⊥ := by
  have central : is15Square ∈ center Is15D4 :=
    mem_center_iff.mpr (by decide : ∀ x : Is15D4, x*is15Square=is15Square*x)
  have size : Nat.card is15M=2 := by
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact (Nat.card_zpowers _).trans (orderOf_eq_prime (by decide) (by decide))
  refine ⟨normal_of_le_center (zpowers_le.mpr central),zpowers_le.mpr
    (mem_zpowers_iff.mpr ⟨2,by decide⟩),?_⟩
  rintro ⟨L,fac,meet⟩
  have c := (internalFiniteCriterionByCounting is15M L).2.2 meet fac
  rw [size,is15D4Card] at c
  change 2*Nat.card L=8 at c
  have szL : Nat.card L=4 := Nat.eq_of_mul_eq_mul_left (by decide : 0 < (2 : ℕ)) c
  have h := exercise15D4EachOrderFourContainsRotationSquare L szL
  have mem : is15Square ∈ is15M ⊓ L := ⟨mem_zpowers _,h⟩
  rw [meet,mem_bot] at mem
  exact (by decide : is15Square≠1) mem

end FurtherComplementClaims

end

section

section RetractionProofOrdering
open Subgroup
variable {G : Type*} [Group G]

theorem exercise16RetractionSplits (r : G →* G) (idem : r.comp r=r) :
    r.ker.Normal ∧ (∀ x∈r.range, r x=x) ∧ r.ker ⊓ r.range=⊥ ∧
      (∀ g, g*(r g)⁻¹∈r.ker ∧ g*(r g)⁻¹*r g=g) ∧ internalFactorises r.ker r.range := by
  obtain ⟨normal,meet,fac⟩ := internalFactorsByRetraction r idem
  have fix := internalRetraction_fixesImage r idem
  refine ⟨normal,fix,meet,?_,fac⟩
  intro g
  constructor
  · change r (g*(r g)⁻¹)=1
    rw [map_mul,map_inv,fix (r g) ⟨g,rfl⟩,mul_inv_cancel]
  · exact inv_mul_cancel_right _ _

theorem exercise16TrivialRetractionWitness [Nontrivial G] :
    let r : G →* G := 1
    r.comp r=r ∧ ¬ Function.Injective r ∧ ¬ (∀ g, r g=g) := by
  intro r
  obtain ⟨g,gg⟩ := exists_ne (1 : G)
  exact ⟨rfl,fun inj => gg (inj (show r g=r 1 from rfl)),fun fix => gg (fix g).symm⟩

end RetractionProofOrdering

end

section

section CountingRetractions

open Subgroup

abbrev Exercise17Idempotent (G : Type*) [Group G] := {r : G →* G // r.comp r=r}
abbrev Exercise17Decompositions (G : Type*) [Group G] :=
  {p : Subgroup G × Subgroup G // p.1.Normal ∧ p.1.IsComplement' p.2}
abbrev Exercise17ProperDecompositions (G : Type*) [Group G] :=
  {p : Exercise17Decompositions G // p.val.1≠⊥ ∧ p.val.2≠⊥}

variable {G : Type*} [Group G] [Finite G]

noncomputable def exercise17RetractionCountByFactors :
    Exercise17Idempotent G ≃ Exercise17Decompositions G where
  toFun r := by
    obtain ⟨normal,meet,fac⟩ := internalFactorsByRetraction r.val r.property
    have card := (internalFiniteCriterionByCounting r.val.ker r.val.range).2.2 meet fac
    exact ⟨(r.val.ker,r.val.range),normal,isComplement'_of_card_mul_and_disjoint card (disjoint_iff.mpr meet)⟩
  invFun p := by
    letI : p.val.1.Normal := p.property.1
    have meet := p.property.2.disjoint.eq_bot
    have fac := (internalFiniteCriterionByCounting p.val.1 p.val.2).1 meet p.property.2.card_mul_card
    exact ⟨internalRetraction p.val.1 p.val.2 fac meet,
      (internalRetraction_properties p.val.1 p.val.2 fac meet).2.2⟩
  left_inv r := by
    apply Subtype.ext
    let : r.val.ker.Normal := inferInstance
    let meet := (internalFactorsByRetraction r.val r.property).2.1
    let fac := (internalFactorsByRetraction r.val r.property).2.2
    exact internalRetractionUnique (internalRetraction r.val.ker r.val.range fac meet) r.val
      (internalRetraction_properties r.val.ker r.val.range fac meet).2.2 r.property
      (internalRetraction_properties r.val.ker r.val.range fac meet).1
      (internalRetraction_properties r.val.ker r.val.range fac meet).2.1
  right_inv p := by
    let : p.val.1.Normal := p.property.1
    let meet := p.property.2.disjoint.eq_bot
    let fac := (internalFiniteCriterionByCounting p.val.1 p.val.2).1 meet p.property.2.card_mul_card
    apply Subtype.ext
    show ((internalRetraction p.val.1 p.val.2 fac meet).ker,
        (internalRetraction p.val.1 p.val.2 fac meet).range) = p.val
    exact Prod.ext (internalRetraction_properties p.val.1 p.val.2 fac meet).1
      (internalRetraction_properties p.val.1 p.val.2 fac meet).2.1

theorem exercise17TrivialRetractions :
    exercise17RetractionCountByFactors (G := G) ⟨MonoidHom.id G,rfl⟩ =
      ⟨(⊥,⊤),inferInstance,isComplement'_bot_top⟩ ∧
    exercise17RetractionCountByFactors (G := G) ⟨1,by ext x; rfl⟩ =
      ⟨(⊤,⊥),inferInstance,isComplement'_top_bot⟩ := by
  constructor <;> apply Subtype.ext <;> apply Prod.ext
  · exact MonoidHom.ker_id
  · exact MonoidHom.range_eq_top.mpr (fun x => ⟨x,rfl⟩)
  · exact MonoidHom.ker_one
  · exact MonoidHom.range_one

theorem exercise17CountTwoPlusProper [Nontrivial G] :
    Nat.card (Exercise17Idempotent G) = Nat.card (Exercise17ProperDecompositions G) + 2 := by
  classical
  let f : Exercise17ProperDecompositions G ⊕ Fin 2 → Exercise17Decompositions G :=
    Sum.elim Subtype.val (fun i => if i=0 then
      ⟨(⊥,⊤),inferInstance,isComplement'_bot_top⟩ else
      ⟨(⊤,⊥),inferInstance,isComplement'_top_bot⟩)
  have inject : Function.Injective f := by
    rintro (p|i) (q|j) e
    · exact congrArg Sum.inl (Subtype.ext e)
    · have h := p.property
      fin_cases j
      · exact (h.1 (congrArg (fun x : Exercise17Decompositions G => x.val.1) e)).elim
      · exact (h.2 (congrArg (fun x : Exercise17Decompositions G => x.val.2) e)).elim
    · have h := q.property
      fin_cases i
      · exact (h.1 (congrArg (fun x : Exercise17Decompositions G => x.val.1) e.symm)).elim
      · exact (h.2 (congrArg (fun x : Exercise17Decompositions G => x.val.2) e.symm)).elim
    · fin_cases i <;> fin_cases j
      · rfl
      · exact (bot_ne_top (congrArg (fun x : Exercise17Decompositions G => x.val.1) e)).elim
      · exact (top_ne_bot (congrArg (fun x : Exercise17Decompositions G => x.val.1) e)).elim
      · rfl
  have surj : Function.Surjective f := by
    intro p
    rcases p with ⟨⟨N,H⟩,normal,c⟩
    by_cases hn : N=⊥
    · subst N
      have hh : H=⊤ := isComplement'_bot_left.mp c
      subst H
      exact ⟨Sum.inr 0,rfl⟩
    by_cases hh : H=⊥
    · subst H
      have ht : N=⊤ := isComplement'_bot_right.mp c
      subst N
      exact ⟨Sum.inr 1,rfl⟩
    exact ⟨Sum.inl ⟨⟨(N,H),normal,c⟩,hn,hh⟩,rfl⟩
  rw [Nat.card_congr (exercise17RetractionCountByFactors (G := G)),
    ← Nat.card_congr (Equiv.ofBijective f ⟨inject,surj⟩),Nat.card_sum,Nat.card_fin]

theorem exercise17NoProperFactorsGivesTwo [Nontrivial G]
    (shared : ∀ N H : Subgroup G, N≠⊥ → H≠⊥ → N ⊓ H≠⊥) :
    Nat.card (Exercise17Idempotent G)=2 := by
  let : IsEmpty (Exercise17ProperDecompositions G) :=
    ⟨fun p => shared p.val.val.1 p.val.val.2 p.property.1 p.property.2 p.val.property.2.disjoint.eq_bot⟩
  rw [exercise17CountTwoPlusProper,Nat.card_of_isEmpty,zero_add]

end CountingRetractions

end

section

section SmallRetractionCounts
open Subgroup
open Arche.Lessons.Homomorphisms.Automorphisms

abbrev Exercise17V4 := InternalSemiNamedC 2 × InternalSemiNamedC 2

theorem exercise17CyclicFourCount : Nat.card (Exercise17Idempotent (InternalSemiNamedC 4))=2 := by
  let : Nontrivial (InternalSemiNamedC 4) := ⟨⟨1,Multiplicative.ofAdd 1,by decide⟩⟩
  apply exercise17NoProperFactorsGivesTwo
  exact internalSemiCyclicPrimePowerNontrivialMeet Nat.prime_two
    (Nat.card_eq_fintype_card.trans (by decide : Fintype.card (InternalSemiNamedC 4)=2^2))

theorem exercise17QuaternionCount : Nat.card (Exercise17Idempotent InternalSemiQ8)=2 :=
  exercise17NoProperFactorsGivesTwo internalSemiQ8NontrivialMeet

private theorem is17V4Order (a : Exercise17V4) (ne : a≠1) : orderOf a=2 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact orderOf_eq_prime ((by decide : ∀ a : Exercise17V4, a^2=1) a) ne

theorem exercise17KleinFourCount : Nat.card (Exercise17Idempotent Exercise17V4)=8 := by
  classical
  let A := {p : Exercise17V4 × Exercise17V4 // p.1≠1 ∧ p.2≠1 ∧ p.1≠p.2}
  have groupCard : Nat.card Exercise17V4=4 := Nat.card_eq_fintype_card.trans (by decide)
  let f (p : A) : Exercise17ProperDecompositions Exercise17V4 := by
    have ha := is17V4Order p.val.1 p.property.1
    have hb := is17V4Order p.val.2 p.property.2.1
    have ca : Nat.card (zpowers p.val.1)=2 := (Nat.card_zpowers _).trans ha
    have cb : Nat.card (zpowers p.val.2)=2 := (Nat.card_zpowers _).trans hb
    have dis : Disjoint (zpowers p.val.1) (zpowers p.val.2) := by
      apply disjoint_iff.mpr
      apply bot_unique
      intro x hx
      rcases (ispEx08OrderTwoSubgroup _ ha x).mp hx.1 with h|h
      · exact mem_bot.mpr h
      · have hb' := ((ispEx08OrderTwoSubgroup _ hb x).mp hx.2).resolve_left (h ▸ p.property.1)
        exact (p.property.2.2 (h.symm.trans hb')).elim
    exact ⟨⟨(zpowers p.val.1,zpowers p.val.2),inferInstance,
      isComplement'_of_card_mul_and_disjoint (by rw [ca,cb,groupCard]) dis⟩,
      ((one_lt_card_iff_ne_bot _).mp (by rw [ca]; decide)),
      ((one_lt_card_iff_ne_bot _).mp (by rw [cb]; decide))⟩
  have inj : Function.Injective f := by
    intro p q eq
    apply Subtype.ext
    apply Prod.ext
    · exact ispExOrderTwoLabelInj (is17V4Order _ p.property.1) (is17V4Order _ q.property.1)
        (congrArg (fun z : Exercise17ProperDecompositions Exercise17V4 => z.val.val.1) eq)
    · exact ispExOrderTwoLabelInj (is17V4Order _ p.property.2.1) (is17V4Order _ q.property.2.1)
        (congrArg (fun z : Exercise17ProperDecompositions Exercise17V4 => z.val.val.2) eq)
  have surj : Function.Surjective f := by
    intro p
    have ca := (one_lt_card_iff_ne_bot _).mpr p.property.1
    have cb := (one_lt_card_iff_ne_bot _).mpr p.property.2
    have prod := p.val.property.2.card_mul_card
    rw [groupCard] at prod
    have cards : Nat.card p.val.val.1=2 ∧ Nat.card p.val.val.2=2 := by
      have da : Nat.card p.val.val.1 ∣ 4 := ⟨_,prod.symm⟩
      have db : Nat.card p.val.val.2 ∣ 4 := ⟨_,prod.symm.trans (Nat.mul_comm _ _)⟩
      have la := Nat.le_of_dvd (by decide : 0 < 4) da
      have lb := Nat.le_of_dvd (by decide : 0 < 4) db
      interval_cases (Nat.card p.val.val.1) <;> interval_cases (Nat.card p.val.val.2) <;> omega
    obtain ⟨a,ha,ea⟩ := ispExOrderTwoGenerator _ cards.1
    obtain ⟨b,hb,eb⟩ := ispExOrderTwoGenerator _ cards.2
    have a1 : a≠1 := fun e => by rw [e,orderOf_one] at ha; contradiction
    have b1 : b≠1 := fun e => by rw [e,orderOf_one] at hb; contradiction
    have ab : a≠b := by
      rintro rfl
      have ha' : a∈p.val.val.1 := ea ▸ mem_zpowers a
      have hb' : a∈p.val.val.2 := eb ▸ mem_zpowers a
      exact a1 (mem_bot.mp (p.val.property.2.disjoint.eq_bot ▸ mem_inf.mpr ⟨ha',hb'⟩))
    exact ⟨⟨(a,b),a1,b1,ab⟩,Subtype.ext (Subtype.ext (Prod.ext ea eb))⟩
  have count : Nat.card A=6 := by
    have tested : Fintype.card {p : Exercise17V4 × Exercise17V4 // p.1≠1 ∧ p.2≠1 ∧ p.1≠p.2}=6 := by decide
    rw [show A={p : Exercise17V4 × Exercise17V4 // p.1≠1 ∧ p.2≠1 ∧ p.1≠p.2} from rfl,
      Nat.card_eq_fintype_card,tested]
  rw [exercise17CountTwoPlusProper,← Nat.card_congr (Equiv.ofBijective f ⟨inj,surj⟩),count]

theorem exercise17S3Count : Nat.card (Exercise17Idempotent AutomorphismsS3)=5 := by
  let A := alternatingGroup (Fin 3)
  have an : A≠⊥ := (one_lt_card_iff_ne_bot _).mp (by rw [ispEx05A3Card]; decide)
  let f (H : {H : Subgroup AutomorphismsS3 // A.IsComplement' H}) :
      Exercise17ProperDecompositions AutomorphismsS3 :=
    ⟨⟨(A,H.val),inferInstance,H.property⟩,an,fun h => by
      change H.val=⊥ at h
      have c := H.property.card_mul_card
      rw [h,card_bot,ispEx05A3Card,ispEx05S3Card] at c
      contradiction⟩
  have inj : Function.Injective f := fun H K e =>
    Subtype.ext (congrArg (fun x : Exercise17ProperDecompositions AutomorphismsS3 => x.val.val.2) e)
  have surj : Function.Surjective f := by
    rintro ⟨⟨⟨N,H⟩,n,c⟩,hn,hh⟩
    change N≠⊥ at hn
    change H≠⊥ at hh
    have nt : N≠⊤ := fun e => hh (isComplement'_top_left.mp (e ▸ c))
    have na := internalSemidirectEx05S3OnlyProperNormal N n hn nt
    subst N
    exact ⟨⟨H,c⟩,rfl⟩
  rw [exercise17CountTwoPlusProper,← Nat.card_congr (Equiv.ofBijective f ⟨inj,surj⟩),
    internalSemidirectEx05S3ThreeComplements]

theorem exercise17S3RetractionByParity (i : Fin 3) :
    ∃ r : AutomorphismsS3 →* AutomorphismsS3, r.comp r=r ∧
      (∀ x, Equiv.Perm.sign x=1 → r x=1) ∧
      (∀ x, Equiv.Perm.sign x≠1 → r x=ispExS3Transposition i) := by
  let A := alternatingGroup (Fin 3)
  let H := internalSemidirectEx05S3Complement i
  have c : A.IsComplement' H := (internalSemidirectEx05S3Complements H).mpr ⟨i,rfl⟩
  have meet := c.disjoint.eq_bot
  let fac := (internalFiniteCriterionByCounting A H).1 meet c.card_mul_card
  let r := internalRetraction A H fac meet
  have data := internalRetraction_properties A H fac meet
  refine ⟨r,data.2.2,?_,?_⟩
  · intro x even
    have mem : x∈A := Equiv.Perm.mem_alternatingGroup.mpr even
    change x∈r.ker
    rwa [data.1]
  · intro x odd
    have mem : r x∈H := data.2.1 ▸ (show r x∈r.range from ⟨x,rfl⟩)
    rcases (ispEx08OrderTwoSubgroup _ (ispExS3TranspositionOrder i) (r x)).mp mem with he|ht
    · have ker : x∈r.ker := he
      rw [data.1] at ker
      exact (odd (Equiv.Perm.mem_alternatingGroup.mp ker)).elim
    · exact ht

theorem exercise17CyclicFourMultiplier (r : InternalSemiNamedC 4 →* InternalSemiNamedC 4) :
    let k := (r (Multiplicative.ofAdd 1)).toAdd
    (∀ x, (r x).toAdd=k*x.toAdd) ∧ (r.comp r=r ↔ k=0 ∨ k=1) := by
  let g : InternalSemiNamedC 4 := Multiplicative.ofAdd 1
  let k := (r g).toAdd
  have formula (x : InternalSemiNamedC 4) : (r x).toAdd=k*x.toAdd := by
    obtain ⟨n,hn⟩ := ZMod.intCast_surjective x.toAdd
    have hg : g^n=x := Multiplicative.toAdd.injective (by rw [toAdd_zpow,zsmul_eq_mul]; exact (mul_one _).trans hn)
    rw [← hg,map_zpow,toAdd_zpow,toAdd_zpow,zsmul_eq_mul,zsmul_eq_mul]
    change (↑n : ZMod 4)*k = k*(↑n*1)
    rw [mul_one,mul_comm]
  refine ⟨formula,?_⟩
  have reduction : r.comp r=r ↔ k*k=k := by
    constructor
    · intro id
      have e := congrArg Multiplicative.toAdd (DFunLike.congr_fun id g)
      exact (formula (r g)).symm.trans e
    · intro h
      ext x
      apply Multiplicative.toAdd.injective
      change (r (r x)).toAdd=(r x).toAdd
      rw [formula (r x),formula x,← mul_assoc,h]
  exact reduction.trans ((by decide : ∀ k : ZMod 4, k*k=k ↔ k=0 ∨ k=1) k)

end SmallRetractionCounts

end

section

section IteratedSymmetricFour
open Subgroup
open Arche.Lessons.Homomorphisms.SimpleGroups

private abbrev Is18S4 := Equiv.Perm (Fin 4)

private def is18H1Gen : Is18S4 := Equiv.swap 0 1 * Equiv.swap 2 3
private def is18H2Gen : Is18S4 := Equiv.swap 0 2 * Equiv.swap 1 3
private def is18H3Gen : Is18S4 := Equiv.swap 0 1 * Equiv.swap 1 2
private def is18H4Gen : Is18S4 := Equiv.swap 0 1

private def is18Subgroup (S : Finset Is18S4) (one : 1∈S)
    (mul : ∀ a b, a∈S → b∈S → a*b∈S) (inv : ∀ a, a∈S → a⁻¹∈S) : Subgroup Is18S4 where
  carrier := S
  one_mem' := one
  mul_mem' {a b} := mul a b
  inv_mem' {a} := inv a

private def is18FactorSets (i : Fin 4) : Finset Is18S4 :=
  ![{1,is18H1Gen},{1,is18H2Gen},{1,is18H3Gen,is18H3Gen^2},{1,is18H4Gen}] i

private def is18Factor (i : Fin 4) : Subgroup Is18S4 :=
  is18Subgroup (is18FactorSets i)
    ((by decide : ∀ k, 1∈is18FactorSets k) i)
    ((by decide : ∀ k a b, a∈is18FactorSets k → b∈is18FactorSets k → a*b∈is18FactorSets k) i)
    ((by decide : ∀ k a, a∈is18FactorSets k → a⁻¹∈is18FactorSets k) i)

private instance (i : Fin 4) (p : Is18S4) : Decidable (p∈is18Factor i) :=
  inferInstanceAs (Decidable (p∈is18FactorSets i))

private abbrev is18W := is18Factor 0
private abbrev is18V := simpleExamplesS4Klein
private abbrev is18A := alternatingGroup (Fin 4)
private instance (p : Is18S4) : Decidable (p∈is18A) :=
  decidable_of_iff _ (Equiv.Perm.mem_alternatingGroup (f := p)).symm

private def is18VSet : Finset Is18S4 :=
  {1,is18H1Gen,is18H2Gen,Equiv.swap 0 3 * Equiv.swap 1 2}

private instance (p : Is18S4) : Decidable (p∈is18V) := inferInstanceAs (Decidable (p∈is18VSet))

private theorem is18FactorGen (i : Fin 4) :
    is18Factor i = zpowers (![is18H1Gen,is18H2Gen,is18H3Gen,is18H4Gen] i) := by
  let g := (![is18H1Gen,is18H2Gen,is18H3Gen,is18H4Gen] i)
  have size : (is18FactorSets i).card = if i=2 then 3 else 2 := (by decide : ∀ i : Fin 4, (is18FactorSets i).card = if i=2 then 3 else 2) i
  have gMem : g∈is18Factor i := (by decide : ∀ i, (![is18H1Gen,is18H2Gen,is18H3Gen,is18H4Gen] i)∈is18Factor i) i
  have gOrd : orderOf g=(if i=2 then 3 else 2) := by
    by_cases h : i=2
    · simp only [h,ite_true]
      let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      subst i
      exact orderOf_eq_prime (by decide) (by decide)
    · rw [ite_eq_right h]
      let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      exact orderOf_eq_prime ((by decide : ∀ k : Fin 4, k≠2 →
        (![is18H1Gen,is18H2Gen,is18H3Gen,is18H4Gen] k)^2=1) i h)
        ((by decide : ∀ k : Fin 4, (![is18H1Gen,is18H2Gen,is18H3Gen,is18H4Gen] k)≠1) i)
  symm
  apply eq_of_le_of_card_ge (zpowers_le.mpr gMem)
  rw [Nat.card_zpowers,gOrd,← size]
  exact le_of_eq (Nat.card_eq_finsetCard _)

private theorem is18FirstIncludes : is18W ≤ is18V := by
  change ∀ x : Is18S4, x∈is18W → x∈is18V
  decide

private theorem is18SecondIncludes : is18Factor 1 ≤ is18V := by
  change ∀ x : Is18S4, x∈is18Factor 1 → x∈is18V
  decide

private theorem is18ThirdIncludes : is18V ≤ is18A := by
  change ∀ x : Is18S4, x∈is18V → x∈is18A
  decide

private theorem is18CycleIncludes : is18Factor 2 ≤ is18A := by
  change ∀ x : Is18S4, x∈is18Factor 2 → x∈is18A
  decide

private theorem is18KleinStep :
    (is18W.subgroupOf is18V).Normal ∧
    (is18W.subgroupOf is18V ⊓ (is18Factor 1).subgroupOf is18V=⊥) ∧
    internalFactorises (is18W.subgroupOf is18V) ((is18Factor 1).subgroupOf is18V) := by
  refine ⟨?_,?_,?_⟩
  · constructor
    intro x hx g
    have c := (by decide : ∀ a b : Is18S4, a∈is18V → b∈is18V → a*b=b*a) g.val x.val g.property x.property
    change g.val*x.val*g.val⁻¹ ∈ is18W
    rwa [c,mul_inv_cancel_right]
  · apply bot_unique
    intro p hp
    have e := (by decide : ∀ z : Is18S4, z∈is18W → z∈is18Factor 1 → z=1) p.val hp.1 hp.2
    exact mem_bot.mpr (Subtype.ext e)
  · intro p
    have table : ∀ z : Is18S4, z∈is18V → ∃ w c : Is18S4,
        w∈is18W ∧ c∈is18Factor 1 ∧ w*c=z := by decide
    obtain ⟨w,c,hw,hc,form⟩ := table p.val p.property
    exact ⟨⟨⟨w,is18FirstIncludes hw⟩,hw⟩,⟨⟨c,is18SecondIncludes hc⟩,hc⟩,Subtype.ext form⟩

private theorem is18AlternatingStep :
    (is18V.subgroupOf is18A).Normal ∧
    (is18V.subgroupOf is18A ⊓ (is18Factor 2).subgroupOf is18A=⊥) ∧
    internalFactorises (is18V.subgroupOf is18A) ((is18Factor 2).subgroupOf is18A) := by
  let : is18V.Normal := (simpleExamplesS4NormalList _).mpr (Or.inr (Or.inl rfl))
  refine ⟨inferInstance,?_,?_⟩
  · apply bot_unique
    intro p hp
    have e := (by decide : ∀ z : Is18S4, z∈is18V → z∈is18Factor 2 → z=1) p.val hp.1 hp.2
    exact mem_bot.mpr (Subtype.ext e)
  · intro p
    have table : ∀ z : Is18S4, z∈is18A → ∃ w c : Is18S4,
        w∈is18V ∧ c∈is18Factor 2 ∧ w*c=z := by decide
    obtain ⟨w,c,hw,hc,form⟩ := table p.val p.property
    exact ⟨⟨⟨w,is18ThirdIncludes hw⟩,hw⟩,⟨⟨c,is18CycleIncludes hc⟩,hc⟩,Subtype.ext form⟩

theorem exercise18ChainSplitsAtEveryStep :
    (internalFactorises (⊥ : Subgroup is18W) (⊤ : Subgroup is18W) ∧
      (⊥ : Subgroup is18W) ⊓ ⊤=⊥) ∧
    ((is18W.subgroupOf is18V).Normal ∧
      (is18W.subgroupOf is18V ⊓ (is18Factor 1).subgroupOf is18V=⊥) ∧
      internalFactorises (is18W.subgroupOf is18V) ((is18Factor 1).subgroupOf is18V)) ∧
    ((is18V.subgroupOf is18A).Normal ∧
      (is18V.subgroupOf is18A ⊓ (is18Factor 2).subgroupOf is18A=⊥) ∧
      internalFactorises (is18V.subgroupOf is18A) ((is18Factor 2).subgroupOf is18A)) ∧
    (is18A.Normal ∧ is18A ⊓ is18Factor 3=⊥ ∧ internalFactorises is18A (is18Factor 3)) := by
  refine ⟨⟨fun g => ⟨1,⟨g,mem_top g⟩,one_mul _⟩,bot_inf_eq _⟩,is18KleinStep,is18AlternatingStep,
    inferInstance,?_,?_⟩
  · apply bot_unique
    intro p hp
    exact mem_bot.mpr ((by decide : ∀ z : Is18S4, z∈is18A → z∈is18Factor 3 → z=1) p hp.1 hp.2)
  · intro p
    obtain ⟨a,b,ha,hb,eq⟩ := (by decide : ∀ z : Is18S4, ∃ a b : Is18S4,
      a∈is18A ∧ b∈is18Factor 3 ∧ a*b=z) p
    exact ⟨⟨a,ha⟩,⟨b,hb⟩,eq⟩

private def is18CompleteChain : InternalSemidirectChain 4 (⊤ : Subgroup Is18S4) := by
  let c1 : InternalSemidirectChain 1 is18W :=
    .step (factor := is18W) .start bot_le le_rfl (normal_bot.subgroupOf _) (by
      simpa only [subgroupOf_self,subgroupOf_eq_bot.mpr disjoint_bot_left] using
        exercise18ChainSplitsAtEveryStep.1.1) (by
      rw [subgroupOf_self,subgroupOf_eq_bot.mpr disjoint_bot_left,bot_inf_eq])
  let c2 : InternalSemidirectChain 2 is18V :=
    .step (factor := is18Factor 1) c1 is18FirstIncludes is18SecondIncludes is18KleinStep.1 is18KleinStep.2.2 is18KleinStep.2.1
  let c3 : InternalSemidirectChain 3 is18A :=
    .step (factor := is18Factor 2) c2 is18ThirdIncludes is18CycleIncludes is18AlternatingStep.1
      is18AlternatingStep.2.2 is18AlternatingStep.2.1
  have final := exercise18ChainSplitsAtEveryStep.2.2.2
  exact .step (factor := is18Factor 3) c3 le_top le_top (final.1.subgroupOf _) (fun g => by
    obtain ⟨a,b,eq⟩ := final.2.2 g.val
    exact ⟨⟨⟨a,mem_top _⟩,a.property⟩,⟨⟨b,mem_top _⟩,b.property⟩,Subtype.ext eq⟩)
      (by
        apply bot_unique
        intro x hx
        have h : (x : Is18S4)∈is18A ⊓ is18Factor 3 := ⟨hx.1,hx.2⟩
        rw [final.2.1] at h
        exact mem_bot.mpr (Subtype.ext (mem_bot.mp h)))

theorem exercise18UniqueFourCoordinates :
    Function.Bijective (internalChainWord is18CompleteChain) :=
  internalChainWordBijective is18CompleteChain

theorem exercise18OrderFromFactors :
    Nat.card (⊤ : Subgroup Is18S4) = 2*2*3*2 := by
  rw [internalChainOrder is18CompleteChain]
  change 1*Nat.card (is18Factor 0)*Nat.card (is18Factor 1)*Nat.card (is18Factor 2)*
    Nat.card (is18Factor 3)=2*2*3*2
  have card (i : Fin 4) : Nat.card (is18Factor i)=(is18FactorSets i).card := Nat.card_eq_finsetCard _
  simp only [card]
  decide

private def is18CycleFour : Is18S4 := (Equiv.swap 0 1 : Is18S4)*Equiv.swap 1 2*Equiv.swap 2 3
private def is18Cycle134 : Is18S4 := (Equiv.swap 0 2 : Is18S4)*Equiv.swap 2 3
private def is18PeelV : Is18S4 := (Equiv.swap 0 3 : Is18S4)*Equiv.swap 1 2

theorem exercise18FourCyclePeeling :
    is18CycleFour*is18H4Gen=is18Cycle134 ∧
      is18Cycle134*is18H3Gen⁻¹=is18PeelV ∧ is18PeelV ∈ is18V ∧ is18PeelV∉is18W ∧
      is18PeelV*is18H2Gen⁻¹=is18H1Gen ∧
      is18CycleFour=is18H1Gen*is18H2Gen*is18H3Gen*is18H4Gen := by decide

theorem exercise18TranspositionPeeling :
    (Equiv.swap 0 2 : Is18S4)*is18H4Gen=is18H3Gen ∧
      (Equiv.swap 0 2 : Is18S4)=(1 : Is18S4)*1*is18H3Gen*is18H4Gen := by decide

theorem exercise18FirstTermNotNormalInS4 : ¬ is18W.Normal := by
  intro normal
  let τ : Is18S4 := Equiv.swap 0 2
  have mem : is18H1Gen ∈ is18W := by decide
  have con := normal.conj_mem _ mem τ
  have eq : τ*is18H1Gen*τ⁻¹=is18PeelV := by decide
  rw [eq] at con
  exact (by decide : is18PeelV∉is18W) con

end IteratedSymmetricFour

end

section

section SylowDecompositionsOfOrderTwelve

open Subgroup
open Arche.Lessons.Products.InternalDirectProduct

variable {G : Type*} [Group G] [Finite G] (size : Nat.card G=12)

private local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
private local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

private theorem is19Factor2 : (12 : ℕ).factorization 2=2 := by
  change (2^2*3 : ℕ).factorization 2=2
  rw [Nat.factorization_mul (by decide) (by decide),Nat.Prime.factorization_pow Nat.prime_two,
    Nat.Prime.factorization Nat.prime_three]
  simp

private theorem is19Factor3 : (12 : ℕ).factorization 3=1 := by
  change (2^2*3 : ℕ).factorization 3=1
  rw [Nat.factorization_mul (by decide) (by decide),Nat.Prime.factorization_pow Nat.prime_two,
    Nat.Prime.factorization Nat.prime_three]
  simp

include size

private theorem is19SylowTwoCard (P : Sylow 2 G) : Nat.card P=4 := by
  rw [P.card_eq_multiplicity,size,is19Factor2]
  decide

private theorem is19SylowThreeCard (P : Sylow 3 G) : Nat.card P=3 := by
  rw [P.card_eq_multiplicity,size,is19Factor3,pow_one]

private def is19SylowTwo (P : Subgroup G) (card : Nat.card P=4) : Sylow 2 G :=
  Sylow.ofCard P (by rw [card,size,is19Factor2]; decide)

private def is19SylowThree (P : Subgroup G) (card : Nat.card P=3) : Sylow 3 G :=
  Sylow.ofCard P (by rw [card,size,is19Factor3,pow_one])

theorem exercise19OrderTwelveNormalIffUniqueThree :
    (∃ P : Subgroup G, Nat.card P=3 ∧ P.Normal) ↔
      ∃! P : Subgroup G, Nat.card P=3 := by
  constructor
  · rintro ⟨P,cp,np⟩
    let P' := is19SylowThree size P cp
    let : Unique (Sylow 3 G) := Sylow.unique_of_normal P' np
    refine ⟨P,cp,fun Q cq => ?_⟩
    exact congrArg Sylow.toSubgroup (Subsingleton.elim (is19SylowThree size Q cq) P')
  · rintro ⟨P,cp,only⟩
    let : Subsingleton (Sylow 3 G) := ⟨fun Q R => Sylow.ext
      ((only Q.toSubgroup (is19SylowThreeCard size Q)).trans
        (only R.toSubgroup (is19SylowThreeCard size R)).symm)⟩
    exact ⟨P,cp,Sylow.normal_of_subsingleton (is19SylowThree size P cp)⟩

theorem exercise19OrderTwelveNormalIffUniqueFour :
    (∃ P : Subgroup G, Nat.card P=4 ∧ P.Normal) ↔
      ∃! P : Subgroup G, Nat.card P=4 := by
  constructor
  · rintro ⟨P,cp,np⟩
    let P' := is19SylowTwo size P cp
    let : Unique (Sylow 2 G) := Sylow.unique_of_normal P' np
    refine ⟨P,cp,fun Q cq => ?_⟩
    exact congrArg Sylow.toSubgroup (Subsingleton.elim (is19SylowTwo size Q cq) P')
  · rintro ⟨P,cp,only⟩
    let : Subsingleton (Sylow 2 G) := ⟨fun Q R => Sylow.ext
      ((only Q.toSubgroup (is19SylowTwoCard size Q)).trans
        (only R.toSubgroup (is19SylowTwoCard size R)).symm)⟩
    exact ⟨P,cp,Sylow.normal_of_subsingleton (is19SylowTwo size P cp)⟩

theorem exercise19OrderTwelveDecompositionTypes :
    ((∃ (P Q : Subgroup G), Nat.card P=3 ∧ Nat.card Q=4 ∧ P.Normal ∧ P ⊓ Q=⊥ ∧
        internalFactorises P Q) ↔ ∃! P : Subgroup G, Nat.card P=3) ∧
    ((∃ (P Q : Subgroup G), Nat.card P=4 ∧ Nat.card Q=3 ∧ P.Normal ∧ P ⊓ Q=⊥ ∧
        internalFactorises P Q) ↔ ∃! P : Subgroup G, Nat.card P=4) := by
  refine ⟨?_,?_⟩
  · rw [← exercise19OrderTwelveNormalIffUniqueThree size]
    constructor
    · rintro ⟨P,Q,cp,cq,np,h⟩
      exact ⟨P,cp,np⟩
    · rintro ⟨P,cp,np⟩
      obtain ⟨Q⟩ := (Sylow.nonempty : Nonempty (Sylow 2 G))
      have cq := is19SylowTwoCard size Q
      have meet : P ⊓ (Q : Subgroup G)=⊥ :=
        internalTrivialMeetOfCoprime P Q (by rw [cp,cq]; decide)
      exact ⟨P,Q,cp,cq,np,meet,(internalFiniteCriterionByCounting P Q).1 meet (by rw [cp,cq,size])⟩
  · rw [← exercise19OrderTwelveNormalIffUniqueFour size]
    constructor
    · rintro ⟨P,Q,cp,cq,np,h⟩
      exact ⟨P,cp,np⟩
    · rintro ⟨P,cp,np⟩
      obtain ⟨Q⟩ := (Sylow.nonempty : Nonempty (Sylow 3 G))
      have cq := is19SylowThreeCard size Q
      have meet : P ⊓ (Q : Subgroup G)=⊥ :=
        internalTrivialMeetOfCoprime P Q (by rw [cp,cq]; decide)
      exact ⟨P,Q,cp,cq,np,meet,(internalFiniteCriterionByCounting P Q).1 meet (by rw [cp,cq,size])⟩

theorem exercise19OrderTwelveBothIffAbelian :
    ((∃! P : Subgroup G, Nat.card P=3) ∧ (∃! Q : Subgroup G, Nat.card Q=4)) ↔ IsMulCommutative G := by
  rw [← exercise19OrderTwelveNormalIffUniqueThree size,← exercise19OrderTwelveNormalIffUniqueFour size]
  constructor
  · rintro ⟨⟨P,cp,np⟩,⟨Q,cq,nq⟩⟩
    have meet : P ⊓ Q=⊥ := internalTrivialMeetOfCoprime P Q (by rw [cp,cq]; decide)
    have fac := (internalFiniteCriterionByCounting P Q).1 meet (by rw [cp,cq,size])
    let : IsCyclic P := isCyclic_of_prime_card cp
    let : IsMulCommutative Q := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2)
      (by convert cq using 1)
    let e := internalIsoByMultiplication P Q meet ((internalFactorisesIffFullProduct P Q).mp fac)
    exact ⟨⟨fun x y => e.symm.injective (by rw [map_mul,map_mul]; exact mul_comm' _ _)⟩⟩
  · intro comm
    let : IsMulCommutative G := comm
    obtain ⟨P⟩ := (Sylow.nonempty : Nonempty (Sylow 3 G))
    obtain ⟨Q⟩ := (Sylow.nonempty : Nonempty (Sylow 2 G))
    exact ⟨⟨P,is19SylowThreeCard size P,inferInstance⟩,⟨Q,is19SylowTwoCard size Q,inferInstance⟩⟩

private theorem is19NumberOfSylowThree : Nat.card (Sylow 3 G)=1 ∨ Nat.card (Sylow 3 G)=4 := by
  obtain ⟨P⟩ := (Sylow.nonempty : Nonempty (Sylow 3 G))
  have cp := is19SylowThreeCard size P
  have product := P.toSubgroup.card_mul_index
  rw [cp,size] at product
  have index : P.toSubgroup.index=4 := by omega
  have div := Sylow.card_dvd_index P
  rw [index] at div
  have cards := card_sylow_modEq_one 3 G
  change Nat.card (Sylow 3 G)%3=1 at cards
  have le := Nat.le_of_dvd (by decide : 0 < 4) div
  omega

private theorem is19SharedThreeTrivial (P Q : Sylow 3 G) (x : G)
    (pm : x∈P) (qm : x∈Q) (nontrivial : x≠1) : P=Q := by
  have div : orderOf x∣3 := by
    have h := orderOf_dvd_natCard (⟨x,pm⟩ : P)
    rw [← Subgroup.orderOf_coe (⟨x,pm⟩ : P)] at h
    exact (is19SylowThreeCard size P) ▸ h
  have xord : orderOf x=3 := (Nat.dvd_prime Nat.prime_three).mp div |>.resolve_left
    (fun h => nontrivial (orderOf_eq_one_iff.mp h))
  have pc := is19SylowThreeCard size P
  have qc := is19SylowThreeCard size Q
  have p : zpowers x=P.toSubgroup := Subgroup.eq_of_le_of_card_ge (zpowers_le.mpr pm)
    (by rw [pc,Nat.card_zpowers,xord])
  have q : zpowers x=Q.toSubgroup := Subgroup.eq_of_le_of_card_ge (zpowers_le.mpr qm)
    (by rw [qc,Nat.card_zpowers,xord])
  exact Sylow.ext (p.symm.trans q)

private theorem is19FourSylowThreeForceUniqueFour (four : Nat.card (Sylow 3 G)=4) :
    Subsingleton (Sylow 2 G) := by
  classical
  let : Fintype G := Fintype.ofFinite G
  let : Fintype (Sylow 3 G) := Fintype.ofFinite _
  let : ∀ P : Sylow 3 G, Fintype P := fun P => Fintype.ofFinite P
  let source := Σ P : Sylow 3 G, {x : P // x.val≠1}
  let : Fintype source := inferInstance
  let f : source → G := fun z => z.2.val.val
  have inject : Function.Injective f := by
    rintro ⟨P,x⟩ ⟨Q,y⟩ e
    change x.val.val=y.val.val at e
    have same := is19SharedThreeTrivial size P Q x.val.val x.val.property (e.symm ▸ y.val.property) x.property
    subst Q
    exact congrArg (Sigma.mk P) (Subtype.ext (Subtype.ext e))
  let S := Finset.univ.image f
  have sourceCard : Fintype.card source=8 := by
    change Fintype.card (Σ P : Sylow 3 G, {x : P // x.val≠1})=8
    rw [Fintype.card_sigma]
    have cc (P : Sylow 3 G) : Fintype.card {x : P // x.val≠1}=2 := by
      let e : {x : P // x.val≠1} ≃ {x : P // x≠1} :=
        Equiv.subtypeEquivProp (funext fun x => propext (not_congr (show ((x : P) : G)=1 ↔ x=1 from by
          change ((x : P) : G)=(↑(1 : P) : G) ↔ x=1
          exact Subtype.coe_inj)))
      rw [Fintype.card_congr e,Fintype.card_subtype_compl (· = (1 : P))]
      let e' : {x : P // x=1} ≃ Unit :=
        ⟨fun _ => (),fun _ => ⟨1,rfl⟩,fun x => Subtype.ext x.property.symm,fun _ => rfl⟩
      rw [Fintype.card_congr e',Fintype.card_unit]
      have count : Fintype.card P=3 := (Nat.card_eq_fintype_card (α := P)).symm.trans (is19SylowThreeCard size P)
      exact congrArg (fun n : ℕ => n-1) count
    simp_rw [cc]
    rw [Finset.sum_const,Finset.card_univ,← Nat.card_eq_fintype_card,four]
    decide
  have s8 : S.card=8 := by rw [Finset.card_image_of_injective _ inject,Finset.card_univ,sourceCard]
  let R := Finset.univ \ S
  have r4 : R.card=4 := by
    have cardG : Fintype.card G=12 := Nat.card_eq_fintype_card.symm.trans size
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,cardG,s8]
  have all (P : Sylow 2 G) : (P.toSubgroup : Set G).toFinset=R := by
    apply Finset.eq_of_subset_of_card_le
    · intro x xP
      have xm : x∈P := Set.mem_toFinset.mp xP
      apply Finset.mem_sdiff.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      rintro hx
      obtain ⟨⟨Q,y⟩,_,eq⟩ := Finset.mem_image.mp hx
      change y.val.val=x at eq
      have yMem : x∈Q := eq ▸ y.val.property
      have xn : x≠1 := eq ▸ y.property
      have dTwo := orderOf_dvd_natCard (⟨x,xm⟩ : P)
      have dThree := orderOf_dvd_natCard (⟨x,yMem⟩ : Q)
      rw [← Subgroup.orderOf_coe (⟨x,xm⟩ : P)] at dTwo
      rw [← Subgroup.orderOf_coe (⟨x,yMem⟩ : Q)] at dThree
      change orderOf x ∣ Nat.card (P : Subgroup G) at dTwo
      rw [is19SylowTwoCard size P] at dTwo
      change orderOf x ∣ Nat.card (Q : Subgroup G) at dThree
      rw [is19SylowThreeCard size Q] at dThree
      exact xn (orderOf_eq_one_iff.mp (Nat.dvd_one.mp ((Nat.dvd_gcd dTwo dThree).trans (dvd_of_eq rfl))))
    · rw [r4,Set.toFinset_card,← Nat.card_eq_fintype_card]
      exact (is19SylowTwoCard size P).ge
  refine ⟨fun P Q => Sylow.ext (Subgroup.ext fun x => ?_)⟩
  exact Set.mem_toFinset.symm.trans ((all P).trans (all Q).symm ▸ Iff.rfl) |>.trans Set.mem_toFinset

theorem exercise19OrderTwelveHasNormalSylow :
    (∃ P : Subgroup G, Nat.card P=3 ∧ P.Normal) ∨ (∃ P : Subgroup G, Nat.card P=4 ∧ P.Normal) := by
  rcases is19NumberOfSylowThree size with one|four
  · left
    obtain ⟨P⟩ := (Sylow.nonempty : Nonempty (Sylow 3 G))
    let : Subsingleton (Sylow 3 G) := (Nat.card_eq_one_iff_unique.mp one).1
    exact ⟨P,is19SylowThreeCard size P,Sylow.normal_of_subsingleton P⟩
  · right
    obtain ⟨P⟩ := (Sylow.nonempty : Nonempty (Sylow 2 G))
    let : Subsingleton (Sylow 2 G) := is19FourSylowThreeForceUniqueFour size four
    exact ⟨P,is19SylowTwoCard size P,Sylow.normal_of_subsingleton P⟩

theorem exercise19EveryOrderTwelveSplits :
    (∃ (P Q : Subgroup G), Nat.card P=3 ∧ Nat.card Q=4 ∧ P.Normal ∧ P ⊓ Q=⊥ ∧
        internalFactorises P Q) ∨
    (∃ (P Q : Subgroup G), Nat.card P=4 ∧ Nat.card Q=3 ∧ P.Normal ∧ P ⊓ Q=⊥ ∧
        internalFactorises P Q) := by
  rcases exercise19OrderTwelveHasNormalSylow size with h|h
  · exact Or.inl ((exercise19OrderTwelveDecompositionTypes size).1.mpr
      ((exercise19OrderTwelveNormalIffUniqueThree size).mp h))
  · exact Or.inr ((exercise19OrderTwelveDecompositionTypes size).2.mpr
      ((exercise19OrderTwelveNormalIffUniqueFour size).mp h))

end SylowDecompositionsOfOrderTwelve

end

section

section OrderTwelveNamedModels

open Subgroup
open DihedralGroup
open Arche.Lessons.Products.SemidirectProducts

private def is19NamedSubgroup {G : Type*} [Group G] (S : Finset G)
    (one : 1∈S) (mul : ∀ a b, a∈S → b∈S → a*b∈S)
    (inv : ∀ a, a∈S → a⁻¹∈S) : Subgroup G where
  carrier := S
  one_mem' := one
  mul_mem' {a b} := mul a b
  inv_mem' {a} := inv a

private theorem is19NamedSize {G : Type*} [Group G] (S : Finset G)
    (one : 1∈S) (mul : ∀ a b, a∈S → b∈S → a*b∈S)
    (inv : ∀ a, a∈S → a⁻¹∈S) : Nat.card (is19NamedSubgroup S one mul inv)=S.card :=
  Nat.card_eq_finsetCard S

private theorem is19NoNormalThreeOfWitness {G : Type*} [Group G] [Finite G] (size : Nat.card G=12)
    (P : Subgroup G) (card : Nat.card P=3) (nn : ¬ P.Normal) :
    ¬ ∃ Q : Subgroup G, Nat.card Q=3 ∧ Q.Normal := by
  intro h
  obtain ⟨Q,_,unique⟩ := (exercise19OrderTwelveNormalIffUniqueThree size).mp h
  obtain ⟨R,rCard,normal⟩ := h
  have pr : P=R := (unique P card).trans (unique R rCard).symm
  exact nn (pr.symm ▸ normal)

private theorem is19NoNormalFourOfWitness {G : Type*} [Group G] [Finite G] (size : Nat.card G=12)
    (P : Subgroup G) (card : Nat.card P=4) (nn : ¬ P.Normal) :
    ¬ ∃ Q : Subgroup G, Nat.card Q=4 ∧ Q.Normal := by
  rintro h
  obtain ⟨Q,_,unique⟩ := (exercise19OrderTwelveNormalIffUniqueFour size).mp h
  obtain ⟨R,rCard,normal⟩ := h
  have pr : P=R := (unique P card).trans (unique R rCard).symm
  exact nn (pr.symm ▸ normal)

private theorem is19NamedBoth {G : Type*} [Group G] [Finite G]
    (P Q : Subgroup G) (p : Nat.card P=3) (q : Nat.card Q=4) (sz : Nat.card G=12)
    (pn : P.Normal) (qn : Q.Normal) :
    P.Normal ∧ Q.Normal ∧ P.IsComplement' Q ∧ Q.IsComplement' P :=
  ⟨pn,qn,isComplement'_of_coprime (by rw [p,q,sz]) (by rw [p,q]; decide),
    isComplement'_of_coprime (by rw [p,q,sz]) (by rw [p,q]; decide)⟩

abbrev Exercise19C12 := InternalSemiNamedC 12

def exercise19C12Three : Subgroup Exercise19C12 := zpowers (Multiplicative.ofAdd 4)
def exercise19C12Four : Subgroup Exercise19C12 := zpowers (Multiplicative.ofAdd 3)

theorem exercise19CyclicTwelveBoth :
    Nat.card exercise19C12Three=3 ∧ Nat.card exercise19C12Four=4 ∧ IsCyclic exercise19C12Four ∧
    exercise19C12Three.Normal ∧ exercise19C12Four.Normal ∧
    exercise19C12Three.IsComplement' exercise19C12Four ∧ exercise19C12Four.IsComplement' exercise19C12Three := by
  change Nat.card (zpowers (Multiplicative.ofAdd (4 : ZMod 12)))=3 ∧
    Nat.card (zpowers (Multiplicative.ofAdd (3 : ZMod 12)))=4 ∧ _
  have o3 : orderOf (Multiplicative.ofAdd (4 : ZMod 12))=3 := by
    let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    exact orderOf_eq_prime (by decide) (by decide)
  have o4 : orderOf (Multiplicative.ofAdd (3 : ZMod 12))=4 := by
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact orderOf_eq_prime_pow (p := 2) (n := 1) (by decide) (by decide)
  have p := (Nat.card_zpowers _).trans o3
  have q := (Nat.card_zpowers _).trans o4
  exact ⟨p,q,inferInstanceAs (IsCyclic (zpowers (Multiplicative.ofAdd (3 : ZMod 12)))),
    is19NamedBoth _ _ p q (Nat.card_eq_fintype_card.trans (by decide)) inferInstance inferInstance⟩

abbrev Exercise19C6C2 := InternalSemiNamedC 6 × InternalSemiNamedC 2

private def is19C6C2Pair (a : ZMod 6) (b : ZMod 2) : Exercise19C6C2 :=
  (Multiplicative.ofAdd a,Multiplicative.ofAdd b)

def exercise19C6C2Three : Subgroup Exercise19C6C2 := zpowers (is19C6C2Pair 2 0)

private def is19C6C2FourSet : Finset Exercise19C6C2 :=
  {is19C6C2Pair 0 0,is19C6C2Pair 3 0,is19C6C2Pair 0 1,is19C6C2Pair 3 1}

def exercise19C6C2Four : Subgroup Exercise19C6C2 :=
  is19NamedSubgroup is19C6C2FourSet (by decide) (by decide) (by decide)

theorem exercise19C6C2Both :
    Nat.card exercise19C6C2Three=3 ∧ Nat.card exercise19C6C2Four=4 ∧
    (∀ x : exercise19C6C2Four, x^2=1) ∧ exercise19C6C2Three.Normal ∧ exercise19C6C2Four.Normal ∧
    exercise19C6C2Three.IsComplement' exercise19C6C2Four ∧ exercise19C6C2Four.IsComplement' exercise19C6C2Three := by
  have p : Nat.card exercise19C6C2Three=3 := by
    change Nat.card (zpowers _)=3
    rw [Nat.card_zpowers]
    let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    exact orderOf_eq_prime (by decide) (by decide)
  have q : Nat.card exercise19C6C2Four=4 := (is19NamedSize is19C6C2FourSet _ _ _).trans (by decide)
  have h (x : exercise19C6C2Four) : x^2=1 := Subtype.ext
    ((by decide : ∀ x : Exercise19C6C2, x∈is19C6C2FourSet → x^2=1) x.val x.property)
  exact ⟨p,q,h,is19NamedBoth _ _ p q (Nat.card_eq_fintype_card.trans (by decide)) inferInstance inferInstance⟩

abbrev Exercise19D6 := DihedralGroup 6

private def is19D6ThreeSet : Finset Exercise19D6 := {r 0,r 2,r 4}
private def is19D6FourSet (i : Fin 3) : Finset Exercise19D6 := {r 0,r 3,sr (-(i.val : ZMod 6)),sr (-(i.val : ZMod 6)+3)}

def exercise19D6Three : Subgroup Exercise19D6 :=
  is19NamedSubgroup is19D6ThreeSet (by decide) (by decide) (by decide)

def exercise19D6Four (i : Fin 3) : Subgroup Exercise19D6 :=
  is19NamedSubgroup (is19D6FourSet i)
    ((by decide : ∀ j, 1∈is19D6FourSet j) i)
    ((by decide : ∀ j a b, a∈is19D6FourSet j → b∈is19D6FourSet j → a*b∈is19D6FourSet j) i)
    ((by decide : ∀ j a, a∈is19D6FourSet j → a⁻¹∈is19D6FourSet j) i)

theorem exercise19D6ThreeByFour :
    Nat.card exercise19D6Three=3 ∧ exercise19D6Three.Normal ∧
    (∀ i, Nat.card (exercise19D6Four i)=4 ∧ exercise19D6Three.IsComplement' (exercise19D6Four i) ∧
      (∀ a : exercise19D6Four i, a^2=1)) ∧
    ¬ ∃ Q : Subgroup Exercise19D6, Nat.card Q=4 ∧ Q.Normal := by
  have p : Nat.card exercise19D6Three=3 := (is19NamedSize is19D6ThreeSet _ _ _).trans (by decide)
  have q (i) : Nat.card (exercise19D6Four i)=4 := (is19NamedSize (is19D6FourSet i) _ _ _).trans
    ((by decide : ∀ i, (is19D6FourSet i).card=4) i)
  have sz : Nat.card Exercise19D6=12 := Nat.card_eq_fintype_card.trans (by decide)
  have nn : ¬ (exercise19D6Four 0).Normal := by
    intro n
    exact (by decide : r 1 * (sr 0 : Exercise19D6) * (r 1)⁻¹ ∉ is19D6FourSet 0)
      (n.conj_mem (sr 0) (by decide : (sr 0 : Exercise19D6)∈is19D6FourSet 0) (r 1))
  refine ⟨p,⟨fun a ha g => (by decide : ∀ a g, a∈is19D6ThreeSet → g*a*g⁻¹∈is19D6ThreeSet) a g ha⟩,
    ?_,is19NoNormalFourOfWitness sz _ (q 0) nn⟩
  intro i
  exact ⟨q i,isComplement'_of_coprime (by rw [p,q,sz]) (by rw [p,q]; decide),fun a =>
    Subtype.ext ((by decide : ∀ i a, a∈is19D6FourSet i → a^2=1) i a.val a.property)⟩

theorem exercise19D6ActionKernel :
    ∀ x : Exercise19D6, x∈is19D6FourSet 0 →
      ((∀ a : Exercise19D6, a∈is19D6ThreeSet → x*a*x⁻¹=a) ↔ x=1 ∨ x=r 3) := by decide

private theorem is19Dic3Period : (-1 : ZMod 3)^4=1 := by decide

abbrev Exercise19Dic3 := ResidueTwistProduct 4 (-1 : ZMod 3) is19Dic3Period

private abbrev is19Dic3Pair := residueTwistPair 4 (-1 : ZMod 3) is19Dic3Period

private local instance : Fintype Exercise19Dic3 :=
  Fintype.ofEquiv _ (cyclicTwistPairEquiv 4 (twistUnitOfPeriod 4 (-1 : ZMod 3) is19Dic3Period)
    (twistUnitOfPeriodPow 4 (-1 : ZMod 3) is19Dic3Period)).symm

private def is19Dic3ThreeSet : Finset Exercise19Dic3 := {is19Dic3Pair 0 0,is19Dic3Pair 1 0,is19Dic3Pair 2 0}
private def is19Dic3FourSet (i : ZMod 3) : Finset Exercise19Dic3 :=
  {is19Dic3Pair 0 0,is19Dic3Pair i 1,is19Dic3Pair 0 2,is19Dic3Pair i 3}

def exercise19Dic3Three : Subgroup Exercise19Dic3 :=
  is19NamedSubgroup is19Dic3ThreeSet (by decide) (by decide) (by decide)

def exercise19Dic3Four (i : ZMod 3) : Subgroup Exercise19Dic3 :=
  is19NamedSubgroup (is19Dic3FourSet i)
    ((by decide : ∀ j, 1∈is19Dic3FourSet j) i)
    ((by decide : ∀ j a b, a∈is19Dic3FourSet j → b∈is19Dic3FourSet j → a*b∈is19Dic3FourSet j) i)
    ((by decide : ∀ j a, a∈is19Dic3FourSet j → a⁻¹∈is19Dic3FourSet j) i)

theorem exercise19Dic3ThreeByFour :
    Nat.card exercise19Dic3Three=3 ∧ exercise19Dic3Three.Normal ∧
    (∀ i, Nat.card (exercise19Dic3Four i)=4 ∧ exercise19Dic3Three.IsComplement' (exercise19Dic3Four i) ∧
      exercise19Dic3Four i = zpowers (is19Dic3Pair i 1)) ∧
    ¬ ∃ Q : Subgroup Exercise19Dic3, Nat.card Q=4 ∧ Q.Normal := by
  have p : Nat.card exercise19Dic3Three=3 := (is19NamedSize is19Dic3ThreeSet _ _ _).trans (by decide)
  have q (i) : Nat.card (exercise19Dic3Four i)=4 := (is19NamedSize (is19Dic3FourSet i) _ _ _).trans
    ((by decide : ∀ i, (is19Dic3FourSet i).card=4) i)
  have sz : Nat.card Exercise19Dic3=12 := (Nat.card_congr (cyclicTwistPairEquiv 4
    (twistUnitOfPeriod 4 (-1 : ZMod 3) is19Dic3Period)
    (twistUnitOfPeriodPow 4 (-1 : ZMod 3) is19Dic3Period))).trans (Nat.card_eq_fintype_card.trans (by decide))
  have nn : ¬ (exercise19Dic3Four 0).Normal := by
    intro n
    exact (by decide : is19Dic3Pair 1 0*is19Dic3Pair 0 1*(is19Dic3Pair 1 0)⁻¹ ∉ is19Dic3FourSet 0)
      (n.conj_mem _ (by decide : is19Dic3Pair 0 1∈is19Dic3FourSet 0) (is19Dic3Pair 1 0))
  refine ⟨p,⟨fun a ha g => (by decide : ∀ a g, a∈is19Dic3ThreeSet → g*a*g⁻¹∈is19Dic3ThreeSet) a g ha⟩,
    ?_,is19NoNormalFourOfWitness sz _ (q 0) nn⟩
  intro i
  refine ⟨q i,isComplement'_of_coprime (by rw [p,q,sz]) (by rw [p,q]; decide),?_⟩
  symm
  apply eq_of_le_of_card_ge (zpowers_le.mpr ((by decide : ∀ i, is19Dic3Pair i 1∈is19Dic3FourSet i) i))
  rw [q,Nat.card_zpowers]
  have ord : orderOf (is19Dic3Pair i 1)=4 := by
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact orderOf_eq_prime_pow (p := 2) (n := 1)
      ((by decide : ∀ i, (is19Dic3Pair i 1)^2≠1) i) ((by decide : ∀ i, (is19Dic3Pair i 1)^4=1) i)
  rw [ord]

theorem exercise19Dic3ConjugationAndActionKernel :
    is19Dic3Pair 1 0*is19Dic3Pair 0 1*(is19Dic3Pair 1 0)⁻¹=is19Dic3Pair 2 1 ∧
    (∀ x : Exercise19Dic3, x∈is19Dic3FourSet 0 →
      ((∀ a : Exercise19Dic3, a∈is19Dic3ThreeSet → x*a*x⁻¹=a) ↔ x=1 ∨ x=is19Dic3Pair 0 2)) := by decide

private def is19A4KleinSet : Finset InternalSemiS4 :=
  {1,Equiv.swap 0 1*Equiv.swap 2 3,Equiv.swap 0 2*Equiv.swap 1 3,Equiv.swap 0 3*Equiv.swap 1 2}

private local instance (a : InternalSemiA4) : Decidable (a∈InternalSemiA4Klein) :=
  inferInstanceAs (Decidable ((a : InternalSemiS4)∈is19A4KleinSet))

theorem exercise19A4FourByThree :
    Nat.card InternalSemiA4Klein=4 ∧ Nat.card InternalSemiA4CyclePart=3 ∧
    (∀ a : InternalSemiA4Klein, a^2=1) ∧ InternalSemiA4Klein.Normal ∧
    InternalSemiA4Klein.IsComplement' InternalSemiA4CyclePart ∧
    ¬ ∃ P : Subgroup InternalSemiA4, Nat.card P=3 ∧ P.Normal := by
  have p : Nat.card InternalSemiA4Klein=4 := Nat.card_eq_fintype_card.trans (by decide)
  have q : Nat.card InternalSemiA4CyclePart=3 := by
    rw [internalSemiA4CyclePartIsCyclic,Nat.card_zpowers,internalSemiA4CycleOrder]
  have sz : Nat.card InternalSemiA4=12 := Nat.card_eq_fintype_card.trans (by decide)
  have nn : ¬ InternalSemiA4CyclePart.Normal := by
    intro n
    let g : InternalSemiA4 := ⟨(Equiv.swap 0 1 : InternalSemiS4)*Equiv.swap 2 3,
      Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
    have mem : internalSemiA4C∈InternalSemiA4CyclePart := by
      change ((internalSemiA4C : InternalSemiS4) (3 : Fin 4))=3
      decide
    have conj := n.conj_mem _ mem g
    change ((g*internalSemiA4C*g⁻¹ : InternalSemiA4) : InternalSemiS4) (3 : Fin 4)=3 at conj
    exact (by decide : ((g*internalSemiA4C*g⁻¹ : InternalSemiA4) : InternalSemiS4) (3 : Fin 4)≠3) conj
  exact ⟨p,q,by decide,inferInstance,isComplement'_of_coprime (by rw [p,q,sz]) (by rw [p,q]; decide),
    is19NoNormalThreeOfWitness sz _ q nn⟩

open scoped Pointwise

private theorem is19ConjugateFour {G : Type*} [Group G] [Finite G] (sz : Nat.card G=12)
    (K Q : Subgroup G) (kc : Nat.card K=4) (qc : Nat.card Q=4) :
    ∃ g : G, ∀ x : G, x∈Q ↔ g⁻¹*x*g∈K := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let K' := is19SylowTwo sz K kc
  let Q' := is19SylowTwo sz Q qc
  obtain ⟨g,hg⟩ := MulAction.exists_smul_eq G K' Q'
  have eq : Q=MulAut.conj g • K := (congrArg Sylow.toSubgroup hg).symm
  refine ⟨g,fun x => ?_⟩
  rw [eq,Subgroup.mem_pointwise_smul_iff_inv_smul_mem,← map_inv,MulAut.smul_def,MulAut.conj_apply,inv_inv]

theorem exercise19D6FourCatalogue (Q : Subgroup Exercise19D6) :
    Nat.card Q=4 ↔ ∃ i : Fin 3, Q=exercise19D6Four i := by
  constructor
  · intro card
    have size : Nat.card Exercise19D6=12 := Nat.card_eq_fintype_card.trans (by decide)
    obtain ⟨g,he⟩ := is19ConjugateFour size (exercise19D6Four 0) Q
      ((exercise19D6ThreeByFour.2.2.1 0).1) card
    obtain ⟨i,hi⟩ := (by decide : ∀ g : Exercise19D6, ∃ i : Fin 3, ∀ x : Exercise19D6,
      g⁻¹*x*g∈is19D6FourSet 0 ↔ x∈is19D6FourSet i) g
    exact ⟨i,Subgroup.ext fun x => (he x).trans (hi x)⟩
  · rintro ⟨i,rfl⟩
    exact (exercise19D6ThreeByFour.2.2.1 i).1

theorem exercise19Dic3FourCatalogue (Q : Subgroup Exercise19Dic3) :
    Nat.card Q=4 ↔ ∃ i : ZMod 3, Q=exercise19Dic3Four i := by
  constructor
  · intro card
    have size : Nat.card Exercise19Dic3=12 := (Nat.card_congr (cyclicTwistPairEquiv 4
      (twistUnitOfPeriod 4 (-1 : ZMod 3) is19Dic3Period)
      (twistUnitOfPeriodPow 4 (-1 : ZMod 3) is19Dic3Period))).trans (Nat.card_eq_fintype_card.trans (by decide))
    obtain ⟨g,he⟩ := is19ConjugateFour size (exercise19Dic3Four 0) Q
      ((exercise19Dic3ThreeByFour.2.2.1 0).1) card
    obtain ⟨i,hi⟩ := (by decide : ∀ g : Exercise19Dic3, ∃ i : ZMod 3, ∀ x : Exercise19Dic3,
      g⁻¹*x*g∈is19Dic3FourSet 0 ↔ x∈is19Dic3FourSet i) g
    exact ⟨i,Subgroup.ext fun x => (he x).trans (hi x)⟩
  · rintro ⟨i,rfl⟩
    exact (exercise19Dic3ThreeByFour.2.2.1 i).1

theorem exercise19A4FourSylowThree : Nat.card (Sylow 3 InternalSemiA4)=4 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have sz : Nat.card InternalSemiA4=12 := Nat.card_eq_fintype_card.trans (by decide)
  rcases is19NumberOfSylowThree sz with h|h
  · obtain ⟨P⟩ := (Sylow.nonempty : Nonempty (Sylow 3 InternalSemiA4))
    let : Subsingleton (Sylow 3 InternalSemiA4) := (Nat.card_eq_one_iff_unique.mp h).1
    exact (exercise19A4FourByThree.2.2.2.2.2 ⟨P,is19SylowThreeCard sz P,Sylow.normal_of_subsingleton P⟩).elim
  · exact h

end OrderTwelveNamedModels

end

section

section Exercise20

open Matrix Subgroup

abbrev InternalSemiEx20SL := Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)

def internalSemiEx20I : InternalSemiEx20SL := ⟨!![0,1;-1,0],by decide⟩
def internalSemiEx20J : InternalSemiEx20SL := ⟨!![1,1;1,-1],by decide⟩
def internalSemiEx20K : InternalSemiEx20SL := internalSemiEx20I*internalSemiEx20J
def internalSemiEx20X : InternalSemiEx20SL := ⟨!![0,1;-1,-1],by decide⟩
def internalSemiEx20Minus : InternalSemiEx20SL := ⟨!![-1,0;0,-1],by decide⟩

private theorem internalSemiEx20Card : Nat.card InternalSemiEx20SL=24 :=
  Nat.card_eq_fintype_card.trans (by decide)

private theorem internalSemiEx20MinusScalar :
    ∀ A : InternalSemiEx20SL, Commute internalSemiEx20Minus A := by
  intro A
  apply Subtype.ext
  have diag : internalSemiEx20Minus.val=Matrix.diagonal (fun _ : Fin 2 => (-1 : ZMod 3)) := by decide
  change internalSemiEx20Minus.val*A.val=A.val*internalSemiEx20Minus.val
  rw [diag]
  ext i j
  simp [mul_comm]

theorem internalSemiEx20QuaternionTable :
    internalSemiEx20I^2=internalSemiEx20Minus ∧ internalSemiEx20J^2=internalSemiEx20Minus ∧
    internalSemiEx20K^2=internalSemiEx20Minus ∧
    internalSemiEx20K.val=!![1,-1;-1,-1] ∧
    internalSemiEx20J*internalSemiEx20K=internalSemiEx20I ∧
    internalSemiEx20K*internalSemiEx20I=internalSemiEx20J ∧
    internalSemiEx20J*internalSemiEx20I=internalSemiEx20Minus*internalSemiEx20K ∧
    internalSemiEx20K*internalSemiEx20J=internalSemiEx20Minus*internalSemiEx20I ∧
    internalSemiEx20I*internalSemiEx20K=internalSemiEx20Minus*internalSemiEx20J := by decide

private def internalSemiEx20QuaternionWord : InternalSemiQ8 → InternalSemiEx20SL
  | .a i => internalSemiEx20I^i.val
  | .xa i => internalSemiEx20J*internalSemiEx20I^i.val

def internalSemiEx20QuaternionHom : InternalSemiQ8 →* InternalSemiEx20SL where
  toFun := internalSemiEx20QuaternionWord
  map_one' := by decide
  map_mul' x y := (by decide : ∀ a b : InternalSemiQ8,
    internalSemiEx20QuaternionWord (a*b)=internalSemiEx20QuaternionWord a*internalSemiEx20QuaternionWord b) x y

abbrev InternalSemiEx20Q := internalSemiEx20QuaternionHom.range
abbrev InternalSemiEx20H := Subgroup.zpowers internalSemiEx20X

private theorem internalSemiEx20QuaternionInjective : Function.Injective internalSemiEx20QuaternionHom := by decide

noncomputable def internalSemiEx20QuaternionIso : InternalSemiQ8 ≃* InternalSemiEx20Q :=
  MonoidHom.ofInjective internalSemiEx20QuaternionInjective

private instance internalSemiEx20QMem : DecidablePred (· ∈ InternalSemiEx20Q) :=
  fun A => inferInstanceAs (Decidable (∃ x : InternalSemiQ8, internalSemiEx20QuaternionHom x=A))

private def internalSemiEx20QTable : Finset InternalSemiEx20SL :=
  {1,internalSemiEx20Minus,internalSemiEx20I,internalSemiEx20Minus*internalSemiEx20I,internalSemiEx20J,
   internalSemiEx20Minus*internalSemiEx20J,internalSemiEx20K,internalSemiEx20Minus*internalSemiEx20K}

theorem internalSemiEx20QuaternionCarrier (A : InternalSemiEx20SL) :
    A∈InternalSemiEx20Q ↔ A∈internalSemiEx20QTable :=
  (by decide : ∀ x : InternalSemiEx20SL, x∈InternalSemiEx20Q ↔ x∈internalSemiEx20QTable) A

private theorem internalSemiEx20QCard : Nat.card InternalSemiEx20Q=8 :=
  (Nat.card_congr internalSemiEx20QuaternionIso.symm.toEquiv).trans (Nat.card_eq_fintype_card.trans (by decide))

theorem internalSemiEx20XOrder : orderOf internalSemiEx20X=3 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact orderOf_eq_prime (by decide) (by decide)

private theorem internalSemiEx20HCard : Nat.card InternalSemiEx20H=3 :=
  (Nat.card_zpowers _).trans internalSemiEx20XOrder

private theorem internalSemiEx20HComplement : InternalSemiEx20Q.IsComplement' InternalSemiEx20H := by
  apply isComplement'_of_coprime
  · rw [internalSemiEx20QCard,internalSemiEx20HCard,internalSemiEx20Card]
  · rw [internalSemiEx20QCard,internalSemiEx20HCard]
    decide

theorem internalSemiEx20XCycleAction :
    internalSemiEx20X*internalSemiEx20I*internalSemiEx20X⁻¹=internalSemiEx20J ∧
    internalSemiEx20X*internalSemiEx20J*internalSemiEx20X⁻¹=internalSemiEx20K ∧
    internalSemiEx20X*internalSemiEx20K*internalSemiEx20X⁻¹=internalSemiEx20I := by decide

private theorem internalSemiEx20XPreservesQuaternion (q : InternalSemiEx20SL) (hq : q ∈ InternalSemiEx20Q) :
    internalSemiEx20X*q*internalSemiEx20X⁻¹ ∈ InternalSemiEx20Q := by
  rw [internalSemiEx20QuaternionCarrier] at hq ⊢
  have cm : Commute internalSemiEx20X internalSemiEx20Minus := (internalSemiEx20MinusScalar _).symm
  have neg (A : InternalSemiEx20SL) :
      internalSemiEx20X*(internalSemiEx20Minus*A)*internalSemiEx20X⁻¹ =
        internalSemiEx20Minus*(internalSemiEx20X*A*internalSemiEx20X⁻¹) := by
    rw [← mul_assoc internalSemiEx20X,cm.eq]
    group
  simp only [internalSemiEx20QTable,Finset.mem_insert,Finset.mem_singleton] at hq ⊢
  rcases hq with h|h|h|h|h|h|h|h <;> rw [h]
  · simp
  · rw [cm.eq,mul_assoc,mul_inv_cancel,mul_one]
    exact Or.inr (Or.inl rfl)
  · rw [internalSemiEx20XCycleAction.1]
    simp
  · rw [neg,internalSemiEx20XCycleAction.1]
    simp
  · rw [internalSemiEx20XCycleAction.2.1]
    simp
  · rw [neg,internalSemiEx20XCycleAction.2.1]
    simp
  · rw [internalSemiEx20XCycleAction.2.2]
    simp
  · rw [neg,internalSemiEx20XCycleAction.2.2]
    simp

instance internalSemiEx20QuaternionNormal : InternalSemiEx20Q.Normal where
  conj_mem q hq g := by
    obtain ⟨n,h,rfl⟩ := internalSemiNamedComplementSurjective internalSemiEx20HComplement g
    have rotate : (h : InternalSemiEx20SL)*q*(h : InternalSemiEx20SL)⁻¹ ∈ InternalSemiEx20Q := by
      have hm := mem_zpowers_iff_mem_range_orderOf.mp h.property
      rw [internalSemiEx20XOrder] at hm
      obtain ⟨k, hk, eq⟩ := Finset.mem_image.mp hm
      have lt : k<3 := Finset.mem_range.mp hk
      rw [← eq]
      interval_cases k
      · simpa using hq
      · simpa only [pow_one] using internalSemiEx20XPreservesQuaternion q hq
      · have step := internalSemiEx20XPreservesQuaternion _ (internalSemiEx20XPreservesQuaternion q hq)
        have same : internalSemiEx20X^2*q*(internalSemiEx20X^2)⁻¹ =
            internalSemiEx20X*(internalSemiEx20X*q*internalSemiEx20X⁻¹)*internalSemiEx20X⁻¹ := by
          rw [pow_two]
          group
        rwa [same]
    have rew : ((n : InternalSemiEx20SL)*(h : InternalSemiEx20SL))*q*
        ((n : InternalSemiEx20SL)*(h : InternalSemiEx20SL))⁻¹ =
        (n : InternalSemiEx20SL)*((h : InternalSemiEx20SL)*q*(h : InternalSemiEx20SL)⁻¹)*(n : InternalSemiEx20SL)⁻¹ := by group
    rw [rew]
    exact InternalSemiEx20Q.mul_mem (InternalSemiEx20Q.mul_mem n.property rotate)
      (InternalSemiEx20Q.inv_mem n.property)

private theorem internalSemiEx20Meet : InternalSemiEx20Q ⊓ InternalSemiEx20H=⊥ :=
  le_antisymm (disjoint_iff_inf_le.mp internalSemiEx20HComplement.disjoint) bot_le

noncomputable def internalSemiEx20SLAsQuaternionByThree :
    (InternalSemiEx20Q ⋊[internalConjugationAction InternalSemiEx20Q InternalSemiEx20H] InternalSemiEx20H) ≃*
      InternalSemiEx20SL :=
  internalSemidirectByMoving _ _ (internalSemiNamedComplementSurjective internalSemiEx20HComplement) internalSemiEx20Meet

abbrev InternalSemiEx20Z := zpowers internalSemiEx20Minus

private theorem internalSemiEx20MinusSquare : internalSemiEx20Minus*internalSemiEx20Minus=1 := by decide
private theorem internalSemiEx20MinusNe : internalSemiEx20Minus≠1 := by decide

private theorem internalSemiEx20ZMembership (x : InternalSemiEx20SL) : x∈InternalSemiEx20Z ↔
    x=1 ∨ x=internalSemiEx20Minus :=
  internalSemiNamedZpowersOfInvolution internalSemiEx20MinusSquare internalSemiEx20MinusNe x

private instance internalSemiEx20ZMem : DecidablePred (· ∈ InternalSemiEx20Z) :=
  fun x => decidable_of_iff _ (internalSemiEx20ZMembership x).symm

theorem internalSemiEx20UniquesInvolution (A : InternalSemiEx20SL) :
    orderOf A=2 ↔ A=internalSemiEx20Minus := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [orderOf_eq_prime_iff]
  exact (by decide : ∀ A : InternalSemiEx20SL, A^2=1 ∧ A≠1 ↔ A=internalSemiEx20Minus) A

theorem internalSemiEx20Centre : Subgroup.center InternalSemiEx20SL = InternalSemiEx20Z := by
  ext A
  rw [Subgroup.mem_center_iff,internalSemiEx20ZMembership]
  constructor
  · intro central
    have i := central internalSemiEx20I
    have j := central internalSemiEx20J
    exact (by decide : ∀ A : InternalSemiEx20SL,
      internalSemiEx20I*A=A*internalSemiEx20I → internalSemiEx20J*A=A*internalSemiEx20J →
        A=1 ∨ A=internalSemiEx20Minus) A i j
  · rintro (eq|eq) B
    · simp [eq]
    · exact eq ▸ (internalSemiEx20MinusScalar B).symm.eq

instance internalSemiEx20ZNormal : InternalSemiEx20Z.Normal := by
  rw [← internalSemiEx20Centre]
  infer_instance

private theorem internalSemiEx20ZCard : Nat.card InternalSemiEx20Z=2 :=
  (Nat.card_zpowers _).trans ((internalSemiEx20UniquesInvolution _).mpr rfl)

private theorem internalSemiEx20ZIndex : InternalSemiEx20Z.index=12 := by
  have h := InternalSemiEx20Z.card_mul_index
  rw [internalSemiEx20ZCard,internalSemiEx20Card] at h
  omega

theorem internalSemiEx20NoCentreComplement (K : Subgroup InternalSemiEx20SL) :
    ¬ InternalSemiEx20Z.IsComplement' K := by
  intro comp
  have card : Nat.card K=12 := comp.symm.index_eq_card.symm.trans internalSemiEx20ZIndex
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨x,ord⟩ := exists_prime_orderOf_dvd_card' (G:=K) 2 (card ▸ (by decide : 2∣12))
  have order : orderOf (x : InternalSemiEx20SL)=2 := (orderOf_injective _ K.subtype_injective x).trans ord
  have minus : (x : InternalSemiEx20SL)=internalSemiEx20Minus := (internalSemiEx20UniquesInvolution _).mp order
  have dis := comp.disjoint
  rw [disjoint_iff_inf_le] at dis
  exact internalSemiEx20MinusNe (Subgroup.mem_bot.mp
    (dis (show internalSemiEx20Minus ∈ InternalSemiEx20Z ⊓ K from ⟨mem_zpowers _,minus ▸ x.property⟩)))

private theorem internalSemiEx20OrderTwoSubgroup (K : Subgroup InternalSemiEx20SL) (card : Nat.card K=2) :
    K=InternalSemiEx20Z := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have dvd : 2∣Nat.card K := by rw [card]
  obtain ⟨x,ord⟩ := exists_prime_orderOf_dvd_card' (G:=K) 2 dvd
  have order : orderOf (x : InternalSemiEx20SL)=2 := (orderOf_injective _ K.subtype_injective x).trans ord
  have minus : (x : InternalSemiEx20SL)=internalSemiEx20Minus := (internalSemiEx20UniquesInvolution _).mp order
  apply le_antisymm ?_ (zpowers_le.mpr (minus ▸ x.property))
  intro y hy
  by_cases id : y=1
  · exact id ▸ InternalSemiEx20Z.one_mem
  · have ordY : orderOf (⟨y,hy⟩ : K)=2 := by
      have d := _root_.orderOf_dvd_natCard (x := (⟨y,hy⟩ : K))
      rw [card] at d
      apply (Nat.dvd_prime Nat.prime_two).mp d |>.resolve_left
      exact fun h => id (congrArg Subtype.val (orderOf_eq_one_iff.mp h))
    exact (internalSemiEx20ZMembership y).mpr (Or.inr ((internalSemiEx20UniquesInvolution y).mp
      ((orderOf_injective _ K.subtype_injective (⟨y,hy⟩ : K)).trans ordY)))

theorem internalSemiEx20NotC2TimesA4 : ¬ Nonempty ((InternalSemiNamedC 2 × InternalSemiA4) ≃* InternalSemiEx20SL) := by
  rintro ⟨e⟩
  let f : InternalSemiNamedC 2 →* InternalSemiEx20SL := e.toMonoidHom.comp (MonoidHom.inl _ _)
  let g : InternalSemiA4 →* InternalSemiEx20SL := e.toMonoidHom.comp (MonoidHom.inr _ _)
  have fInj : Function.Injective f := e.injective.comp (fun _ _ eq => congrArg Prod.fst eq)
  have fCard : Nat.card f.range=2 := (Nat.card_congr (MonoidHom.ofInjective fInj).symm.toEquiv).trans
    (Nat.card_eq_fintype_card.trans (by decide))
  have fIsZ : f.range=InternalSemiEx20Z := internalSemiEx20OrderTwoSubgroup f.range fCard
  have factor : internalFactorises f.range g.range := by
    intro z
    obtain ⟨⟨a,b⟩,rfl⟩ := e.surjective z
    refine ⟨⟨f a,⟨a,rfl⟩⟩,⟨g b,⟨b,rfl⟩⟩,?_⟩
    change e (a,1)*e (1,b)=e (a,b)
    rw [← map_mul]
    exact congrArg e (Prod.ext (mul_one _) (one_mul _))
  have dis : Disjoint f.range g.range := by
    rw [disjoint_iff_inf_le]
    intro z hz
    obtain ⟨a,rfl⟩ := hz.1
    obtain ⟨b,eq⟩ := hz.2
    have ab : ((1,b) : InternalSemiNamedC 2 × InternalSemiA4)=(a,1) := e.injective eq
    have a1 : a=1 := (congrArg Prod.fst ab).symm
    exact Subgroup.mem_bot.mpr (a1 ▸ map_one f)
  have complement := isComplement'_of_disjoint_and_mul_eq_univ dis
    ((internalFactorisesIffFullProduct f.range g.range).mp factor)
  rw [fIsZ] at complement
  exact internalSemiEx20NoCentreComplement g.range complement

private theorem internalSemiEx20ZLeQ : InternalSemiEx20Z ≤ InternalSemiEx20Q :=
  zpowers_le.mpr (by decide)

abbrev InternalSemiEx20Quotient := InternalSemiEx20SL ⧸ InternalSemiEx20Z

abbrev InternalSemiEx20QuotientQ : Subgroup InternalSemiEx20Quotient :=
  InternalSemiEx20Q.map (QuotientGroup.mk' InternalSemiEx20Z)

abbrev InternalSemiEx20QuotientH : Subgroup InternalSemiEx20Quotient :=
  (InternalSemiEx20H ⊔ InternalSemiEx20Z).map (QuotientGroup.mk' InternalSemiEx20Z)

theorem internalSemiEx20QuotientFactors :
    InternalSemiEx20QuotientQ.Normal ∧
    InternalSemiEx20QuotientQ ⊓ InternalSemiEx20QuotientH=⊥ ∧
    internalFactorises InternalSemiEx20QuotientQ InternalSemiEx20QuotientH :=
  internalQuotientFactorsByDedekind _ _ internalSemiEx20ZLeQ
    (internalSemiNamedComplementSurjective internalSemiEx20HComplement) internalSemiEx20Meet

private instance internalSemiEx20QQuotientNormal : InternalSemiEx20QuotientQ.Normal :=
  internalSemiEx20QuotientFactors.1

noncomputable def internalSemiEx20QuotientSplit :
    (InternalSemiEx20QuotientQ ⋊[internalConjugationAction InternalSemiEx20QuotientQ InternalSemiEx20QuotientH]
      InternalSemiEx20QuotientH) ≃* InternalSemiEx20Quotient :=
  internalSemidirectByMoving _ _ internalSemiEx20QuotientFactors.2.2 internalSemiEx20QuotientFactors.2.1

private theorem internalSemiEx20HMembership (x : InternalSemiEx20SL) : x∈InternalSemiEx20H ↔
    x=1 ∨ x=internalSemiEx20X ∨ x=internalSemiEx20X^2 := by
  rw [mem_zpowers_iff_mem_range_orderOf,internalSemiEx20XOrder]
  exact (by decide : ∀ x : InternalSemiEx20SL, x ∈ (Finset.range 3).image (internalSemiEx20X^·) ↔
    x=1 ∨ x=internalSemiEx20X ∨ x=internalSemiEx20X^2) x

private instance internalSemiEx20HMem : DecidablePred (· ∈ InternalSemiEx20H) :=
  fun x => decidable_of_iff _ (internalSemiEx20HMembership x).symm

private instance internalSemiA4KleinMem : DecidablePred (· ∈ InternalSemiA4Klein) :=
  fun x => inferInstanceAs (Decidable ((x : InternalSemiS4)∈InternalSemiS4Klein))

private def internalSemiEx20ToVKleinFun (A : InternalSemiEx20Q) : InternalSemiA4Klein :=
  if A.val = 1 ∨ A.val = internalSemiEx20Minus then 1
  else if A.val = internalSemiEx20I ∨ A.val = internalSemiEx20Minus*internalSemiEx20I then internalSemiA4Y 0
  else if A.val = internalSemiEx20J ∨ A.val = internalSemiEx20Minus*internalSemiEx20J then internalSemiA4Y 1
  else internalSemiA4Y 2

def internalSemiEx20ToVKlein : InternalSemiEx20Q →* InternalSemiA4Klein where
  toFun := internalSemiEx20ToVKleinFun
  map_one' := by decide
  map_mul' x y := (by decide : ∀ x y : InternalSemiEx20Q,
    internalSemiEx20ToVKleinFun (x*y)=internalSemiEx20ToVKleinFun x*internalSemiEx20ToVKleinFun y) x y

private def internalSemiEx20ToCycleFun (h : InternalSemiEx20H) : InternalSemiA4CyclePart :=
  if h.val=1 then 1 else if h.val=internalSemiEx20X then internalSemiA4CycleElt else internalSemiA4CycleElt^2

def internalSemiEx20ToCycle : InternalSemiEx20H →* InternalSemiA4CyclePart where
  toFun := internalSemiEx20ToCycleFun
  map_one' := by decide
  map_mul' x y := (by decide : ∀ x y : InternalSemiEx20H,
    internalSemiEx20ToCycleFun (x*y)=internalSemiEx20ToCycleFun x*internalSemiEx20ToCycleFun y) x y

private theorem internalSemiEx20ToVKleinSurj : Function.Surjective internalSemiEx20ToVKlein := by decide
private theorem internalSemiEx20ToCycleBij : Function.Bijective internalSemiEx20ToCycle := by decide

private theorem internalSemiEx20ActionRelabel (h : InternalSemiEx20H) (q : InternalSemiEx20Q) :
    internalSemiEx20ToVKlein (internalConjugationAction InternalSemiEx20Q InternalSemiEx20H h q) =
      internalConjugationAction InternalSemiA4Klein InternalSemiA4CyclePart
        (internalSemiEx20ToCycle h) (internalSemiEx20ToVKlein q) :=
  (by decide : ∀ h : InternalSemiEx20H, ∀ q : InternalSemiEx20Q,
    internalSemiEx20ToVKlein (internalConjugationAction InternalSemiEx20Q InternalSemiEx20H h q) =
      internalConjugationAction InternalSemiA4Klein InternalSemiA4CyclePart
        (internalSemiEx20ToCycle h) (internalSemiEx20ToVKlein q)) h q

private def internalSemiEx20FactorMap :
    (InternalSemiEx20Q ⋊[internalConjugationAction InternalSemiEx20Q InternalSemiEx20H] InternalSemiEx20H) →*
      (InternalSemiA4Klein ⋊[internalConjugationAction InternalSemiA4Klein InternalSemiA4CyclePart]
        InternalSemiA4CyclePart) :=
  SemidirectProduct.map internalSemiEx20ToVKlein internalSemiEx20ToCycle
    (fun h => MonoidHom.ext (fun q => internalSemiEx20ActionRelabel h q))

private noncomputable def internalSemiEx20SLToA4 : InternalSemiEx20SL →* InternalSemiA4 :=
  internalSemiA4KleinSplit.toMonoidHom.comp
    (internalSemiEx20FactorMap.comp internalSemiEx20SLAsQuaternionByThree.symm.toMonoidHom)

theorem internalSemiEx20SLToA4_apply (q : InternalSemiEx20Q) (h : InternalSemiEx20H) :
    internalSemiEx20SLToA4 ((q : InternalSemiEx20SL)*(h : InternalSemiEx20SL)) =
      (internalSemiEx20ToVKlein q : InternalSemiA4)*(internalSemiEx20ToCycle h : InternalSemiA4) := by
  change internalSemiEx20SLToA4 (internalSemiEx20SLAsQuaternionByThree ⟨q,h⟩)=_
  change internalSemiA4KleinSplit
    (internalSemiEx20FactorMap (internalSemiEx20SLAsQuaternionByThree.symm
      (internalSemiEx20SLAsQuaternionByThree ⟨q,h⟩))) = _
  rw [MulEquiv.symm_apply_apply]
  rfl

private theorem internalSemiEx20SLToA4_surjective : Function.Surjective internalSemiEx20SLToA4 := by
  intro a
  obtain ⟨v,c,eq⟩ := internalSemiA4Factorises a
  obtain ⟨q,rfl⟩ := internalSemiEx20ToVKleinSurj v
  obtain ⟨h,rfl⟩ := internalSemiEx20ToCycleBij.2 c
  exact ⟨(q : InternalSemiEx20SL)*(h : InternalSemiEx20SL),(internalSemiEx20SLToA4_apply q h).trans eq⟩

private theorem internalSemiEx20KleinKernelOnQ (q : InternalSemiEx20Q) :
    internalSemiEx20ToVKlein q=1 ↔ (q : InternalSemiEx20SL) ∈ InternalSemiEx20Z := by
  rw [internalSemiEx20ZMembership]
  exact (by decide : ∀ q : InternalSemiEx20Q, internalSemiEx20ToVKlein q=1 ↔
    q.val=1 ∨ q.val=internalSemiEx20Minus) q

private theorem internalSemiEx20SLToA4_kernel : internalSemiEx20SLToA4.ker=InternalSemiEx20Z := by
  ext A
  rw [MonoidHom.mem_ker]
  constructor
  · intro h
    obtain ⟨q,c,rfl⟩ := internalSemiNamedComplementSurjective internalSemiEx20HComplement A
    rw [internalSemiEx20SLToA4_apply] at h
    have a : (internalSemiEx20ToVKlein q : InternalSemiA4)=(internalSemiEx20ToCycle c : InternalSemiA4)⁻¹ :=
      eq_inv_of_mul_eq_one_left h
    have inter : (internalSemiEx20ToVKlein q : InternalSemiA4) ∈ InternalSemiA4Klein ⊓ InternalSemiA4CyclePart :=
      ⟨(internalSemiEx20ToVKlein q).property,a ▸ InternalSemiA4CyclePart.inv_mem (internalSemiEx20ToCycle c).property⟩
    rw [internalSemiA4Meet,Subgroup.mem_bot] at inter
    have c0 : (internalSemiEx20ToCycle c : InternalSemiA4)=1 := by rw [inter,one_mul] at h; exact h
    have c1 : c=1 := internalSemiEx20ToCycleBij.1 ((Subtype.ext c0).trans (map_one _).symm)
    rw [c1,Subgroup.coe_one,mul_one]
    exact (internalSemiEx20KleinKernelOnQ q).mp (Subtype.ext inter)
  · intro h
    have qMem : A∈InternalSemiEx20Q := internalSemiEx20ZLeQ h
    have eq := internalSemiEx20SLToA4_apply ⟨A,qMem⟩ 1
    rw [Subgroup.coe_mk,Subgroup.coe_one,mul_one,map_one,Subgroup.coe_one,mul_one] at eq
    exact eq.trans (congrArg Subtype.val ((internalSemiEx20KleinKernelOnQ ⟨A,qMem⟩).mpr h))

private noncomputable def internalSemiEx20ModCentreToA4 : InternalSemiEx20Quotient →* InternalSemiA4 :=
  QuotientGroup.lift InternalSemiEx20Z internalSemiEx20SLToA4 (le_of_eq internalSemiEx20SLToA4_kernel.symm)

noncomputable def internalSemiEx20ModCentreIsoA4 : InternalSemiEx20Quotient ≃* InternalSemiA4 := by
  apply MulEquiv.ofBijective internalSemiEx20ModCentreToA4
  constructor
  · apply (injective_iff_map_eq_one _).mpr
    intro a eq
    obtain ⟨A,rfl⟩ := QuotientGroup.mk'_surjective InternalSemiEx20Z a
    apply (QuotientGroup.eq_one_iff A).mpr
    rw [← internalSemiEx20SLToA4_kernel]
    exact MonoidHom.mem_ker.mpr eq
  · intro a
    obtain ⟨A,eq⟩ := internalSemiEx20SLToA4_surjective a
    exact ⟨QuotientGroup.mk A,eq⟩

theorem internalSemiEx20ModCentreNamedImages :
    internalSemiEx20ModCentreIsoA4 (QuotientGroup.mk internalSemiEx20I)=(internalSemiA4Y 0 : InternalSemiA4) ∧
    internalSemiEx20ModCentreIsoA4 (QuotientGroup.mk internalSemiEx20J)=(internalSemiA4Y 1 : InternalSemiA4) ∧
    internalSemiEx20ModCentreIsoA4 (QuotientGroup.mk internalSemiEx20K)=(internalSemiA4Y 2 : InternalSemiA4) ∧
    internalSemiEx20ModCentreIsoA4 (QuotientGroup.mk internalSemiEx20X)=internalSemiA4C := by
  have translate (A : InternalSemiEx20Q) : internalSemiEx20SLToA4 A = internalSemiEx20ToVKlein A := by
    simpa only [Subgroup.coe_one,mul_one,map_one] using internalSemiEx20SLToA4_apply A 1
  have translateH (A : InternalSemiEx20H) : internalSemiEx20SLToA4 A = internalSemiEx20ToCycle A := by
    simpa only [Subgroup.coe_one,one_mul,map_one] using internalSemiEx20SLToA4_apply 1 A
  exact ⟨(translate ⟨internalSemiEx20I,by decide⟩).trans (by decide),
    (translate ⟨internalSemiEx20J,by decide⟩).trans (by decide),
    (translate ⟨internalSemiEx20K,by decide⟩).trans (by decide),
    (translateH ⟨internalSemiEx20X,mem_zpowers _⟩).trans (by decide)⟩

private theorem internalSemiEx20QuotientHByImage :
    InternalSemiEx20QuotientH = InternalSemiEx20H.map (QuotientGroup.mk' InternalSemiEx20Z) := by
  change (InternalSemiEx20H ⊔ InternalSemiEx20Z).map _ = _
  rw [Subgroup.map_sup]
  have vanishes : InternalSemiEx20Z.map (QuotientGroup.mk' InternalSemiEx20Z)=⊥ := by
    apply le_antisymm ?_ bot_le
    rintro _ ⟨x,hx,rfl⟩
    exact Subgroup.mem_bot.mpr ((QuotientGroup.eq_one_iff x).mpr hx)
  rw [vanishes,sup_bot_eq]

private theorem internalSemiEx20QuotientQMapsToV :
    InternalSemiEx20QuotientQ.map internalSemiEx20ModCentreIsoA4.toMonoidHom=InternalSemiA4Klein := by
  ext A
  constructor
  · rintro ⟨q,⟨x,hx,rfl⟩,rfl⟩
    have eq := internalSemiEx20SLToA4_apply ⟨x,hx⟩ 1
    rw [Subgroup.coe_mk,Subgroup.coe_one,mul_one,map_one,Subgroup.coe_one,mul_one] at eq
    change internalSemiEx20SLToA4 x ∈ InternalSemiA4Klein
    rw [eq]
    exact (internalSemiEx20ToVKlein ⟨x,hx⟩).property
  · intro hA
    obtain ⟨q,eq⟩ := internalSemiEx20ToVKleinSurj ⟨A,hA⟩
    refine ⟨QuotientGroup.mk (q : InternalSemiEx20SL),⟨(q : InternalSemiEx20SL),q.property,rfl⟩,?_⟩
    change internalSemiEx20SLToA4 q=A
    simpa only [Subgroup.coe_one,mul_one,map_one] using
      (internalSemiEx20SLToA4_apply q 1).trans (by rw [eq,Subgroup.coe_mk,map_one,Subgroup.coe_one,mul_one])

private theorem internalSemiEx20QuotientHMapsToC :
    InternalSemiEx20QuotientH.map internalSemiEx20ModCentreIsoA4.toMonoidHom=InternalSemiA4CyclePart := by
  rw [internalSemiEx20QuotientHByImage]
  ext A
  constructor
  · rintro ⟨q,⟨x,hx,rfl⟩,rfl⟩
    have eq := internalSemiEx20SLToA4_apply 1 ⟨x,hx⟩
    rw [Subgroup.coe_mk,Subgroup.coe_one,one_mul,map_one,Subgroup.coe_one,one_mul] at eq
    change internalSemiEx20SLToA4 x ∈ InternalSemiA4CyclePart
    rw [eq]
    exact (internalSemiEx20ToCycle ⟨x,hx⟩).property
  · intro hA
    obtain ⟨q,eq⟩ := internalSemiEx20ToCycleBij.2 ⟨A,hA⟩
    refine ⟨QuotientGroup.mk (q : InternalSemiEx20SL),⟨(q : InternalSemiEx20SL),q.property,rfl⟩,?_⟩
    change internalSemiEx20SLToA4 q=A
    simpa only [Subgroup.coe_one,one_mul] using
      (internalSemiEx20SLToA4_apply 1 q).trans (by rw [eq,Subgroup.coe_mk,map_one,Subgroup.coe_one,one_mul])

noncomputable def internalSemiEx20QModCentreAsKlein : InternalSemiEx20QuotientQ ≃* InternalSemiA4Klein :=
  (internalSemiEx20ModCentreIsoA4.subgroupMap InternalSemiEx20QuotientQ).trans
    (MulEquiv.subgroupCongr internalSemiEx20QuotientQMapsToV)

noncomputable def internalSemiEx20XModCentreAsCycle : InternalSemiEx20QuotientH ≃* InternalSemiA4CyclePart :=
  (internalSemiEx20ModCentreIsoA4.subgroupMap InternalSemiEx20QuotientH).trans
    (MulEquiv.subgroupCongr internalSemiEx20QuotientHMapsToC)

private theorem internalSemiEx20ModCentreActionRelabel (h : InternalSemiEx20QuotientH)
    (q : InternalSemiEx20QuotientQ) :
    internalSemiEx20QModCentreAsKlein (internalConjugationAction InternalSemiEx20QuotientQ InternalSemiEx20QuotientH h q) =
      internalConjugationAction InternalSemiA4Klein InternalSemiA4CyclePart
        (internalSemiEx20XModCentreAsCycle h) (internalSemiEx20QModCentreAsKlein q) := by
  apply Subtype.ext
  change internalSemiEx20ModCentreIsoA4 ((h : InternalSemiEx20Quotient)*(q : InternalSemiEx20Quotient)*
    (h : InternalSemiEx20Quotient)⁻¹) = _
  rw [map_mul,map_mul,map_inv]
  rfl

/-- Use the quotient factorization and relabel its two factors using the named images. -/
noncomputable def internalSemiEx20ModCentreIsoA4ByRelabelling : InternalSemiEx20Quotient ≃* InternalSemiA4 :=
  internalSemiEx20QuotientSplit.symm.trans <|
    (SemidirectProduct.congr
      (φ₁:=internalConjugationAction InternalSemiEx20QuotientQ InternalSemiEx20QuotientH)
      (φ₂:=internalConjugationAction InternalSemiA4Klein InternalSemiA4CyclePart)
      internalSemiEx20QModCentreAsKlein internalSemiEx20XModCentreAsCycle
      (fun h => MulEquiv.ext (fun q => internalSemiEx20ModCentreActionRelabel h q))).trans internalSemiA4KleinSplit

end Exercise20

end

section

section ConjugateComplementsByAveraging

open Subgroup
open scoped BigOperators

variable {G : Type*} [Group G] [Finite G] (N H K : Subgroup G) [N.Normal]

theorem exercise21ComplementsConjugateByAveraging [IsMulCommutative N]
    (nh : internalFactorises N H) (meetH : N ⊓ H=⊥)
    (nk : internalFactorises N K) (meetK : N ⊓ K=⊥)
    (co : (Nat.card N).Coprime (Nat.card H)) :
    ∃ v : N, H.map (MulAut.conj (v : G)).toMonoidHom=K := by
  classical
  let : Fintype H := Fintype.ofFinite H
  let : Fintype N := Fintype.ofFinite N
  let : CommGroup N := { (inferInstance : Group N) with
    mul_comm := (inferInstance : IsMulCommutative N).is_comm.comm }
  let π := internalProjectionByFactorisation N H nh meetH
  let restrict := π.comp K.subtype
  have nzero (n : N) : π n.val=1 :=
    (show n.val ∈ π.ker from
      (internalProjectionByFactorisation_kernel N H nh meetH).symm ▸ n.property)
  have hon (h : H) : π h.val=h := by
    simpa only [Subgroup.coe_one,one_mul] using internalProjectionByFactorisation_apply N H nh meetH 1 h
  have inject : Function.Injective restrict := (MonoidHom.ker_eq_bot_iff restrict).mp (by
    apply bot_unique
    intro k hk
    have kn : k.val ∈ N := (internalProjectionByFactorisation_kernel N H nh meetH) ▸
      (show k.val ∈ π.ker from hk)
    have mem : k.val ∈ N ⊓ K := ⟨kn,k.property⟩
    rw [meetK,mem_bot] at mem
    exact mem_bot.mpr (Subtype.ext mem))
  have onto : Function.Surjective restrict := by
    intro h
    obtain ⟨n,k,hk⟩ := nk h.val
    refine ⟨k,?_⟩
    have eq := congrArg π hk
    rw [map_mul,nzero,one_mul,hon] at eq
    exact eq
  let e : K ≃* H := MulEquiv.ofBijective restrict ⟨inject,onto⟩
  let d (h : H) : N := (internalChosenPair N H nh meetH (e.symm h : G)).1
  have dForm (h : H) : (d h : G)*(h : G)=(e.symm h : G) := by
    let l := internalChosenPair N H nh meetH (e.symm h : G)
    have raw : (l.1 : G)*(l.2 : G)=(e.symm h : G) :=
      (internalChosenPair N H nh meetH).symm_apply_apply _
    have pj := congrArg π raw
    have er : π (e.symm h).val=h := e.apply_symm_apply h
    rw [map_mul,nzero,one_mul,hon,er] at pj
    change (l.1 : G)*(h : G)=_
    rwa [pj] at raw
  let φ := internalConjugationAction N H
  have crossed (h z : H) : d (h*z)=d h*φ h (d z) := by
    apply Subtype.ext
    have re := dForm (h*z)
    rw [map_mul] at re
    change (d (h*z) : G)*((h : G)*(z : G))=(e.symm h : G)*(e.symm z : G) at re
    rw [← dForm h,← dForm z] at re
    apply mul_right_cancel (b := (h : G)*(z : G))
    rw [show (↑(d h*φ h (d z)) : G)=(d h : G)*((h : G)*(d z : G)*(h : G)⁻¹) by rfl]
    calc
      _ = ((d h : G)*(h : G))*((d z : G)*(z : G)) := re
      _ = _ := by group
  let m := Fintype.card H
  let u := ∏ z : H, d z
  have avg (h : H) : d h^m = u*(φ h u)⁻¹ := by
    apply (eq_mul_inv_iff_mul_eq).mpr
    symm
    calc
      u = ∏ z : H, d (h*z) :=
        (Fintype.prod_equiv (Equiv.mulLeft h) (fun z => d (h*z)) d (fun _ => rfl)).symm
      _ = ∏ z : H, d h*φ h (d z) := Finset.prod_congr rfl fun z _ => crossed h z
      _ = d h^m * φ h u := by
        rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,← map_prod]
  have mc : (Nat.card N).Coprime m := by simpa only [m,Nat.card_eq_fintype_card] using co
  let power : N →* N := powMonoidHom m
  have powInject : Function.Injective power := (MonoidHom.ker_eq_bot_iff power).mp (by
    apply bot_unique
    intro x hx
    have div : orderOf x ∣ m := orderOf_dvd_iff_pow_eq_one.mpr hx
    have dd := Nat.dvd_gcd (orderOf_dvd_natCard x) div
    rw [mc.gcd_eq_one] at dd
    exact mem_bot.mpr (orderOf_eq_one_iff.mp (Nat.dvd_one.mp dd)))
  obtain ⟨v,hv⟩ := (Finite.surjective_of_injective powInject) u
  have vw : ∀ h : H, d h=v*(φ h v)⁻¹ := by
    intro h
    apply powInject
    have pp : v^m=u := hv
    change d h^m=(v*(φ h v)⁻¹)^m
    rw [mul_pow,inv_pow,← map_pow,pp,avg]
  have rep (h : H) : (e.symm h : G)=(v : G)*(h : G)*(v : G)⁻¹ := by
    rw [← dForm h,vw]
    change (v : G)*((h : G)*(v : G)*(h : G)⁻¹)⁻¹*(h : G) = _
    group
  refine ⟨v,?_⟩
  ext g
  constructor
  · rintro ⟨h,hh,rfl⟩
    change (v : G)*h*(v : G)⁻¹ ∈ K
    rw [← rep ⟨h,hh⟩]
    exact (e.symm ⟨h,hh⟩).property
  · intro hg
    let k : K := ⟨g,hg⟩
    let h := e k
    refine ⟨h.val,h.property,?_⟩
    have equiv : e.symm h=k := e.symm_apply_apply k
    exact (rep h).symm.trans (congrArg Subtype.val equiv)

end ConjugateComplementsByAveraging

end

end Arche.Lessons.Products.InternalSemidirectProducts
