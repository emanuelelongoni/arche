import Mathlib
import Mathlib.Data.ZMod.QuotientGroup
import Arche.Lessons.Homomorphisms.KernelsAndProjections
import Arche.Lessons.Homomorphisms.Isomorphisms
import Arche.Lessons.Homomorphisms.MapsFromCyclic
import Arche.Lessons.Cosets.NormalSubgroups

namespace Arche.Lessons.Homomorphisms.FirstIsomorphism

open Arche.Lessons.Homomorphisms.KernelsAndProjections
open scoped Pointwise

section Universal

variable {G H : Type*} [Group G] [Group H]

private abbrev ConstantOnCosets (N : Subgroup G) (f : G →* H) :=
    ∀ a b : G, (a : G ⧸ N) = b → f a = f b

-- quotient-universal-property.proof-constant-on-cosets
theorem constantOnCosetsOfKerContainment (N : Subgroup G) (f : G →* H) (h : N ≤ f.ker) :
    ConstantOnCosets N f := by
  intro a b hab
  have hn := QuotientGroup.eq.mp hab
  calc
    f a = f a * f (a⁻¹*b) := by
      have hk : f (a⁻¹*b) = 1 := h hn
      rw [hk,mul_one]
    _ = f (a*(a⁻¹*b)) := (map_mul f a _).symm
    _ = f b := by rw [← mul_assoc,mul_inv_cancel,one_mul]

private def constantCosetValues (N : Subgroup G) (f : G →* H) (h : ConstantOnCosets N f) :
    G ⧸ N → H :=
  Quotient.lift f fun a b eq => h a b (Quotient.sound eq)

theorem kerContainmentFromCosetMap (N : Subgroup G) (f : G →* H) (g : G ⧸ N → H)
    (value : ∀ a : G, g a = f a) : N ≤ f.ker := by
  intro n hn
  change f n = 1
  have cosets : ((1 : G) : G ⧸ N) = n := by
    apply QuotientGroup.eq.mpr
    simpa only [inv_one,one_mul] using hn
  rw [← value n, ← cosets, value 1, map_one]

theorem quotientFactorizationConditions (N : Subgroup G) (f : G →* H) :
    (N ≤ f.ker → ConstantOnCosets N f) ∧
    (ConstantOnCosets N f → ∃ g : G ⧸ N → H, ∀ a : G, g a = f a) ∧
    ((∃ g : G ⧸ N → H, ∀ a : G, g a = f a) → N ≤ f.ker) :=
  ⟨constantOnCosetsOfKerContainment N f, fun h => ⟨constantCosetValues N f h,fun _ => rfl⟩,
    fun ⟨g,value⟩ => kerContainmentFromCosetMap N f g value⟩

theorem cosetMapUnique (N : Subgroup G) (f : G →* H) (g₁ g₂ : G ⧸ N → H)
    (value₁ : ∀ a : G, g₁ a = f a) (value₂ : ∀ a : G, g₂ a = f a) : g₁ = g₂ := by
  funext x
  exact Quotient.inductionOn x (fun a => (value₁ a).trans (value₂ a).symm)

def cosetMapAsHom (N : Subgroup G) [N.Normal] (f : G →* H) (g : G ⧸ N → H)
    (value : ∀ a : G, g a = f a) : G ⧸ N →* H where
  toFun := g
  map_one' := (value 1).trans (map_one f)
  map_mul' x y := Quotient.inductionOn₂ x y fun a b => by
    change g (↑(a*b) : G ⧸ N) = g a * g b
    rw [value, value, value, map_mul]

def universalInduced (N : Subgroup G) [N.Normal] (f : G →* H) (h : N ≤ f.ker) :
    G ⧸ N →* H :=
  cosetMapAsHom N f (constantCosetValues N f (constantOnCosetsOfKerContainment N f h))
    (fun _ => rfl)

theorem universalInduced_apply (N : Subgroup G) [N.Normal] (f : G →* H) (h : N ≤ f.ker) (x : G) :
    universalInduced N f h x = f x := rfl

theorem universalInducedRange (N : Subgroup G) [N.Normal] (f : G →* H) (h : N ≤ f.ker) :
    (universalInduced N f h).range = f.range := by
  ext y
  constructor
  · rintro ⟨x,e⟩
    obtain ⟨a,rfl⟩ := canonicalProjection_surjective N x
    exact ⟨a,e⟩
  · rintro ⟨a,rfl⟩
    exact ⟨(a : G ⧸ N),rfl⟩

theorem universalInducedKernel (N : Subgroup G) [N.Normal] (f : G →* H) (h : N ≤ f.ker) :
    (universalInduced N f h).ker = f.ker.map (canonicalProjection N) := by
  ext y
  obtain ⟨a,rfl⟩ := canonicalProjection_surjective N y
  constructor
  · exact fun hz => ⟨a,hz,rfl⟩
  · rintro ⟨b,hb,eq⟩
    have same := congrArg (universalInduced N f h) eq
    exact same.symm.trans hb

theorem universalCosetsInsideKernel (N : Subgroup G) [N.Normal] (f : G →* H)
    (h : N ≤ f.ker) (x : G) :
    (x : G ⧸ N) ∈ (universalInduced N f h).ker ↔ x • (N : Set G) ⊆ f.ker := by
  constructor
  · rintro hx _ ⟨n,hn,rfl⟩
    exact f.ker.mul_mem hx (h hn)
  · intro hx
    exact hx ⟨1,N.one_mem,mul_one _⟩

theorem universalInducedInjectiveIff (N : Subgroup G) [N.Normal] (f : G →* H)
    (h : N ≤ f.ker) : Function.Injective (universalInduced N f h) ↔ N = f.ker := by
  constructor
  · intro inj
    refine le_antisymm h ?_
    intro k hk
    have same : ((1 : G) : G ⧸ N) = k := inj (by
      change f 1 = f k
      rw [map_one]
      exact hk.symm)
    have mem := QuotientGroup.eq.mp same
    simpa only [inv_one,one_mul] using mem
  · intro e a b
    exact Quotient.inductionOn₂ a b (fun x y heq => by
      apply QuotientGroup.eq.mpr
      rw [e]
      change f (x⁻¹*y) = 1
      change f x = f y at heq
      rw [map_mul,map_inv,heq,inv_mul_cancel])

def quotientHomEquiv (N : Subgroup G) [N.Normal] :
    (G ⧸ N →* H) ≃ {f : G →* H // N ≤ f.ker} where
  toFun g := ⟨g.comp (canonicalProjection N), fun x hx => by
    have hh : canonicalProjection N x = 1 := by
      change x ∈ (canonicalProjection N).ker
      rw [canonicalProjection_kernel]
      exact hx
    change g (canonicalProjection N x) = 1
    rw [hh,map_one]⟩
  invFun x := universalInduced N x.val x.property
  left_inv g := by
    apply MonoidHom.ext
    intro x
    exact Quotient.inductionOn x (fun _ => rfl)
  right_inv x := Subtype.ext (MonoidHom.ext (fun _ => rfl))

-- first-isomorphism.proof-check-the-induced-map
theorem equalValueIffEqualKernelCoset (f : G →* H) (a b : G) :
    f a = f b ↔ (a : G ⧸ f.ker) = b := by
  rw [QuotientGroup.eq]
  change f a = f b ↔ f (a⁻¹*b) = 1
  rw [map_mul,map_inv]
  exact ⟨fun h => by rw [h,inv_mul_cancel],fun h => (inv_mul_eq_one.mp h)⟩

private def explicitInduced (f : G →* H) : G ⧸ f.ker →* f.range := by
  let value := fun a : G => (⟨f a,⟨a,rfl⟩⟩ : f.range)
  let descend : G ⧸ f.ker → f.range :=
    Quotient.lift value (fun a b eq =>
      Subtype.ext ((equalValueIffEqualKernelCoset f a b).mpr (Quotient.sound eq)))
  exact { toFun := descend
          map_one' := Subtype.ext (map_one f)
          map_mul' := fun a b => Quotient.inductionOn₂ a b
            (fun x y => Subtype.ext (map_mul f x y)) }

noncomputable def firstIsoByChecking (f : G →* H) : G ⧸ f.ker ≃* f.range :=
  MulEquiv.ofBijective (explicitInduced f) ⟨fun a b => Quotient.inductionOn₂ a b
    (fun x y eq => (equalValueIffEqualKernelCoset f x y).mp (congrArg Subtype.val eq)),
    fun ⟨_,⟨a,e⟩⟩ => ⟨a,Subtype.ext e⟩⟩

theorem firstIsoByChecking_apply (f : G →* H) (a : G) :
    (firstIsoByChecking f (a : G ⧸ f.ker) : H) = f a := rfl

noncomputable def firstIsoOntoTarget (f : G →* H) (surj : Function.Surjective f) :
    G ⧸ f.ker ≃* H :=
  MulEquiv.ofBijective (f.range.subtype.comp (firstIsoByChecking f).toMonoidHom) ⟨
    Subtype.val_injective.comp (firstIsoByChecking f).injective,
    fun y => by obtain ⟨a,rfl⟩ := surj y; exact ⟨a,rfl⟩⟩

theorem firstIsoFactorization (f : G →* H) :
    f.range.subtype.comp ((firstIsoByChecking f).toMonoidHom.comp (canonicalProjection f.ker)) = f :=
  MonoidHom.ext (fun _ => rfl)

theorem firstIsoEmbedding (f : G →* H) :
    Function.Injective (f.range.subtype.comp (firstIsoByChecking f).toMonoidHom) :=
  Subtype.val_injective.comp (firstIsoByChecking f).injective

theorem quotientIffHomomorphicImage {Q : Type*} [Group Q] :
    (∃ (f : G →* Q), Function.Surjective f) ↔
      ∃ (N : Subgroup G) (_ : N.Normal), Nonempty (G ⧸ N ≃* Q) := by
  constructor
  · rintro ⟨f,hf⟩
    exact ⟨f.ker,kernelNormalByConjugation f,⟨firstIsoOntoTarget f hf⟩⟩
  · rintro ⟨N,hn,⟨e⟩⟩
    let := hn
    exact ⟨e.toMonoidHom.comp (canonicalProjection N),e.surjective.comp (canonicalProjection_surjective N)⟩

-- first-isomorphism.proof-universal-property
noncomputable def firstIsoByUniversalProperty (f : G →* H) : G ⧸ f.ker ≃* f.range := by
  let g := universalInduced f.ker f le_rfl
  have rg : g.range = f.range := universalInducedRange f.ker f le_rfl
  have injective := (universalInducedInjectiveIff f.ker f le_rfl).mpr rfl
  let into : G ⧸ f.ker →* f.range := g.codRestrict f.range fun x => rg ▸ ⟨x,rfl⟩
  refine MulEquiv.ofBijective into ⟨fun _ _ h => injective (congrArg Subtype.val h),?_⟩
  intro ⟨y,hy⟩
  rw [← rg] at hy
  obtain ⟨x,hx⟩ := hy
  exact ⟨x,Subtype.ext hx⟩

theorem firstIsoByUniversalProperty_apply (f : G →* H) (a : G) :
    (firstIsoByUniversalProperty f (a : G ⧸ f.ker) : H) = f a := rfl

end Universal

section

open Arche.Lessons.Homomorphisms.KernelsAndProjections
open scoped Pointwise

section Transport

universe u v
variable {G : Type u} {H : Type v} [Group G] [Group H]

private def fibreSet (f : G →* H) (x : f.range) : Set G := {a | f a = (x : H)}

private theorem fibreNonempty (f : G →* H) (x : f.range) : (fibreSet f x).Nonempty :=
  x.property

private theorem fibresDisjoint (f : G →* H) {x y : f.range} (hne : x ≠ y) :
    Disjoint (fibreSet f x) (fibreSet f y) := by
  apply Set.disjoint_left.mpr
  intro a ha hb
  exact hne (Subtype.ext (ha.symm.trans hb))

private abbrev FibreFamily (f : G →* H) := Set.range (fibreSet f)

private noncomputable def imageEquivFibreFamily (f : G →* H) : f.range ≃ FibreFamily f :=
  Equiv.ofBijective (fun x => ⟨fibreSet f x,x,rfl⟩) (by
    constructor
    · intro x y heq
      have same : fibreSet f x = fibreSet f y := congrArg Subtype.val heq
      obtain ⟨a,ha⟩ := fibreNonempty f x
      by_contra hn
      exact Set.disjoint_left.mp (fibresDisjoint f hn) ha (same ▸ ha)
    · rintro ⟨_,x,rfl⟩
      exact ⟨x,rfl⟩)

-- first-isomorphism.proof-transport-from-the-image
theorem productOfFibresIsProductFibre (f : G →* H) (x y : f.range) :
    fibreSet f x * fibreSet f y = fibreSet f (x*y) := by
  ext c
  constructor
  · rintro ⟨a,ha,b,hb,rfl⟩
    change f a = x.val at ha
    change f b = y.val at hb
    change f (a*b) = x.val * y.val
    rw [map_mul,ha,hb]
  · intro hc
    obtain ⟨a,ha⟩ := fibreNonempty f x
    change f a = x.val at ha
    change f c = x.val*y.val at hc
    have hb : (a⁻¹*c) ∈ fibreSet f y := by
      change f (a⁻¹*c) = y.val
      rw [map_mul,map_inv,ha,hc,← mul_assoc,inv_mul_cancel,one_mul]
    exact ⟨a,ha,a⁻¹*c,hb, by change a*(a⁻¹*c) = c; rw [← mul_assoc,mul_inv_cancel,one_mul]⟩

private noncomputable instance fibreFamilyGroup (f : G →* H) : Group (FibreFamily f) :=
  (imageEquivFibreFamily f).symm.group

private noncomputable def fibreFamilyIso (f : G →* H) : FibreFamily f ≃* f.range := by
  let e := imageEquivFibreFamily f
  refine { toEquiv := e.symm, map_mul' := ?_ }
  intro x y
  change e.symm (e (e.symm x * e.symm y)) = e.symm x * e.symm y
  exact e.symm_apply_apply _

theorem fibreFamilyMultiplication (f : G →* H) (A B : FibreFamily f) :
    (↑(A*B) : Set G) = (A : Set G) * (B : Set G) := by
  let e := imageEquivFibreFamily f
  change fibreSet f (e.symm A * e.symm B) = (A : Set G) * (B : Set G)
  have he (X : FibreFamily f) : fibreSet f (e.symm X) = X.val :=
    congrArg Subtype.val (e.apply_symm_apply X)
  rw [← productOfFibresIsProductFibre, he, he]

private theorem fibreIsKernelCosetLeft (f : G →* H) (a : G) :
    fibreSet f (f.rangeRestrict a) = a • (f.ker : Set G) :=
  Set.ext (fun x => kernelFibreByLeftCancellation f a x)

private theorem fibreIsKernelCosetRight (f : G →* H) (a : G) :
    fibreSet f (f.rangeRestrict a) = MulOpposite.op a • (f.ker : Set G) :=
  Set.ext (fun x => kernelFibreByRightCancellation f a x)

theorem kernelNormalFromFibreFamily (f : G →* H) : f.ker.Normal := by
  apply (Arche.Lessons.Cosets.NormalSubgroups.normalityByCycleOfImplications f.ker).2.1.mpr
  intro a
  exact (fibreIsKernelCosetLeft f a).symm.trans (fibreIsKernelCosetRight f a)

private noncomputable def quotientIsFibreFamily (f : G →* H) : G ⧸ f.ker ≃* FibreFamily f := by
  let e := imageEquivFibreFamily f
  let init : G → FibreFamily f := fun a => e (f.rangeRestrict a)
  have sameValues {a b : G} : (a : G ⧸ f.ker) = b ↔ init a = init b := by
    rw [QuotientGroup.eq]
    change f (a⁻¹ * b) = 1 ↔ e (f.rangeRestrict a) = e (f.rangeRestrict b)
    rw [map_mul,map_inv]
    exact ⟨fun h => congrArg e (Subtype.ext (inv_mul_eq_one.mp h)),
      fun h => by
        have eq : f a = f b := congrArg Subtype.val (e.injective h)
        rw [eq,inv_mul_cancel]⟩
  let down : G ⧸ f.ker → FibreFamily f := Quotient.lift init fun _ _ h =>
    sameValues.mp (Quotient.sound h)
  let downHom : G ⧸ f.ker →* FibreFamily f :=
    { toFun := down
      map_one' := by
        apply Subtype.ext
        change fibreSet f (f.rangeRestrict 1) = fibreSet f (1 : f.range)
        rw [map_one]
      map_mul' := fun a b => Quotient.inductionOn₂ a b (fun x y => by
        apply Subtype.ext
        change fibreSet f (f.rangeRestrict (x*y)) = (init x * init y).val
        rw [fibreFamilyMultiplication, map_mul, ← productOfFibresIsProductFibre]
        rfl) }
  refine MulEquiv.ofBijective downHom ⟨?_,?_⟩
  · intro a b
    exact Quotient.inductionOn₂ a b (fun _ _ h => sameValues.mpr h)
  · intro A
    obtain ⟨y,rfl⟩ := e.surjective A
    obtain ⟨x,hx⟩ := y.property
    exact ⟨x,congrArg e (Subtype.ext hx)⟩

noncomputable def firstIsoByTransport (f : G →* H) : G ⧸ f.ker ≃* f.range :=
  (quotientIsFibreFamily f).trans (fibreFamilyIso f)

theorem firstIsoByTransport_apply (f : G →* H) (a : G) :
    (firstIsoByTransport f (a : G ⧸ f.ker) : H) = f a := by
  change Subtype.val ((imageEquivFibreFamily f).symm (imageEquivFibreFamily f (f.rangeRestrict a))) = f a
  rw [Equiv.symm_apply_apply]
  rfl

-- order-of-image.proof-lagrange-in-the-quotient
theorem imageCardinalIsKernelCosetCardinal (f : G →* H) :
    Cardinal.lift.{v} (Cardinal.mk (G ⧸ f.ker)) = Cardinal.lift.{u} (Cardinal.mk f.range) :=
  Cardinal.lift_mk_eq'.mpr ⟨(firstIsoByChecking f).toEquiv⟩

theorem imageNatCardIsKernelIndex (f : G →* H) : Nat.card f.range = f.ker.index :=
  (Nat.card_congr (firstIsoByChecking f).toEquiv).symm

theorem orderOfImageByLagrange (f : G →* H) : Nat.card G = Nat.card f.range * Nat.card f.ker := by
  rw [imageNatCardIsKernelIndex]
  exact f.ker.index_mul_card.symm

theorem imageOrderDividesSource (f : G →* H) : Nat.card f.range ∣ Nat.card G :=
  ⟨Nat.card f.ker,orderOfImageByLagrange f⟩

theorem imageOrderDividesTarget (f : G →* H) : Nat.card f.range ∣ Nat.card H :=
  f.range.card_subgroup_dvd_card

theorem coprimeOrdersForceTrivial (f : G →* H) [Finite H]
    (h : (Nat.card G).Coprime (Nat.card H)) (a : G) : f a = 1 := by
  have divBoth := Nat.dvd_gcd (imageOrderDividesSource f) (imageOrderDividesTarget f)
  rw [h.gcd_eq_one] at divBoth
  have card : Nat.card f.range = 1 := Nat.dvd_one.mp divBoth
  have bot := Subgroup.eq_bot_of_card_eq f.range card
  have mem : f a ∈ f.range := ⟨a,rfl⟩
  rw [bot] at mem
  exact Subgroup.mem_bot.mp mem

-- order-of-image.proof-count-the-fibres
def partitionIntoFibres (f : G →* H) : G ≃ (Σ x : f.range, fibreSet f x) where
  toFun a := ⟨f.rangeRestrict a,⟨a,rfl⟩⟩
  invFun x := x.2.val
  left_inv _ := rfl
  right_inv := by
    rintro ⟨x,a,ha⟩
    have same : f.rangeRestrict a = x := Subtype.ext ha
    cases same
    rfl

private theorem fibreEquivKernel (f : G →* H) (x : f.range) :
    Nonempty (f.ker ≃ fibreSet f x) := by
  obtain ⟨a,ha⟩ := fibreNonempty f x
  have hx : f a = x.val := ha
  have fibreEq : fibreSet f x = a • (f.ker : Set G) := by
    rw [← fibreIsKernelCosetLeft f a]
    exact congrArg (fibreSet f) (Subtype.ext hx.symm)
  rw [fibreEq]
  exact ⟨(Subgroup.leftCosetEquivSubgroup (s := f.ker) a).symm⟩

theorem orderOfImageByFibreCount (f : G →* H) [Finite G] :
    Nat.card G = Nat.card f.range * Nat.card f.ker := by
  classical
  let : Finite f.range := Finite.of_surjective f.rangeRestrict f.rangeRestrict_surjective
  let : Fintype G := Fintype.ofFinite G
  let : Fintype f.range := Fintype.ofFinite f.range
  let : Fintype f.ker := Fintype.ofFinite f.ker
  let (x : f.range) : Fintype (fibreSet f x) := Fintype.ofFinite (fibreSet f x)
  rw [Nat.card_congr (partitionIntoFibres f)]
  simp only [Nat.card_eq_fintype_card, Fintype.card_sigma]
  have count (x : f.range) : Fintype.card (fibreSet f x) = Fintype.card f.ker :=
    Fintype.card_congr (fibreEquivKernel f x).some.symm
  simp only [count, Finset.sum_const, Finset.card_univ, smul_eq_mul]

end Transport

end

section

open Arche.Lessons.Homomorphisms.KernelsAndProjections

section Product

variable {G H : Type*} [Group G] [Group H]

private def productProjection (N : Subgroup G) (M : Subgroup H) [N.Normal] [M.Normal] :
    G × H →* (G ⧸ N) × (H ⧸ M) where
  toFun p := (p.1,p.2)
  map_one' := rfl
  map_mul' _ _ := rfl

private theorem productProjectionSurj (N : Subgroup G) (M : Subgroup H) [N.Normal] [M.Normal] :
    Function.Surjective (productProjection N M) := by
  rintro ⟨x,y⟩
  obtain ⟨a,rfl⟩ := canonicalProjection_surjective N x
  obtain ⟨b,rfl⟩ := canonicalProjection_surjective M y
  exact ⟨(a,b),rfl⟩

private theorem productProjectionKernel (N : Subgroup G) (M : Subgroup H) [N.Normal] [M.Normal] :
    (productProjection N M).ker = N.prod M := by
  ext p
  change ((canonicalProjection N) p.1,(canonicalProjection M) p.2) = (1,1) ↔ p.1 ∈ N ∧ p.2 ∈ M
  rw [Prod.mk.injEq]
  change p.1 ∈ (canonicalProjection N).ker ∧ p.2 ∈ (canonicalProjection M).ker ↔ _
  rw [canonicalProjection_kernel,canonicalProjection_kernel]

-- quotient-of-product.proof-surjection-onto-the-product
theorem productNormalAsKernel (N : Subgroup G) (M : Subgroup H) [N.Normal] [M.Normal] :
    (N.prod M).Normal := by
  rw [← productProjectionKernel]
  exact kernelNormalByConjugation (productProjection N M)

noncomputable def quotientProductByFirstIso (N : Subgroup G) (M : Subgroup H) [N.Normal] [M.Normal] :
    (G × H) ⧸ (N.prod M) ≃* (G ⧸ N) × (H ⧸ M) :=
  (QuotientGroup.quotientMulEquivOfEq (productProjectionKernel N M).symm).trans
    (firstIsoOntoTarget (productProjection N M) (productProjectionSurj N M))

theorem quotientProductByFirstIso_apply (N : Subgroup G) (M : Subgroup H) [N.Normal] [M.Normal]
    (p : G × H) : quotientProductByFirstIso N M p = ((p.1 : G ⧸ N),(p.2 : H ⧸ M)) := by
  unfold quotientProductByFirstIso
  rw [MulEquiv.trans_apply, QuotientGroup.quotientMulEquivOfEq_mk]
  rfl

-- quotient-of-product.proof-map-on-cosets
theorem productNormalByCoordinateConjugation (N : Subgroup G) (M : Subgroup H) [N.Normal] [M.Normal] :
    (N.prod M).Normal := by
  constructor
  intro p hp a
  exact ⟨(inferInstance : N.Normal).conj_mem _ hp.1 a.1,
    (inferInstance : M.Normal).conj_mem _ hp.2 a.2⟩

private theorem productCosetEqualityInCoordinates (N : Subgroup G) (M : Subgroup H)
    (a b : G × H) :
    (a : (G × H) ⧸ (N.prod M)) = b ↔ ((a.1 : G ⧸ N),(a.2 : H ⧸ M)) = ((b.1 : G ⧸ N),(b.2 : H ⧸ M)) := by
  rw [QuotientGroup.eq, Prod.mk.injEq, QuotientGroup.eq, QuotientGroup.eq]
  rfl

noncomputable def quotientProductByCoordinates (N : Subgroup G) (M : Subgroup H)
    [N.Normal] [M.Normal] : (G × H) ⧸ (N.prod M) ≃* (G ⧸ N) × (H ⧸ M) := by
  let map : ((G × H) ⧸ (N.prod M)) → (G ⧸ N) × (H ⧸ M) :=
    Quotient.lift (fun p : G × H => (p.1,p.2)) (fun a b eq =>
      (productCosetEqualityInCoordinates N M a b).mp (Quotient.sound eq))
  let hom : ((G × H) ⧸ (N.prod M)) →* (G ⧸ N) × (H ⧸ M) :=
    { toFun := map
      map_one' := rfl
      map_mul' := fun a b => Quotient.inductionOn₂ a b (fun _ _ => rfl) }
  exact MulEquiv.ofBijective hom ⟨fun a b => Quotient.inductionOn₂ a b (fun x y eq =>
    (productCosetEqualityInCoordinates N M x y).mpr eq), by
    rintro ⟨x,y⟩
    exact Quotient.inductionOn₂ x y (fun a b => ⟨(a,b),rfl⟩)⟩

theorem quotientProductByCoordinates_apply (N : Subgroup G) (M : Subgroup H)
    [N.Normal] [M.Normal] (p : G × H) :
    quotientProductByCoordinates N M p = ((p.1 : G ⧸ N),(p.2 : H ⧸ M)) := rfl

end Product

section Cyclic

variable {G H : Type*} [Group G] [Group H]

private def integerPowers (a : G) : Multiplicative ℤ →* G where
  toFun k := a ^ Multiplicative.toAdd k
  map_one' := zpow_zero a
  map_mul' k l := zpow_add a k.toAdd l.toAdd

theorem integerPowersKernelByDivisibility (a : G) (k : ℤ) :
    Multiplicative.ofAdd k ∈ (integerPowers a).ker ↔ (orderOf a : ℤ) ∣ k :=
  orderOf_dvd_iff_zpow_eq_one.symm

theorem integerPowersKernelIsMultiples (a : G) :
    (integerPowers a).ker = (AddSubgroup.zmultiples (orderOf a : ℤ)).toSubgroup := by
  ext k
  rw [Multiplicative.mem_toSubgroup, AddSubgroup.mem_zmultiples_iff]
  change Multiplicative.ofAdd k.toAdd ∈ (integerPowers a).ker ↔ _
  rw [integerPowersKernelByDivisibility]
  constructor
  · rintro ⟨m,hm⟩
    refine ⟨m,?_⟩
    rw [zsmul_eq_mul]
    exact (mul_comm m (orderOf a : ℤ)).trans hm.symm
  · rintro ⟨m,hm⟩
    rw [zsmul_eq_mul] at hm
    exact ⟨m,hm.symm.trans (mul_comm m (orderOf a : ℤ))⟩

private def integerToCyclicSubgroup (a : G) : Multiplicative ℤ →* Subgroup.zpowers a :=
  (integerPowers a).codRestrict (Subgroup.zpowers a) (fun k => Subgroup.mem_zpowers_iff.mpr ⟨k.toAdd,rfl⟩)

private theorem integerToCyclicSubgroupSurj (a : G) :
    Function.Surjective (integerToCyclicSubgroup a) := by
  intro x
  obtain ⟨k,hk⟩ := Subgroup.mem_zpowers_iff.mp x.property
  exact ⟨Multiplicative.ofAdd k,Subtype.ext hk⟩

private theorem integerToCyclicSubgroupKernel (a : G) :
    (integerToCyclicSubgroup a).ker = (integerPowers a).ker := by
  ext k
  exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩

noncomputable def integerQuotientIsCyclicSubgroup (a : G) :
    Multiplicative ℤ ⧸ (integerPowers a).ker ≃* Subgroup.zpowers a :=
  (QuotientGroup.quotientMulEquivOfEq (integerToCyclicSubgroupKernel a).symm).trans
    (firstIsoOntoTarget (integerToCyclicSubgroup a) (integerToCyclicSubgroupSurj a))

theorem integerQuotientIsCyclicSubgroup_apply (a : G) (k : ℤ) :
    (integerQuotientIsCyclicSubgroup a ((Multiplicative.ofAdd k : Multiplicative ℤ) : Multiplicative ℤ ⧸ (integerPowers a).ker) : G) = a ^ k := by
  unfold integerQuotientIsCyclicSubgroup
  rw [MulEquiv.trans_apply, QuotientGroup.quotientMulEquivOfEq_mk]
  rfl

-- homs-from-cyclic.proof-factor-through-z-mod-n
private theorem integerPowersContainment (a : G) (h : H)
    (compatible : orderOf a = 0 ∨ h ^ orderOf a = 1) :
    (integerPowers a).ker ≤ (integerPowers h).ker := by
  intro k hk
  have multiple := (integerPowersKernelByDivisibility a k.toAdd).mp hk
  change h ^ k.toAdd = 1
  rcases compatible with ha | hh
  · rw [ha,Nat.cast_zero,zero_dvd_iff] at multiple
    rw [multiple,zpow_zero]
  · obtain ⟨q,hq⟩ := multiple
    rw [hq,zpow_mul,zpow_natCast,hh,one_zpow]

noncomputable def cyclicHomByFactoring (a : G) (h : H)
    (compatible : orderOf a = 0 ∨ h ^ orderOf a = 1) : Subgroup.zpowers a →* H :=
  (universalInduced (integerPowers a).ker (integerPowers h)
    (integerPowersContainment a h compatible)).comp (integerQuotientIsCyclicSubgroup a).symm.toMonoidHom

theorem cyclicHomByFactoring_apply (a : G) (h : H)
    (compatible : orderOf a = 0 ∨ h ^ orderOf a = 1) (k : ℤ) :
    cyclicHomByFactoring a h compatible ⟨a^k,Subgroup.mem_zpowers_iff.mpr ⟨k,rfl⟩⟩ = h^k := by
  have e : integerQuotientIsCyclicSubgroup a ((Multiplicative.ofAdd k : Multiplicative ℤ) : Multiplicative ℤ ⧸ (integerPowers a).ker) =
      ⟨a^k,Subgroup.mem_zpowers_iff.mpr ⟨k,rfl⟩⟩ :=
    Subtype.ext (integerQuotientIsCyclicSubgroup_apply a k)
  change universalInduced (integerPowers a).ker (integerPowers h)
    (integerPowersContainment a h compatible)
    ((integerQuotientIsCyclicSubgroup a).symm ⟨a^k,_⟩) = h^k
  rw [← e,(integerQuotientIsCyclicSubgroup a).symm_apply_apply]
  rfl

private def cyclicGenerator (a : G) : Subgroup.zpowers a :=
  ⟨a,Subgroup.mem_zpowers a⟩

theorem cyclicHomExistenceByFactoring (a : G) (h : H) :
    (∃! f : Subgroup.zpowers a →* H, f (cyclicGenerator a) = h) ↔
      (orderOf a = 0 ∨ h ^ orderOf a = 1) := by
  constructor
  · rintro ⟨f,hf,_⟩
    right
    have aPower : (cyclicGenerator a)^orderOf a = 1 := Subtype.ext (pow_orderOf_eq_one a)
    rw [← hf, ← map_pow, aPower, map_one]
  · intro compatible
    have value : cyclicHomByFactoring a h compatible (cyclicGenerator a) = h := by
      have e := cyclicHomByFactoring_apply a h compatible 1
      have same : (⟨a^(1 : ℤ),Subgroup.mem_zpowers_iff.mpr ⟨1,rfl⟩⟩ : Subgroup.zpowers a) =
          cyclicGenerator a := Subtype.ext (zpow_one a)
      exact (congrArg (cyclicHomByFactoring a h compatible) same).symm.trans (e.trans (zpow_one h))
    refine ⟨cyclicHomByFactoring a h compatible,value,?_⟩
    intro f hf
    apply MonoidHom.ext
    intro x
    obtain ⟨k,hk⟩ := Subgroup.mem_zpowers_iff.mp x.property
    have e : (cyclicGenerator a)^k = x := Subtype.ext hk
    rw [← e,map_zpow,map_zpow,hf,value]

end Cyclic
section SimpleFiniteGroups

universe u
variable {G : Type u} [Group G] [Finite G] [Nontrivial G]

theorem finiteSimpleIfNoProperNontrivialImages
    (h : ∀ (T : Type u) [Group T] (f : G →* T), Function.Surjective f →
      Nonempty (T ≃* G) ∨ Nat.card T = 1) : IsSimpleGroup G := by
  refine ⟨?_⟩
  intro N hn
  let := hn
  rcases h (G ⧸ N) (canonicalProjection N) (canonicalProjection_surjective N) with hasEquiv | one
  · obtain ⟨e⟩ := hasEquiv
    left
    have size : N.index = Nat.card G := Nat.card_congr e.toEquiv
    have prod := N.index_mul_card
    rw [size] at prod
    apply Subgroup.eq_bot_of_card_eq
    have multiplied : Nat.card G * Nat.card N = Nat.card G * 1 := by rw [mul_one]; exact prod
    exact Nat.eq_of_mul_eq_mul_left Nat.card_pos multiplied
  · exact Or.inr (Subgroup.index_eq_one.mp one)

end SimpleFiniteGroups

end

section

open Arche.Lessons.Homomorphisms.KernelsAndProjections

section ProductFamily

variable {I : Type*} {G : I → Type*} [∀ i, Group (G i)]
  (N : ∀ i, Subgroup (G i)) [∀ i, (N i).Normal]

private def familyCosetProjection : (∀ i, G i) →* (∀ i, G i ⧸ N i) where
  toFun x i := QuotientGroup.mk (x i)
  map_one' := rfl
  map_mul' _ _ := rfl

private theorem familyCosetProjectionSurjective : Function.Surjective (familyCosetProjection N) := by
  intro y
  choose x hx using (fun i => canonicalProjection_surjective (N i) (y i))
  exact ⟨x, funext hx⟩

private theorem familyCosetProjectionKernel :
    (familyCosetProjection N).ker = Subgroup.pi Set.univ N := by
  ext x
  change familyCosetProjection N x = 1 ↔ ∀ i, i ∈ (Set.univ : Set I) → x i ∈ N i
  constructor
  · intro hx i _
    have hi : x i ∈ (canonicalProjection (N i)).ker := congrFun hx i
    rwa [canonicalProjection_kernel] at hi
  · intro hx
    funext i
    have hi := hx i (Set.mem_univ _)
    have h : (canonicalProjection (N i)).ker = N i := canonicalProjection_kernel (N i)
    rw [← h] at hi
    exact hi

theorem normalProductFamilyByKernel : (Subgroup.pi Set.univ N).Normal := by
  rw [← familyCosetProjectionKernel]
  exact kernelNormalByConjugation (familyCosetProjection N)

theorem normalProductFamilyByConjugation : (Subgroup.pi Set.univ N).Normal := by
  constructor
  intro x hx a i hi
  exact (inferInstance : (N i).Normal).conj_mem (x i) (hx i hi) (a i)

noncomputable def quotientProductFamilyByFirstIso :
    let _ := normalProductFamilyByKernel N
    (∀ i, G i) ⧸ (Subgroup.pi Set.univ N) ≃* (∀ i, G i ⧸ N i) := by
  intro normal
  exact (QuotientGroup.quotientMulEquivOfEq (familyCosetProjectionKernel N).symm).trans
    (firstIsoOntoTarget (familyCosetProjection N) (familyCosetProjectionSurjective N))

omit [∀ i, (N i).Normal] in
private theorem familyCosetEqCoordinatewise (x y : ∀ i, G i) :
    (x : (∀ i, G i) ⧸ (Subgroup.pi Set.univ N)) = y ↔
      (∀ i, (x i : G i ⧸ N i) = y i) := by
  rw [QuotientGroup.eq]
  exact ⟨fun h i => QuotientGroup.eq.mpr (h i (Set.mem_univ i)),
    fun h i _ => QuotientGroup.eq.mp (h i)⟩

noncomputable def quotientProductFamilyByCoordinates :
    let _ := normalProductFamilyByConjugation N
    (∀ i, G i) ⧸ (Subgroup.pi Set.univ N) ≃* (∀ i, G i ⧸ N i) := by
  intro normal
  let down : ((∀ i, G i) ⧸ (Subgroup.pi Set.univ N)) → (∀ i, G i ⧸ N i) :=
    Quotient.lift (familyCosetProjection N) (fun _ _ h =>
      funext ((familyCosetEqCoordinatewise N _ _).mp (Quotient.sound h)))
  let hom : ((∀ i, G i) ⧸ (Subgroup.pi Set.univ N)) →* (∀ i, G i ⧸ N i) :=
    { toFun := down
      map_one' := rfl
      map_mul' := fun x y => Quotient.inductionOn₂ x y (fun _ _ => rfl) }
  refine MulEquiv.ofBijective hom ⟨fun a b => Quotient.inductionOn₂ a b
    (fun x y eq => (familyCosetEqCoordinatewise N x y).mpr (congrFun eq)),?_⟩
  intro y
  obtain ⟨x,hx⟩ := familyCosetProjectionSurjective N y
  exact ⟨x,hx⟩

end ProductFamily

end

section

section DeterminantExamples

open Matrix

private abbrev FIRealGL (n : ℕ) := Matrix.GeneralLinearGroup (Fin n) ℝ
private abbrev FIMatrix2 := Matrix (Fin 2) (Fin 2) ℝ
private def fiDet (n : ℕ) : FIRealGL n →* ℝˣ := Matrix.GeneralLinearGroup.det

private theorem fiDetOnto (n : ℕ) (hn : 0 < n) : Function.Surjective (fiDet n) := by
  intro t
  let i : Fin n := ⟨0, hn⟩
  let A : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (fun j => if j = i then t.val else 1)
  have D : A.det = t.val := by simp [A, Matrix.det_diagonal]
  let a := Matrix.GeneralLinearGroup.mkOfDetNeZero A (D ▸ t.ne_zero)
  exact ⟨a, Units.ext D⟩

noncomputable def firstIsoDeterminantOnCosets (n : ℕ) (hn : 0 < n) :
    FIRealGL n ⧸ (fiDet n).ker ≃* ℝˣ :=
  firstIsoOntoTarget (fiDet n) (fiDetOnto n hn)

theorem firstIsoDeterminantKernelIsSpecialLinear (n : ℕ) :
    (Matrix.SpecialLinearGroup.toGL (n := Fin n) (R := ℝ)).range = (fiDet n).ker :=
  Matrix.SpecialLinearGroup.range_toGL_eq_ker_det

private def fiXMat : FIMatrix2 := !![3, 0; 0, 1]
private def fiXPrimeMat : FIMatrix2 := !![1, 1; 1, 4]
private def fiYMat : FIMatrix2 := !![0, 2; 1, 0]

private theorem fiXDet : fiXMat.det = 3 := by norm_num [fiXMat, Matrix.det_fin_two]
private theorem fiXPrimeDet : fiXPrimeMat.det = 3 := by norm_num [fiXPrimeMat, Matrix.det_fin_two]
private theorem fiYDet : fiYMat.det = -2 := by norm_num [fiYMat, Matrix.det_fin_two]

private noncomputable def fiX : FIRealGL 2 :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero fiXMat (by rw [fiXDet]; norm_num)
private noncomputable def fiXPrime : FIRealGL 2 :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero fiXPrimeMat (by rw [fiXPrimeDet]; norm_num)
private noncomputable def fiY : FIRealGL 2 :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero fiYMat (by rw [fiYDet]; norm_num)

theorem firstIsoDeterminantOpening :
    (fiDet 2 fiX).val = 3 ∧ (fiDet 2 fiXPrime).val = 3 ∧ (fiDet 2 fiY).val = -2 ∧
    (fiDet 2 (fiX⁻¹ * fiXPrime)).val = 1 ∧
    fiXPrime = fiX * (fiX⁻¹ * fiXPrime) ∧
    (fiX : FIRealGL 2 ⧸ (fiDet 2).ker) = fiXPrime ∧
    (∀ a b : FIRealGL 2, (a : FIRealGL 2 ⧸ (fiDet 2).ker) = b ↔ (fiDet 2 a).val = (fiDet 2 b).val) ∧
    (∀ b : FIRealGL 2, (fiX : FIRealGL 2 ⧸ (fiDet 2).ker) = b ↔ (fiDet 2 b).val = 3) ∧
    (fiDet 2 (fiX * fiY)).val = -6 ∧ (fiDet 2 (fiXPrime * fiY)).val = -6 := by
  have x : (fiDet 2 fiX).val = 3 := fiXDet
  have xp : (fiDet 2 fiXPrime).val = 3 := fiXPrimeDet
  have y : (fiDet 2 fiY).val = -2 := fiYDet
  have equal : fiDet 2 fiX = fiDet 2 fiXPrime := Units.ext (x.trans xp.symm)
  have cosets (a b : FIRealGL 2) :
      (a : FIRealGL 2 ⧸ (fiDet 2).ker) = b ↔ (fiDet 2 a).val = (fiDet 2 b).val :=
    (equalValueIffEqualKernelCoset (fiDet 2) a b).symm.trans ⟨congrArg Units.val, Units.ext⟩
  refine ⟨x, xp, y, ?_, (mul_inv_cancel_left fiX fiXPrime).symm,
    (equalValueIffEqualKernelCoset (fiDet 2) fiX fiXPrime).mp equal, cosets, ?_, ?_, ?_⟩
  · rw [map_mul, map_inv, equal, inv_mul_cancel]
    rfl
  · intro b
    rw [cosets, x, eq_comm]
  · rw [map_mul, Units.val_mul, x, y]
    norm_num
  · rw [map_mul, Units.val_mul, xp, y]
    norm_num

end DeterminantExamples
section PolarAndSquareExamples

private def fiPositiveReals : Subgroup ℝˣ where
  carrier := {t | 0 < (t : ℝ)}
  one_mem' := by change (0 : ℝ) < 1; exact zero_lt_one
  mul_mem' {a b} ha hb := by
    change 0 < (↑(a * b) : ℝ)
    rw [Units.val_mul]
    exact mul_pos ha hb
  inv_mem' {x} ha := by
    change 0 < (↑x⁻¹ : ℝ)
    rw [Units.val_inv_eq_inv_val]
    exact inv_pos.mpr ha

private theorem fiPositiveMem (r : ℝˣ) : r ∈ fiPositiveReals ↔ 0 < (r : ℝ) := by rfl

private def fiPositiveComplex : Subgroup ℂˣ :=
  fiPositiveReals.map (Units.map Complex.ofRealHom.toMonoidHom)

private theorem fiRadiusPos (z : ℂˣ) : 0 < ‖(z : ℂ)‖ := norm_pos_iff.mpr z.ne_zero

private noncomputable def fiModulus : ℂˣ →* ℝˣ where
  toFun z := Units.mk0 ‖(z : ℂ)‖ (fiRadiusPos z).ne'
  map_one' := Units.ext (by simp)
  map_mul' z w := Units.ext (by exact norm_mul (z : ℂ) (w : ℂ))

private noncomputable def fiDirectionValue (z : ℂˣ) : ℂ :=
  (z : ℂ) / (‖(z : ℂ)‖ : ℂ)

private theorem fiDirectionNorm (z : ℂˣ) : ‖fiDirectionValue z‖ = 1 := by
  rw [fiDirectionValue, norm_div, Complex.norm_of_nonneg (fiRadiusPos z).le,
    div_self (fiRadiusPos z).ne']

private noncomputable def fiDirectionCircle : ℂˣ →* Circle where
  toFun z := ⟨fiDirectionValue z, mem_sphere_zero_iff_norm.mpr (fiDirectionNorm z)⟩
  map_one' := Circle.ext (by simp [fiDirectionValue])
  map_mul' z w := Circle.ext (by
    change (↑(z * w) : ℂ) / (‖(↑(z * w) : ℂ)‖ : ℂ) =
      (z : ℂ) / (‖(z : ℂ)‖ : ℂ) * ((w : ℂ) / (‖(w : ℂ)‖ : ℂ))
    rw [Units.val_mul, norm_mul, Complex.ofReal_mul, div_mul_div_comm])

private noncomputable def fiDirection : ℂˣ →* ℂˣ := Circle.toUnits.comp fiDirectionCircle

private theorem fiUnitCircleInclInjective : Function.Injective Circle.toUnits := by
  intro u v e
  exact Circle.ext (congrArg Units.val e)

theorem firstIsoModulusAndDirectionRows :
    fiModulus.ker = Circle.toUnits.range ∧ fiModulus.range = fiPositiveReals ∧
    fiDirection.ker = fiPositiveComplex ∧ fiDirection.range = Circle.toUnits.range := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext z
    constructor
    · intro hz
      have norm : ‖(z : ℂ)‖ = 1 := congrArg Units.val (show fiModulus z = 1 from hz)
      exact ⟨⟨(z : ℂ), mem_sphere_zero_iff_norm.mpr norm⟩, Units.ext rfl⟩
    · rintro ⟨u, rfl⟩
      exact Units.ext u.norm_coe
  · ext t
    constructor
    · rintro ⟨z, rfl⟩
      exact (fiPositiveMem _).mpr (fiRadiusPos z)
    · intro ht
      let z := Units.map Complex.ofRealHom.toMonoidHom t
      refine ⟨z, Units.ext ?_⟩
      change ‖((t : ℝ) : ℂ)‖ = (t : ℝ)
      exact Complex.norm_of_nonneg ((fiPositiveMem _).mp ht).le
  · ext z
    constructor
    · intro hz
      have he : fiDirectionValue z = 1 :=
        congrArg Units.val (show fiDirection z = 1 from hz)
      have normne : (‖(z : ℂ)‖ : ℂ) ≠ 0 := by exact_mod_cast (fiRadiusPos z).ne'
      have hzreal : (z : ℂ) = (‖(z : ℂ)‖ : ℂ) := by
        simpa [one_mul] using (div_eq_iff normne).mp he
      exact ⟨fiModulus z, (fiPositiveMem _).mpr (fiRadiusPos z), Units.ext hzreal.symm⟩
    · rintro ⟨u, hu, rfl⟩
      apply Units.ext
      change ((u : ℝ) : ℂ) / (‖((u : ℝ) : ℂ)‖ : ℂ) = 1
      have pos : 0 < (u : ℝ) := (fiPositiveMem _).mp hu
      rw [Complex.norm_of_nonneg pos.le, div_self (by exact_mod_cast pos.ne')]
  · ext z
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨fiDirectionCircle u, rfl⟩
    · rintro ⟨u, rfl⟩
      refine ⟨Circle.toUnits u, Units.ext ?_⟩
      change (u : ℂ) / (‖(u : ℂ)‖ : ℂ) = u
      rw [u.norm_coe, Complex.ofReal_one, div_one]

noncomputable def firstIsoModulusQuotient : ℂˣ ⧸ fiModulus.ker ≃* fiPositiveReals :=
  (firstIsoByChecking fiModulus).trans (MulEquiv.subgroupCongr firstIsoModulusAndDirectionRows.2.1)

noncomputable def firstIsoDirectionQuotient : ℂˣ ⧸ fiDirection.ker ≃* Circle.toUnits.range :=
  (firstIsoByChecking fiDirection).trans (MulEquiv.subgroupCongr firstIsoModulusAndDirectionRows.2.2.2)

theorem firstIsoPolarDecompositionUnique (z : ℂˣ) :
    ∃! p : ℝ × Circle, 0 < p.1 ∧ (z : ℂ) = (p.1 : ℂ) * (p.2 : ℂ) := by
  let r := ‖(z : ℂ)‖
  let u := fiDirectionCircle z
  have rpos : 0 < r := fiRadiusPos z
  have rne : (r : ℂ) ≠ 0 := by exact_mod_cast rpos.ne'
  have equation : (z : ℂ) = (r : ℂ) * (u : ℂ) := by
    change (z : ℂ) = (r : ℂ) * ((z : ℂ) / (r : ℂ))
    rw [mul_comm, div_mul_cancel₀ _ rne]
  refine ⟨(r, u), ⟨rpos, equation⟩, ?_⟩
  rintro ⟨s,v⟩ ⟨hs, h⟩
  have pos : 0 < s := hs
  have norm := congrArg (fun w : ℂ => ‖w‖) h
  change r = ‖(s : ℂ) * (v : ℂ)‖ at norm
  rw [norm_mul, Complex.norm_of_nonneg pos.le, v.norm_coe, mul_one] at norm
  subst s
  refine Prod.ext rfl (Circle.ext ?_)
  exact mul_left_cancel₀ rne (h.symm.trans equation)

private def fiSquare : ℝˣ →* ℝˣ where
  toFun x := x ^ 2
  map_one' := one_pow _
  map_mul' x y := mul_pow x y 2

theorem firstIsoSquareRow :
    (fiSquare.ker : Set ℝˣ) = {1, -1} ∧ fiSquare.range = fiPositiveReals := by
  constructor
  · ext x
    change fiSquare x = 1 ↔ x ∈ ({1, -1} : Set ℝˣ)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro e
      have eq : (x : ℝ)^2 = 1 := congrArg Units.val e
      rcases (sq_eq_one_iff.mp eq) with h | h
      · exact Or.inl (Units.ext h)
      · exact Or.inr (Units.ext h)
    · rintro (rfl | rfl) <;> apply Units.ext <;> norm_num [fiSquare]
  · ext r
    constructor
    · rintro ⟨x, rfl⟩
      exact (fiPositiveMem _).mpr (sq_pos_of_ne_zero x.ne_zero)
    · intro hr
      have pos : 0 < (r : ℝ) := (fiPositiveMem _).mp hr
      refine ⟨Units.mk0 (Real.sqrt (r : ℝ)) (Real.sqrt_pos.mpr pos).ne', Units.ext ?_⟩
      exact Real.sq_sqrt pos.le

noncomputable def firstIsoSquareQuotient : ℝˣ ⧸ fiSquare.ker ≃* fiPositiveReals :=
  (firstIsoByChecking fiSquare).trans (MulEquiv.subgroupCongr firstIsoSquareRow.2)

end PolarAndSquareExamples
section CircleExample

private abbrev FIRealAdd := Multiplicative ℝ
private abbrev FIRealCircle := AddCircle (1 : ℝ)

private noncomputable def fiWindingCircle (c : ℝ) : FIRealAdd →* Circle where
  toFun x := Circle.exp (2 * Real.pi * (x.toAdd / c))
  map_one' := by change Circle.exp (2 * Real.pi * (0 / c)) = 1; simp
  map_mul' x y := by
    change Circle.exp (2 * Real.pi * ((x.toAdd + y.toAdd) / c)) =
      Circle.exp (2 * Real.pi * (x.toAdd / c)) * Circle.exp (2 * Real.pi * (y.toAdd / c))
    rw [add_div, mul_add, Circle.exp_add]

private noncomputable def fiWinding (c : ℝ) : FIRealAdd →* ℂˣ :=
  Circle.toUnits.comp (fiWindingCircle c)

private theorem fiWindingOntoCircle (c : ℝ) (nz : c ≠ 0) : Function.Surjective (fiWindingCircle c) := by
  intro u
  have twoPi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  refine ⟨Multiplicative.ofAdd (Complex.arg (u : ℂ) / (2 * Real.pi) * c), ?_⟩
  change Circle.exp (2 * Real.pi * ((Complex.arg (u : ℂ) / (2 * Real.pi) * c) / c)) = u
  rw [mul_div_cancel_right₀ _ nz, mul_div_cancel₀ _ twoPi, Circle.exp_arg]

private theorem fiWindKernel (c : ℝ) (nz : c ≠ 0) (t : ℝ) :
    fiWindingCircle c (Multiplicative.ofAdd t) = 1 ↔ t ∈ AddSubgroup.zmultiples c := by
  change Circle.exp (2 * Real.pi * (t / c)) = 1 ↔ _
  rw [← Circle.exp_zero, Circle.exp_eq_exp, AddSubgroup.mem_zmultiples_iff]
  have twoPi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    rw [zsmul_eq_mul, ← eq_div_iff nz]
    apply mul_left_cancel₀ twoPi
    simpa only [zero_add, mul_comm (m : ℝ) (2 * Real.pi)] using hm.symm
  · rintro ⟨m, rfl⟩
    refine ⟨m, ?_⟩
    simp only [zero_add, zsmul_eq_mul, mul_div_cancel_right₀ _ nz]
    ring

private theorem fiWindComplexKernels (c : ℝ) : (fiWinding c).ker = (fiWindingCircle c).ker := by
  ext x
  change Circle.toUnits (fiWindingCircle c x) = 1 ↔ fiWindingCircle c x = 1
  rw [← map_one Circle.toUnits, fiUnitCircleInclInjective.eq_iff]

theorem firstIsoWindingRangeAndKernel (c : ℝ) (nz : c ≠ 0) :
    (fiWinding c).range = Circle.toUnits.range ∧
    (∀ t : ℝ, (Multiplicative.ofAdd t) ∈ (fiWinding c).ker ↔ t ∈ AddSubgroup.zmultiples c) := by
  constructor
  · ext z
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨fiWindingCircle c x, rfl⟩
    · rintro ⟨u, rfl⟩
      obtain ⟨t, rfl⟩ := fiWindingOntoCircle c nz u
      exact ⟨t, rfl⟩
  · intro t
    rw [fiWindComplexKernels]
    exact fiWindKernel c nz t

noncomputable def firstIsoWindingQuotient (c : ℝ) (nz : c ≠ 0) :
    FIRealAdd ⧸ (fiWindingCircle c).ker ≃* Circle :=
  firstIsoOntoTarget (fiWindingCircle c) (fiWindingOntoCircle c nz)

theorem firstIsoWindingQuotientFormula (c : ℝ) (nz : c ≠ 0) (t : ℝ) :
    ((firstIsoWindingQuotient c nz (Multiplicative.ofAdd t : FIRealAdd) : Circle) : ℂ) =
      Complex.exp ((↑(2 * Real.pi * (t / c)) : ℂ) * Complex.I) :=
  rfl

theorem firstIsoWindingOpeningFibres (s t : ℝ) :
    fiWinding 1 (Multiplicative.ofAdd s) = fiWinding 1 (Multiplicative.ofAdd t) ↔
      ∃ k : ℤ, (k : ℝ) = t - s := by
  rw [equalValueIffEqualKernelCoset, QuotientGroup.eq]
  change Multiplicative.ofAdd (-s + t) ∈ (fiWinding 1).ker ↔ _
  rw [← sub_eq_neg_add]
  rw [(firstIsoWindingRangeAndKernel 1 one_ne_zero).2,
    AddSubgroup.mem_zmultiples_iff]
  simp only [zsmul_eq_mul, mul_one]

private theorem fiQuarterWinding (t : ℝ) :
    ((fiWinding 1 (Multiplicative.ofAdd t) : ℂˣ) : ℂ) =
      Complex.exp ((↑(2 * Real.pi * t) : ℂ) * Complex.I) := by
  change (Circle.exp (2 * Real.pi * (t / 1)) : ℂ) = _
  rw [div_one, Circle.coe_exp]

set_option maxHeartbeats 800000 in
theorem firstIsoWindingOpeningValues :
    ((fiWinding 1 (Multiplicative.ofAdd (1/4)) : ℂˣ) : ℂ) = Complex.I ∧
    fiWinding 1 (Multiplicative.ofAdd (1/4 + 3)) = fiWinding 1 (Multiplicative.ofAdd (1/4)) ∧
    ((fiWinding 1 (Multiplicative.ofAdd (1/2)) : ℂˣ) : ℂ) = -1 ∧
    ((fiWinding 1 (Multiplicative.ofAdd (3/4)) : ℂˣ) : ℂ) = -Complex.I ∧
    ¬ Function.Surjective (fiWinding 1) := by
  have quarter : ((fiWinding 1 (Multiplicative.ofAdd (1/4)) : ℂˣ) : ℂ) = Complex.I := by
    rw [fiQuarterWinding, Complex.exp_mul_I]
    have ang : 2 * Real.pi * (1/4) = Real.pi / 2 := by ring
    rw [ang]
    simp
  have half : ((fiWinding 1 (Multiplicative.ofAdd (1/2)) : ℂˣ) : ℂ) = -1 := by
    rw [fiQuarterWinding, show 2 * Real.pi * (1/2) = Real.pi by ring, Complex.exp_pi_mul_I]
  refine ⟨quarter, (firstIsoWindingOpeningFibres _ _).mpr ⟨-3, by norm_num⟩, half, ?_, ?_⟩
  · have hadd : (Multiplicative.ofAdd (3/4) : FIRealAdd) =
        Multiplicative.ofAdd (1/4) * Multiplicative.ofAdd (1/2) := by
      exact congrArg Multiplicative.ofAdd (by norm_num : (3/4 : ℝ) = 1/4 + 1/2)
    rw [hadd, map_mul, Units.val_mul, quarter, half]
    ring
  · intro onto
    let two : ℂˣ := Units.mk0 2 (by norm_num)
    obtain ⟨t, ht⟩ := onto two
    have mem : two ∈ (fiWinding 1).range := ⟨t, ht⟩
    rw [(firstIsoWindingRangeAndKernel 1 one_ne_zero).1] at mem
    obtain ⟨u, hu⟩ := mem
    have contradiction : ‖(2 : ℂ)‖ = 1 := (congrArg (fun z : ℂˣ => ‖(z : ℂ)‖) hu).symm.trans u.norm_coe
    norm_num at contradiction

open Matrix
attribute [local instance] starRingOfComm
private abbrev FIRotations := Matrix.specialOrthogonalGroup (Fin 2) ℝ

private noncomputable def fiRotation : FIRealAdd →* FIRotations :=
  Isomorphisms.circleIsPlaneRotations.toMonoidHom.comp (fiWindingCircle 1)

theorem firstIsoRotationMatrix (t : ℝ) :
    (fiRotation (Multiplicative.ofAdd t) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![Real.cos (2 * Real.pi * t), -Real.sin (2 * Real.pi * t);
        Real.sin (2 * Real.pi * t), Real.cos (2 * Real.pi * t)] := by
  have eq := Isomorphisms.circleIsPlaneRotations_exp (2 * Real.pi * t)
  change (Isomorphisms.circleIsPlaneRotations (Circle.exp (2 * Real.pi * (t / 1))) :
    Matrix (Fin 2) (Fin 2) ℝ) = _
  rw [div_one]
  exact eq

private theorem fiRotationOnto : Function.Surjective fiRotation :=
  Isomorphisms.circleIsPlaneRotations.surjective.comp (fiWindingOntoCircle 1 one_ne_zero)

theorem firstIsoRotationKernel :
    fiRotation.ker = (fiWindingCircle 1).ker := by
  ext x
  change Isomorphisms.circleIsPlaneRotations (fiWindingCircle 1 x) = 1 ↔ fiWindingCircle 1 x = 1
  rw [← map_one Isomorphisms.circleIsPlaneRotations, Isomorphisms.circleIsPlaneRotations.injective.eq_iff]

noncomputable def firstIsoRotationQuotient :
    FIRealAdd ⧸ fiRotation.ker ≃* FIRotations :=
  firstIsoOntoTarget fiRotation fiRotationOnto

theorem firstIsoWithAngularPeriod (t : ℝ) :
    ((fiWindingCircle (2 * Real.pi) (Multiplicative.ofAdd t) : Circle) : ℂ) = Complex.exp (t * Complex.I) ∧
    (fiWindingCircle (2 * Real.pi) (Multiplicative.ofAdd t) = 1 ↔
      t ∈ AddSubgroup.zmultiples (2 * Real.pi)) := by
  have period : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  refine ⟨?_, fiWindKernel _ period t⟩
  change (Circle.exp (2 * Real.pi * (t / (2 * Real.pi))) : ℂ) = _
  rw [mul_div_cancel₀ _ period, Circle.coe_exp]

end CircleExample
section IntegerExamples

private def fiDifference : ℤ × ℤ →+ ℤ where
  toFun p := p.1 - p.2
  map_zero' := rfl
  map_add' x y := by change (x.1 + y.1) - (x.2 + y.2) = (x.1 - x.2) + (y.1 - y.2); omega

private abbrev fiDiagonal := AddSubgroup.zmultiples ((1, 1) : ℤ × ℤ)

private theorem fiDifferenceOnto : Function.Surjective fiDifference :=
  fun x => ⟨(x, 0), sub_zero _⟩

private theorem fiDifferenceKernel : fiDifference.ker = fiDiagonal := by
  ext p
  change p.1 - p.2 = 0 ↔ p ∈ fiDiagonal
  rw [AddSubgroup.mem_zmultiples_iff]
  constructor
  · intro diff
    refine ⟨p.1, Prod.ext ?_ ?_⟩
    · change p.1 • (1 : ℤ) = p.1
      simp
    · change p.1 • (1 : ℤ) = p.2
      simp
      omega
  · rintro ⟨n, rfl⟩
    change n • (1 : ℤ) - n • (1 : ℤ) = 0
    exact sub_self _

noncomputable def firstIsoDiagonalQuotient : (ℤ × ℤ) ⧸ fiDiagonal ≃+ ℤ :=
  (QuotientAddGroup.quotientAddEquivOfEq fiDifferenceKernel.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective fiDifference fiDifferenceOnto)

theorem firstIsoDiagonalQuotientFormula (x y : ℤ) :
    firstIsoDiagonalQuotient ((x, y) : (ℤ × ℤ) ⧸ fiDiagonal) = x - y := by
  unfold firstIsoDiagonalQuotient
  rw [AddEquiv.trans_apply, QuotientAddGroup.quotientAddEquivOfEq_mk]
  rfl

theorem firstIsoDiagonalDifferenceIff (p q : ℤ × ℤ) :
    p - q ∈ fiDiagonal ↔ p.1 - p.2 = q.1 - q.2 := by
  rw [← fiDifferenceKernel]
  change fiDifference (p - q) = 0 ↔ fiDifference p = fiDifference q
  rw [map_sub, sub_eq_zero]

private def fiReduction (n : ℕ) : ℤ →+ ZMod n := Int.castAddHom (ZMod n)

private abbrev fiZQuot (n : ℕ) := ℤ ⧸ AddSubgroup.zmultiples (n : ℤ)

private theorem fiReductionKernel (n : ℕ) :
    (fiReduction n).ker = AddSubgroup.zmultiples (n : ℤ) := ZMod.ker_intCastAddHom n

private theorem fiFactorCompat {m n : ℕ} (d : n ∣ m) :
    AddSubgroup.zmultiples (m : ℤ) ≤ (fiReduction n).ker := by
  rw [fiReductionKernel, Int.zmultiples_le_zmultiples_iff, Int.natCast_dvd_natCast]
  exact d

private def fiInducedReduction {m n : ℕ} (d : n ∣ m) : fiZQuot m →+ ZMod n :=
  QuotientAddGroup.lift _ (fiReduction n) (fiFactorCompat d)

private def fiTwelveToFour : ZMod 12 →+ ZMod 4 :=
  (fiInducedReduction (m := 12) (n := 4) (by decide)).comp
    (Int.quotientZMultiplesNatEquivZMod 12).symm.toAddMonoidHom

private theorem fiTwelveToFourReduces (x : ℤ) : fiTwelveToFour (x : ZMod 12) = (x : ZMod 4) := by
  let e := Int.quotientZMultiplesNatEquivZMod 12
  change fiInducedReduction (by decide : 4 ∣ 12) (e.symm (e (x : fiZQuot 12))) = (x : ZMod 4)
  rw [e.symm_apply_apply]
  rfl

private theorem fiTwelveToFourOnto : Function.Surjective fiTwelveToFour := by
  intro t
  obtain ⟨x, rfl⟩ := ZMod.intCast_surjective t
  exact ⟨(x : ZMod 12), fiTwelveToFourReduces x⟩

theorem firstIsoReductionTwelveToFour :
    (∀ x : ℤ, fiTwelveToFour (x : ZMod 12) = (x : ZMod 4)) ∧
    Function.Surjective fiTwelveToFour ∧
    (fiTwelveToFour.ker : Set (ZMod 12)) = {0, 4, 8} ∧
    ¬ Function.Injective fiTwelveToFour := by
  refine ⟨fiTwelveToFourReduces, fiTwelveToFourOnto, ?_, ?_⟩
  · ext t
    obtain ⟨x, rfl⟩ := ZMod.intCast_surjective t
    change fiTwelveToFour (x : ZMod 12) = 0 ↔ (x : ZMod 12) ∈ ({0, 4, 8} : Set (ZMod 12))
    rw [fiTwelveToFourReduces, ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    change (4 : ℤ) ∣ x ↔ ((x : ZMod 12) = ((0 : ℤ) : ZMod 12) ∨
      (x : ZMod 12) = ((4 : ℤ) : ZMod 12) ∨ (x : ZMod 12) = ((8 : ℤ) : ZMod 12))
    simp only [ZMod.intCast_eq_intCast_iff']
    norm_num
    omega
  · intro inj
    have e : fiTwelveToFour (4 : ZMod 12) = fiTwelveToFour 0 :=
      (fiTwelveToFourReduces 4).trans (map_zero _).symm
    exact (by decide : (4 : ZMod 12) ≠ 0) (inj e)

noncomputable def firstIsoReductionQuotient :
    (ZMod 12) ⧸ fiTwelveToFour.ker ≃+ ZMod 4 :=
  QuotientAddGroup.quotientKerEquivOfSurjective fiTwelveToFour fiTwelveToFourOnto

theorem firstIsoReductionKernelIsImageOfMultiples :
    (AddSubgroup.zmultiples (4 : ℤ)).map (fiReduction 12) = fiTwelveToFour.ker := by
  ext t
  constructor
  · rintro ⟨x, hx, rfl⟩
    change fiTwelveToFour (x : ZMod 12) = 0
    rw [fiTwelveToFourReduces, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact Int.mem_zmultiples_iff.mp hx
  · intro ht
    obtain ⟨x, rfl⟩ := ZMod.intCast_surjective t
    refine ⟨x, Int.mem_zmultiples_iff.mpr ?_, rfl⟩
    change fiTwelveToFour (x : ZMod 12) = 0 at ht
    rw [fiTwelveToFourReduces, ZMod.intCast_zmod_eq_zero_iff_dvd] at ht
    exact ht

theorem firstIsoModularRuleExactlyWhenDivides (m n : ℕ) :
    (∃ f : fiZQuot m → ZMod n, ∀ x : ℤ, f (x : fiZQuot m) = (x : ZMod n)) ↔ n ∣ m := by
  constructor
  · rintro ⟨f, formula⟩
    have same : ((m : ℤ) : fiZQuot m) = (0 : fiZQuot m) :=
      (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.mem_zmultiples _)
    have h := congrArg f same
    change f ((m : ℤ) : fiZQuot m) = f ((0 : ℤ) : fiZQuot m) at h
    rw [formula, formula, Int.cast_zero, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_dvd_natCast] at h
    exact h
  · exact fun d => ⟨fiInducedReduction d, fun _ => rfl⟩

theorem firstIsoFalseRuleOnCosets :
    (((6 : ℤ) : fiZQuot 6) = 0) ∧ ((6 : ZMod 4) ≠ 0) ∧
    (((2 : ℤ) : fiZQuot 2) = 0) ∧ ((2 : ZMod 3) ≠ 0) ∧
    (¬ ∃ f : fiZQuot 6 → ZMod 4, ∀ x : ℤ, f (x : fiZQuot 6) = (x : ZMod 4)) ∧
    (¬ ∃ f : fiZQuot 2 → ZMod 3, ∀ x : ℤ, f (x : fiZQuot 2) = (x : ZMod 3)) := by
  refine ⟨(QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.mem_zmultiples _), by decide,
    (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.mem_zmultiples _), by decide, ?_, ?_⟩
  · rw [firstIsoModularRuleExactlyWhenDivides]
    decide
  · rw [firstIsoModularRuleExactlyWhenDivides]
    decide

private def fiDoubleIntoFour : ZMod 2 →+ ZMod 4 :=
  ZMod.lift 2 ⟨zmultiplesHom (ZMod 4) 2, by decide⟩

theorem firstIsoFalseQuotientIsCodomainFinite :
    (∀ x : ℤ, fiDoubleIntoFour (x : ZMod 2) = (2 * x : ℤ)) ∧
    fiDoubleIntoFour.ker = ⊥ ∧
    (fiDoubleIntoFour.range : Set (ZMod 4)) = {0, 2} ∧
    Nat.card ((ZMod 2) ⧸ fiDoubleIntoFour.ker) = 2 ∧
    ¬ Nonempty (((ZMod 2) ⧸ fiDoubleIntoFour.ker) ≃+ ZMod 4) := by
  have formula (x : ℤ) : fiDoubleIntoFour (x : ZMod 2) = ((2 * x : ℤ) : ZMod 4) := by
    change ZMod.lift 2 ⟨zmultiplesHom (ZMod 4) 2, _⟩ (x : ZMod 2) = _
    rw [ZMod.lift_coe, Int.cast_mul]
    change x • (2 : ZMod 4) = 2 * (x : ZMod 4)
    rw [zsmul_eq_mul, mul_comm]
  have eqTab (x : ZMod 2) : fiDoubleIntoFour x = 2 * (x.val : ZMod 4) := by
    have h := formula x.val
    rw [Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_mul, Int.cast_natCast] at h
    simpa using h
  have kernel : fiDoubleIntoFour.ker = ⊥ := by
    ext x
    change fiDoubleIntoFour x = 0 ↔ x = 0
    rw [eqTab]
    exact (by decide : ∀ x : ZMod 2, (2 : ZMod 4) * x.val = 0 ↔ x = 0) x
  have card : Nat.card ((ZMod 2) ⧸ fiDoubleIntoFour.ker) = 2 := by
    rw [kernel, Nat.card_congr (QuotientAddGroup.quotientBot (G := ZMod 2)).toEquiv, Nat.card_zmod]
  refine ⟨formula, kernel, ?_, card, ?_⟩
  · ext y
    change (∃ x, fiDoubleIntoFour x = y) ↔ y ∈ ({0, 2} : Set (ZMod 4))
    simp only [eqTab, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact (by decide : ∀ y : ZMod 4, (∃ x : ZMod 2, 2 * (x.val : ZMod 4) = y) ↔ y = 0 ∨ y = 2) y
  · rintro ⟨e⟩
    have size := Nat.card_congr e.toEquiv
    rw [card, Nat.card_zmod] at size
    omega

end IntegerExamples
section QuaternionNonembedding

private abbrev FIQ8 := QuaternionGroup 2
private abbrev FIC (n : ℕ) := Multiplicative (ZMod n)
private abbrev FIV4 := FIC 2 × FIC 2
private def fiCGenerator (n : ℕ) : FIC n := Multiplicative.ofAdd 1
private def fiQi : FIQ8 := QuaternionGroup.a 1
private def fiQj : FIQ8 := QuaternionGroup.xa 0
private def fiQk : FIQ8 := fiQi * fiQj
private def fiQz : FIQ8 := QuaternionGroup.a 2
private def fiQCentreSet : Finset FIQ8 := {1, fiQz}

private def fiQuaternionCode : FIQ8 → FIV4
  | .a i => (Multiplicative.ofAdd (i.val : ZMod 2), 1)
  | .xa i => (Multiplicative.ofAdd (i.val : ZMod 2), fiCGenerator 2)

private def fiQuaternionMap : FIQ8 →* FIV4 where
  toFun := fiQuaternionCode
  map_one' := by decide
  map_mul' := (by decide : ∀ a b, fiQuaternionCode (a*b) = fiQuaternionCode a * fiQuaternionCode b)

private theorem fiQOnto : Function.Surjective fiQuaternionMap :=
  (by decide : ∀ z : FIV4, ∃ q : FIQ8, fiQuaternionMap q = z)

private theorem fiQKernelCentre : fiQuaternionMap.ker = Subgroup.center FIQ8 := by
  ext x
  rw [Subgroup.mem_center_iff]
  change fiQuaternionMap x = 1 ↔ ∀ y : FIQ8, y * x = x * y
  exact (by decide : ∀ x : FIQ8, fiQuaternionMap x = 1 ↔ ∀ y : FIQ8, y * x = x * y) x

noncomputable def firstIsoQuaternionQuotient :
    FIQ8 ⧸ Subgroup.center FIQ8 ≃* FIV4 :=
  (QuotientGroup.quotientMulEquivOfEq fiQKernelCentre.symm).trans
    (firstIsoOntoTarget fiQuaternionMap fiQOnto)

private theorem fiQSmall (q : FIQ8) : q^2 = 1 ↔ q = 1 ∨ q = fiQz :=
  (by decide : ∀ q : FIQ8, q^2 = 1 ↔ q = 1 ∨ q = fiQz) q

theorem firstIsoQuaternionHasNoKleinSubgroup :
    ¬ ∃ S : Subgroup FIQ8, Nonempty (FIV4 ≃* S) := by
  rintro ⟨S, ⟨e⟩⟩
  let f := S.subtype.comp e.toMonoidHom
  have inj : Function.Injective f := Subtype.val_injective.comp e.injective
  let lifts (x : FIV4) : {q : FIQ8 // q ∈ fiQCentreSet} := ⟨f x, by
    have pow : f x ^ 2 = 1 := by rw [← map_pow, show x ^ 2 = 1 from (by decide : ∀ y : FIV4, y^2 = 1) x, map_one]
    exact (by decide : ∀ q : FIQ8, q^2 = 1 → q ∈ fiQCentreSet) _ pow⟩
  have injective : Function.Injective lifts := fun x y h => inj (congrArg (fun z : {q : FIQ8 // q ∈ fiQCentreSet} => z.val) h)
  have size := Nat.card_le_card_of_injective lifts injective
  have four : Nat.card FIV4 = 4 := Nat.card_eq_fintype_card.trans (by decide)
  have two : fiQCentreSet.card = 2 := by decide
  rw [four, Nat.card_eq_finsetCard, two] at size
  omega

theorem firstIsoQuaternionFalseQuotientEmbeds :
    (Subgroup.center FIQ8 : Set FIQ8) = fiQCentreSet ∧
    fiQi ^ 2 = fiQz ∧ fiQj ^ 2 = fiQz ∧ fiQk ^ 2 = fiQz ∧
    (∀ q : FIQ8, orderOf q = 2 ↔ q = fiQz) ∧
    (∀ q : FIQ8 ⧸ Subgroup.center FIQ8, q ^ 2 = 1) ∧
    Nat.card (FIQ8 ⧸ Subgroup.center FIQ8) = 4 ∧
    ¬ ∃ S : Subgroup FIQ8, Nonempty ((FIQ8 ⧸ Subgroup.center FIQ8) ≃* S) := by
  refine ⟨?_, by decide, by decide, by decide, ?_, ?_, ?_, ?_⟩
  · rw [← fiQKernelCentre]
    ext x
    change fiQuaternionMap x = 1 ↔ x ∈ fiQCentreSet
    exact (by decide : ∀ x : FIQ8, fiQuaternionMap x = 1 ↔ x ∈ fiQCentreSet) x
  · intro q
    constructor
    · intro h
      have q2 : q^2 = 1 := by
        have original := pow_orderOf_eq_one q
        rw [h] at original
        exact original
      rcases (fiQSmall q).mp q2 with rfl | eq
      · exact ((by simp : orderOf (1 : FIQ8) ≠ 2) h).elim
      · exact eq
    · rintro rfl
      exact orderOf_eq_prime (p := 2) (by decide) (by decide)
  · intro q
    apply firstIsoQuaternionQuotient.injective
    rw [map_pow, map_one]
    exact (by decide : ∀ x : FIV4, x^2 = 1) _
  · exact (Nat.card_congr firstIsoQuaternionQuotient.toEquiv).trans (Nat.card_eq_fintype_card.trans (by decide))
  · rintro ⟨S, ⟨e⟩⟩
    exact firstIsoQuaternionHasNoKleinSubgroup ⟨S, ⟨firstIsoQuaternionQuotient.symm.trans e⟩⟩

theorem firstIsoQuaternionRepresentativeSquaresObstruction
    (chosenOne chosenI : FIQ8)
    (oneRep : (chosenOne : FIQ8 ⧸ Subgroup.center FIQ8) = 1)
    (iRep : (chosenI : FIQ8 ⧸ Subgroup.center FIQ8) = fiQi) :
    chosenOne ^ 2 ≠ chosenOne ∨ chosenI ^ 2 ≠ chosenOne := by
  have oneM := (QuotientGroup.eq_one_iff _).mp oneRep
  rw [← fiQKernelCentre] at oneM
  have same := (QuotientGroup.eq_iff_div_mem).mp iRep
  rw [← fiQKernelCentre] at same
  have qiSquare : chosenI^2 = fiQz :=
    (by decide : ∀ q : FIQ8, fiQuaternionMap (q / fiQi) = 1 → q^2 = fiQz) _ same
  by_cases eq : chosenOne = fiQz
  · left
    rw [eq]
    decide
  · right
    rw [qiSquare]
    exact Ne.symm eq

theorem firstIsoIntegersDoNotContainTheirC2Quotient :
    (∃ x : ZMod 2, addOrderOf x = 2) ∧
    (∀ x : ℤ, (2 : ℕ) • x = 0 → x = 0) ∧
    ¬ ∃ S : AddSubgroup ℤ, Nonempty (ZMod 2 ≃+ S) := by
  have ord : addOrderOf (1 : ZMod 2) = 2 := addOrderOf_eq_prime (p := 2) (by decide) (by decide)
  have no (x : ℤ) (h : (2 : ℕ) • x = 0) : x = 0 := by
    rw [nsmul_eq_mul] at h
    omega
  refine ⟨⟨1, ord⟩, no, ?_⟩
  rintro ⟨S, ⟨e⟩⟩
  have two : (2 : ℕ) • (e 1 : ℤ) = 0 := by
    change (↑((2 : ℕ) • e (1 : ZMod 2)) : ℤ) = 0
    rw [← map_nsmul, show (2 : ℕ) • (1 : ZMod 2) = 0 by decide, map_zero]
    rfl
  have same : e 1 = e 0 := Subtype.ext ((no _ two).trans (by rw [map_zero]; rfl))
  exact (by decide : (1 : ZMod 2) ≠ 0) (e.injective same)

end QuaternionNonembedding
section SmallProductWitnesses

private abbrev FIAbelian8 := FIC 4 × FIC 2
private def fiEven4 := (fiCGenerator 4) ^ 2
private def fiA8 : FIAbelian8 := (fiCGenerator 4, 1)
private def fiB8 : FIAbelian8 := (1, fiCGenerator 2)

private def fiParity4 : FIC 4 →* FIC 2 where
  toFun x := Multiplicative.ofAdd (x.toAdd.val : ZMod 2)
  map_one' := by decide
  map_mul' := (by decide : ∀ a b : FIC 4,
    Multiplicative.ofAdd ((a*b).toAdd.val : ZMod 2) =
      Multiplicative.ofAdd (a.toAdd.val : ZMod 2) * Multiplicative.ofAdd (b.toAdd.val : ZMod 2))

private def fiProductReduce : FIAbelian8 →* FIV4 :=
  fiParity4.prodMap (MonoidHom.id _)

private def fiProductFirst : FIAbelian8 →* FIC 4 := MonoidHom.fst _ _
private def fiProductSecond : FIAbelian8 →* FIC 2 := MonoidHom.snd _ _
private def fiProductParity : FIAbelian8 →* FIC 2 := fiParity4.comp fiProductFirst
private def fiProductN := fiProductReduce.ker
private def fiProductM := fiProductFirst.ker
private def fiProductRot := fiProductSecond.ker
private def fiProductKlein := fiProductParity.ker

private theorem fiZPowersOrderTwo {G : Type*} [Group G] {a : G} (h : orderOf a = 2) (x : G) :
    x ∈ Subgroup.zpowers a ↔ x = 1 ∨ x = a := by
  rw [Subgroup.mem_zpowers_iff]
  constructor
  · rintro ⟨k, rfl⟩
    rw [← zpow_mod_orderOf a, h]
    have r : k % 2 = 0 ∨ k % 2 = 1 := by omega
    rcases r with r | r <;> simp [r]
  · rintro (rfl | rfl)
    · exact ⟨0, zpow_zero _⟩
    · exact ⟨1, zpow_one _⟩

private theorem fiProductNKer : fiProductN = Subgroup.zpowers (fiA8^2) := by
  ext x
  have two : orderOf (fiA8^2) = 2 := orderOf_eq_prime (p := 2) (by decide) (by decide)
  rw [fiZPowersOrderTwo two]
  exact (by decide : ∀ x : FIAbelian8, fiProductReduce x = 1 ↔ x = 1 ∨ x = fiA8^2) x

private theorem fiProductMKer : fiProductM = Subgroup.zpowers fiB8 := by
  ext x
  have two : orderOf fiB8 = 2 := orderOf_eq_prime (p := 2) (by decide) (by decide)
  rw [fiZPowersOrderTwo two]
  exact (by decide : ∀ x : FIAbelian8, fiProductFirst x = 1 ↔ x = 1 ∨ x = fiB8) x

private theorem fiProductReduceOnto : Function.Surjective fiProductReduce :=
  (by decide : ∀ y : FIV4, ∃ x : FIAbelian8, fiProductReduce x = y)

private theorem fiProductFirstOnto : Function.Surjective fiProductFirst := fun x => ⟨(x, 1), rfl⟩

noncomputable def firstIsoSmallProductQuotientN : FIAbelian8 ⧸ fiProductN ≃* FIV4 :=
  firstIsoOntoTarget fiProductReduce fiProductReduceOnto

noncomputable def firstIsoSmallProductQuotientM : FIAbelian8 ⧸ fiProductM ≃* FIC 4 :=
  firstIsoOntoTarget fiProductFirst fiProductFirstOnto

private theorem fiOrderFourNoPowerTwo {G H : Type*} [Group G] [Group H] (a : H)
    (notSq : a^2 ≠ 1) (allSq : ∀ x : G, x^2 = 1) : ¬ Nonempty (G ≃* H) := by
  rintro ⟨e⟩
  obtain ⟨x, rfl⟩ := e.surjective a
  exact notSq (by rw [← map_pow, allSq, map_one])

theorem firstIsoIsomorphicOrderTwoSubgroupsDistinctQuotients :
    fiProductN = Subgroup.zpowers (fiA8^2) ∧ fiProductM = Subgroup.zpowers fiB8 ∧
    Nat.card fiProductN = 2 ∧ Nat.card fiProductM = 2 ∧
    Nonempty (fiProductN ≃* fiProductM) ∧
    ¬ Nonempty ((FIAbelian8 ⧸ fiProductN) ≃* (FIAbelian8 ⧸ fiProductM)) := by
  have cardN : Nat.card fiProductN = 2 := by
    let eq : fiProductN ≃ ({1, fiA8^2} : Finset FIAbelian8) :=
      Equiv.subtypeEquivProp (funext fun x => propext ((by decide : ∀ x : FIAbelian8,
        fiProductReduce x = 1 ↔ x ∈ ({1, fiA8^2} : Finset FIAbelian8)) x))
    exact (Nat.card_congr eq).trans ((Nat.card_eq_finsetCard _).trans (by decide))
  have cardM : Nat.card fiProductM = 2 := by
    let eq : fiProductM ≃ ({1, fiB8} : Finset FIAbelian8) :=
      Equiv.subtypeEquivProp (funext fun x => propext ((by decide : ∀ x : FIAbelian8,
        fiProductFirst x = 1 ↔ x ∈ ({1, fiB8} : Finset FIAbelian8)) x))
    exact (Nat.card_congr eq).trans ((Nat.card_eq_finsetCard _).trans (by decide))
  refine ⟨fiProductNKer, fiProductMKer, cardN, cardM, ?_, ?_⟩
  · let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact ⟨mulEquivOfPrimeCardEq cardN cardM⟩
  · rintro ⟨e⟩
    exact fiOrderFourNoPowerTwo (G := FIV4) (fiCGenerator 4) (by decide)
      (by decide) ⟨firstIsoSmallProductQuotientN.symm.trans (e.trans firstIsoSmallProductQuotientM)⟩

private def fiProductRotIsCyclic : fiProductRot ≃* FIC 4 where
  toFun x := x.val.1
  invFun x := ⟨(x, 1), rfl⟩
  left_inv x := Subtype.ext (Prod.ext rfl (show 1 = x.val.2 from x.property.symm))
  right_inv _ := rfl
  map_mul' _ _ := rfl

private def fiProductKleinCode (x : fiProductKlein) : FIV4 :=
  (Multiplicative.ofAdd (x.val.1.toAdd.val / 2 : ℕ), x.val.2)

private def fiKleinProductBack (y : FIV4) : fiProductKlein :=
  ⟨(Multiplicative.ofAdd (2 * y.1.toAdd.val : ℕ), y.2), by
    exact (by decide : ∀ y : FIV4, fiProductParity
      (Multiplicative.ofAdd (2 * y.1.toAdd.val : ℕ), y.2) = 1) y⟩

private def fiProductKleinIsKlein : fiProductKlein ≃* FIV4 where
  toFun := fiProductKleinCode
  invFun := fiKleinProductBack
  left_inv x := Subtype.ext ((by decide : ∀ x : FIAbelian8, fiProductParity x = 1 →
    ((Multiplicative.ofAdd (2 * ((x.1.toAdd.val / 2 : ℕ) : ZMod 2).val : ℕ), x.2) : FIAbelian8) = x) x.val x.property)
  right_inv x := (by decide : ∀ y : FIV4, fiProductKleinCode (fiKleinProductBack y) = y) x
  map_mul' x y := by
    have mul : ∀ x y : FIAbelian8, fiProductParity x = 1 → fiProductParity y = 1 →
        ((Multiplicative.ofAdd ((x*y).1.toAdd.val / 2 : ℕ), (x*y).2) : FIV4) =
          ((Multiplicative.ofAdd (x.1.toAdd.val / 2 : ℕ), x.2) : FIV4) *
          ((Multiplicative.ofAdd (y.1.toAdd.val / 2 : ℕ), y.2) : FIV4) := by decide
    exact mul x.val y.val x.property y.property

noncomputable def firstIsoSmallProductRotationQuotient : FIAbelian8 ⧸ fiProductRot ≃* FIC 2 :=
  firstIsoOntoTarget fiProductSecond (fun x => ⟨(1, x), rfl⟩)

noncomputable def firstIsoSmallProductKleinQuotient : FIAbelian8 ⧸ fiProductKlein ≃* FIC 2 :=
  firstIsoOntoTarget fiProductParity ((by decide : ∀ y : FIC 2, ∃ x : FIAbelian8, fiProductParity x = y))

theorem firstIsoDistinctOrderFourSubgroupsIsomorphicQuotients :
    Nonempty ((FIAbelian8 ⧸ fiProductRot) ≃* (FIAbelian8 ⧸ fiProductKlein)) ∧
    Nat.card fiProductRot = 4 ∧ Nat.card fiProductKlein = 4 ∧
    ¬ Nonempty (fiProductRot ≃* fiProductKlein) := by
  refine ⟨⟨firstIsoSmallProductRotationQuotient.trans firstIsoSmallProductKleinQuotient.symm⟩,
    (Nat.card_congr fiProductRotIsCyclic.toEquiv).trans (Nat.card_zmod 4),
    (Nat.card_congr fiProductKleinIsKlein.toEquiv).trans (Nat.card_eq_fintype_card.trans (by decide)), ?_⟩
  rintro ⟨e⟩
  exact fiOrderFourNoPowerTwo (G := FIV4) (fiCGenerator 4) (by decide)
    (by decide) ⟨fiProductKleinIsKlein.symm.trans (e.symm.trans fiProductRotIsCyclic)⟩

end SmallProductWitnesses
section OtherFiniteWitnesses

private abbrev FID4 := DihedralGroup 4
private def fiDr : FID4 := DihedralGroup.r 1
private def fiDs : FID4 := DihedralGroup.sr 0

private def fiReflectionBitValue : FID4 → FIC 2
  | .r _ => 1
  | .sr _ => fiCGenerator 2

private def fiReflectionBit : FID4 →* FIC 2 where
  toFun := fiReflectionBitValue
  map_one' := by decide
  map_mul' := (by decide : ∀ a b, fiReflectionBitValue (a*b) = fiReflectionBitValue a * fiReflectionBitValue b)

private def fiRotationBitValue : FID4 → FIC 2
  | .r i => Multiplicative.ofAdd (i.val : ZMod 2)
  | .sr i => Multiplicative.ofAdd (i.val : ZMod 2)

private def fiRotationBit : FID4 →* FIC 2 where
  toFun := fiRotationBitValue
  map_one' := by decide
  map_mul' := (by decide : ∀ a b, fiRotationBitValue (a*b) = fiRotationBitValue a * fiRotationBitValue b)

private def fiD4Rot := fiReflectionBit.ker
private def fiD4Klein := fiRotationBit.ker

private instance fiD4RotNormal : fiD4Rot.Normal := by
  change fiReflectionBit.ker.Normal
  infer_instance

private instance fiD4KleinNormal : fiD4Klein.Normal := by
  change fiRotationBit.ker.Normal
  infer_instance

noncomputable def firstIsoD4RotationQuotient : FID4 ⧸ fiD4Rot ≃* FIC 2 :=
  firstIsoOntoTarget fiReflectionBit
    (by decide : ∀ b : FIC 2, ∃ d : FID4, fiReflectionBit d = b)

noncomputable def firstIsoD4KleinQuotient : FID4 ⧸ fiD4Klein ≃* FIC 2 :=
  firstIsoOntoTarget fiRotationBit
    (by decide : ∀ b : FIC 2, ∃ d : FID4, fiRotationBit d = b)

theorem firstIsoDihedralDistinctKernelsWithC2Quotients :
    (fiD4Rot : Set FID4) = {1, fiDr, fiDr^2, fiDr^3} ∧
    (fiD4Klein : Set FID4) = {1, fiDr^2, fiDs, fiDr^2*fiDs} ∧
    Nonempty ((FID4 ⧸ fiD4Rot) ≃* (FID4 ⧸ fiD4Klein)) ∧
    ¬ Nonempty (fiD4Rot ≃* fiD4Klein) := by
  refine ⟨?_, ?_, ⟨firstIsoD4RotationQuotient.trans firstIsoD4KleinQuotient.symm⟩, ?_⟩
  · ext x
    change fiReflectionBit x = 1 ↔ x ∈ ({1, fiDr, fiDr^2, fiDr^3} : Set FID4)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    exact (by decide : ∀ x : FID4, fiReflectionBit x = 1 ↔ x = 1 ∨ x = fiDr ∨ x = fiDr^2 ∨ x = fiDr^3) x
  · ext x
    change fiRotationBit x = 1 ↔ x ∈ ({1, fiDr^2, fiDs, fiDr^2*fiDs} : Set FID4)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    exact (by decide : ∀ x : FID4, fiRotationBit x = 1 ↔ x = 1 ∨ x = fiDr^2 ∨ x = fiDs ∨ x = fiDr^2*fiDs) x
  · rintro ⟨e⟩
    let r : fiD4Rot := ⟨fiDr, by change fiReflectionBit fiDr = 1; decide⟩
    have eSq : e r ^ 2 = 1 := Subtype.ext ((by decide : ∀ x : FID4, fiRotationBit x = 1 → x ^ 2 = 1)
      _ (e r).property)
    have rSq : r^2 = 1 := e.injective (by rw [map_pow, map_one, eSq])
    exact (by decide : fiDr^2 ≠ 1) (congrArg (fun x : fiD4Rot => x.val) rSq)

private def fiC4Square : FIC 4 →* FIC 4 where
  toFun a := a ^ 2
  map_one' := one_pow _
  map_mul' a b := mul_pow a b 2

theorem firstIsoC4DoesNotSplitAsKernelTimesImage :
    (fiC4Square.ker : Set (FIC 4)) = {1, fiEven4} ∧
    (fiC4Square.range : Set (FIC 4)) = {1, fiEven4} ∧
    ¬ Nonempty (FIC 4 ≃* (fiC4Square.ker × fiC4Square.range)) := by
  refine ⟨?_, ?_, ?_⟩
  · ext x
    change fiC4Square x = 1 ↔ x ∈ ({1, fiEven4} : Set (FIC 4))
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    exact (by decide : ∀ x : FIC 4, fiC4Square x = 1 ↔ x = 1 ∨ x = fiEven4) x
  · ext x
    change (∃ y : FIC 4, fiC4Square y = x) ↔ x ∈ ({1, fiEven4} : Set (FIC 4))
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    exact (by decide : ∀ x : FIC 4, (∃ y : FIC 4, fiC4Square y = x) ↔ x = 1 ∨ x = fiEven4) x
  · rintro ⟨e⟩
    have squares (x : fiC4Square.ker × fiC4Square.range) : x ^ 2 = 1 := by
      exact Prod.ext (Subtype.ext x.1.property)
        (Subtype.ext ((by decide : ∀ a : FIC 4, (∃ b : FIC 4, fiC4Square b = a) → a^2 = 1)
          x.2.val x.2.property))
    exact fiOrderFourNoPowerTwo (fiCGenerator 4) (by decide) squares ⟨e.symm⟩

private abbrev FIS3 := Equiv.Perm (Fin 3)
private def fiSignSn (n : ℕ) : Equiv.Perm (Fin n) →* ℤˣ := Equiv.Perm.sign
private def fiSignT : FIS3 := Equiv.swap 0 1
private def fiSignP : FIS3 := fiSignT * Equiv.swap 1 2
private def fiSignUnitsToC2Value (u : ℤˣ) : FIC 2 := if u = 1 then 1 else fiCGenerator 2

private def fiSignUnitsToC2 : ℤˣ →* FIC 2 where
  toFun := fiSignUnitsToC2Value
  map_one' := by decide
  map_mul' a b := by
    rcases Int.units_eq_one_or a with rfl | rfl <;>
      rcases Int.units_eq_one_or b with rfl | rfl <;> decide

private noncomputable def fiUnitsC2 : ℤˣ ≃* FIC 2 := MulEquiv.ofBijective fiSignUnitsToC2 ⟨by
    intro a b eq
    rcases Int.units_eq_one_or a with rfl | rfl <;>
      rcases Int.units_eq_one_or b with rfl | rfl
    · rfl
    · exact (by decide : fiSignUnitsToC2 1 ≠ fiSignUnitsToC2 (-1)) eq |>.elim
    · exact (by decide : fiSignUnitsToC2 (-1) ≠ fiSignUnitsToC2 1) eq |>.elim
    · rfl,
  by
    have cases : ∀ x : FIC 2, x = 1 ∨ x = fiCGenerator 2 := by decide
    intro y
    rcases cases y with rfl | rfl
    · exact ⟨1, map_one _⟩
    · exact ⟨-1, by decide⟩⟩

private theorem fiSignOnto (n : ℕ) (hn : 2 ≤ n) : Function.Surjective (fiSignSn n) := by
  intro u
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact ⟨1, map_one _⟩
  · let i : Fin n := ⟨0, by omega⟩
    let j : Fin n := ⟨1, by omega⟩
    have different : i ≠ j := by
      intro h
      have impossible : (0 : ℕ) = 1 := congrArg Fin.val h
      omega
    exact ⟨Equiv.swap i j, Equiv.Perm.sign_swap different⟩

noncomputable def firstIsoSignQuotient (n : ℕ) (hn : 2 ≤ n) :
    (Equiv.Perm (Fin n)) ⧸ (fiSignSn n).ker ≃* FIC 2 :=
  (firstIsoOntoTarget (fiSignSn n) (fiSignOnto n hn)).trans fiUnitsC2

theorem firstIsoSignKernelAlternating (n : ℕ) :
    (fiSignSn n).ker = alternatingGroup (Fin n) := rfl

theorem firstIsoS3DoesNotSplitAsKernelTimesImage :
    fiSignP ∈ (fiSignSn 3).ker ∧ fiSignSn 3 fiSignT = -1 ∧
    fiSignT * fiSignP ≠ fiSignP * fiSignT ∧
    ¬ Nonempty (FIS3 ≃* ((fiSignSn 3).ker × (fiSignSn 3).range)) := by
  have cycle : fiSignP ∈ (fiSignSn 3).ker := (by decide : fiSignSn 3 fiSignP = 1)
  have parity : fiSignSn 3 fiSignT = -1 := by decide
  have noCom : fiSignT * fiSignP ≠ fiSignP * fiSignT := by decide
  refine ⟨cycle, parity, noCom, ?_⟩
  rintro ⟨e⟩
  have commKer (a b : (fiSignSn 3).ker) : a * b = b * a := Subtype.ext
    ((by decide : ∀ a b : FIS3, fiSignSn 3 a = 1 → fiSignSn 3 b = 1 → a*b = b*a) a.val b.val a.property b.property)
  have commIm (a b : (fiSignSn 3).range) : a * b = b * a := Subtype.ext (mul_comm a.val b.val)
  apply noCom
  apply e.injective
  rw [map_mul, map_mul]
  exact Prod.ext (commKer _ _) (commIm _ _)

end OtherFiniteWitnesses
section SmallCyclicAndCircleConsequences

private noncomputable def fiTorsionPoint (n : ℕ) : FIRealCircle := ((1 / (n : ℝ) : ℝ) : FIRealCircle)

theorem firstIsoCircleFiniteOrderIffRational (t : ℝ) :
    IsOfFinAddOrder (t : FIRealCircle) ↔ ∃ q : ℚ, (q : ℝ) = t := by
  rw [AddCircle.isOfFinAddOrder_iff_exists_rat_eq_div]
  simp only [div_one]

theorem firstIsoCircleUniqueSubgroupOfOrder (n : ℕ) (positive : 0 < n) :
    Nat.card (AddSubgroup.zmultiples (fiTorsionPoint n)) = n ∧
    ∀ K : AddSubgroup FIRealCircle, Nat.card K = n → K = AddSubgroup.zmultiples (fiTorsionPoint n) := by
  have pointOrder : addOrderOf (fiTorsionPoint n) = n :=
    AddCircle.addOrderOf_period_div (p := (1 : ℝ)) positive
  have size : Nat.card (AddSubgroup.zmultiples (fiTorsionPoint n)) = n :=
    (Nat.card_zmultiples _).trans pointOrder
  refine ⟨size, ?_⟩
  intro K hK
  have le : K ≤ AddSubgroup.zmultiples (fiTorsionPoint n) := by
    intro x hx
    have ann : n • x = 0 := by
      let xK : K := ⟨x, hx⟩
      have z := card_nsmul_eq_zero' (x := xK)
      rw [hK] at z
      exact congrArg (fun y : K => y.val) z
    obtain ⟨m, _, hm⟩ := (AddCircle.nsmul_eq_zero_iff positive).mp ann
    apply AddSubgroup.mem_zmultiples_iff.mpr
    refine ⟨m, ?_⟩
    rw [show (m : ℤ) • fiTorsionPoint n = (((m : ℝ) / n : ℝ) : FIRealCircle) by
      unfold fiTorsionPoint
      rw [← AddCircle.coe_zsmul]
      congr 1
      rw [zsmul_eq_mul, mul_one_div, Int.cast_natCast]]
    simpa only [mul_one] using hm
  let : Finite (AddSubgroup.zmultiples (fiTorsionPoint n)) :=
    Nat.finite_of_card_ne_zero (size.trans_ne positive.ne')
  exact AddSubgroup.eq_of_le_of_card_ge le (by rw [hK, size])

theorem firstIsoCircleRepresentativeGoesToNthRoot (n k : ℕ) (positive : 0 < n) :
    ((fiWindingCircle 1 (Multiplicative.ofAdd ((k : ℝ) / n)) : Circle) : ℂ) =
      Complex.exp ((↑(2 * Real.pi * ((k : ℝ) / n)) : ℂ) * Complex.I) ∧
    (fiWindingCircle 1 (Multiplicative.ofAdd ((k : ℝ) / n))) ^ n = 1 := by
  constructor
  · change (Circle.exp (2 * Real.pi * (((k : ℝ) / n) / 1)) : ℂ) = _
    rw [div_one, Circle.coe_exp]
  · rw [← map_pow]
    have pow : (Multiplicative.ofAdd ((k : ℝ) / n) : FIRealAdd)^n = Multiplicative.ofAdd (k : ℝ) := by
      change Multiplicative.ofAdd (n • ((k : ℝ) / n)) = Multiplicative.ofAdd (k : ℝ)
      congr 1
      rw [nsmul_eq_mul, mul_div_cancel₀ _ (by exact_mod_cast positive.ne')]
    rw [pow, fiWindKernel 1 one_ne_zero, AddSubgroup.mem_zmultiples_iff]
    exact ⟨k, by simp [zsmul_eq_mul]⟩

theorem firstIsoIsomorphicIntegerSubgroupsDistinctQuotients :
    Nonempty (AddSubgroup.zmultiples (2 : ℤ) ≃+ AddSubgroup.zmultiples (3 : ℤ)) ∧
    Nat.card (fiZQuot 2) = 2 ∧ Nat.card (fiZQuot 3) = 3 ∧
    ¬ Nonempty (fiZQuot 2 ≃+ fiZQuot 3) := by
  have two : Nat.card (fiZQuot 2) = 2 :=
    (Nat.card_congr (Int.quotientZMultiplesNatEquivZMod 2).toEquiv).trans (Nat.card_zmod 2)
  have three : Nat.card (fiZQuot 3) = 3 :=
    (Nat.card_congr (Int.quotientZMultiplesNatEquivZMod 3).toEquiv).trans (Nat.card_zmod 3)
  refine ⟨⟨(AddSubgroup.zmultiplesEquivInt (by decide : (2 : ℤ) ≠ 0)).trans
    (AddSubgroup.zmultiplesEquivInt (by decide : (3 : ℤ) ≠ 0)).symm⟩, two, three, ?_⟩
  rintro ⟨e⟩
  have same := Nat.card_congr e.toEquiv
  rw [two, three] at same
  omega

theorem firstIsoCountingCyclicConcrete :
    Nat.card (FIC 4 →* Equiv.Perm (Fin 3)) = 4 ∧
    Nat.card (FIC 6 →* FIC 4) = 2 := by
  exact ⟨MapsFromCyclic.mapsFromCyclicC4Opening.2.1, MapsFromCyclic.mapsEx01PossibleGeneratorImages.2.2.1⟩

end SmallCyclicAndCircleConsequences

end

section

section FirstIsoExercises01And08

open Matrix

/-- Exercise 1 realises any desired determinant by the indicated diagonal matrix. -/
theorem firstIsoEx01DiagonalDeterminant {K : Type*} [Field K] (n : ℕ) (u : Kˣ) :
    ∃ A : GL (Fin (n + 1)) K, GeneralLinearGroup.det A = u ∧
      (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) =
        Matrix.diagonal (fun j => if j = 0 then u.val else 1) := by
  let d : Fin (n + 1) → K := fun j => if j = 0 then u.val else 1
  let D := Matrix.diagonal d
  have detD : D.det = u.val := by
    rw [Matrix.det_diagonal, Finset.prod_eq_single (0 : Fin (n + 1))]
    · simp [d]
    · intro b _ b0
      simp [d, b0]
    · simp
  have nonzero : D.det ≠ 0 := detD ▸ u.ne_zero
  let A := GeneralLinearGroup.mkOfDetNeZero D nonzero
  refine ⟨A, ?_, rfl⟩
  apply Units.ext
  exact detD

private theorem firstIsoEx01DetSurj {K : Type*} [Field K] (n : ℕ) :
    Function.Surjective (GeneralLinearGroup.det : GL (Fin (n + 1)) K →* Kˣ) :=
  fun u => let ⟨A, h, _⟩ := firstIsoEx01DiagonalDeterminant n u; ⟨A, h⟩

private abbrev firstIsoEx01Special {K : Type*} [Field K] (n : ℕ) :=
  (SpecialLinearGroup.toGL : SpecialLinearGroup (Fin (n + 1)) K →* GL (Fin (n + 1)) K).range

theorem firstIsoEx01SpecialIsNormal (n : ℕ) :
    (firstIsoEx01Special (K := ℝ) n).Normal := by
  rw [firstIsoEx01Special, SpecialLinearGroup.range_toGL_eq_ker_det]
  infer_instance

noncomputable def firstIsoEx01RealQuotient (n : ℕ) [((firstIsoEx01Special (K := ℝ) n)).Normal] :
    GL (Fin (n + 1)) ℝ ⧸ firstIsoEx01Special n ≃* ℝˣ :=
  (QuotientGroup.quotientMulEquivOfEq SpecialLinearGroup.range_toGL_eq_ker_det).trans
    (firstIsoOntoTarget _ (firstIsoEx01DetSurj n))

theorem firstIsoEx01RealQuotient_apply (n : ℕ) [((firstIsoEx01Special (K := ℝ) n)).Normal]
    (A : GL (Fin (n + 1)) ℝ) :
    firstIsoEx01RealQuotient n (A : GL (Fin (n + 1)) ℝ ⧸ firstIsoEx01Special n) =
      GeneralLinearGroup.det A := rfl

theorem firstIsoEx01DeterminantOneCount (p : ℕ) [prime : Fact p.Prime]
    (glCount : Nat.card (GL (Fin 2) (ZMod p)) = (p ^ 2 - 1) * (p ^ 2 - p)) :
    Nat.card (firstIsoEx01Special (K := ZMod p) 1) = p * (p ^ 2 - 1) := by
  let det : GL (Fin 2) (ZMod p) →* (ZMod p)ˣ := GeneralLinearGroup.det
  have onto := firstIsoEx01DetSurj (K := ZMod p) 1
  have codomain : Nat.card ((ZMod p)ˣ) = p - 1 := by rw [Nat.card_units, Nat.card_zmod]
  have quotient : Nat.card (GL (Fin 2) (ZMod p) ⧸ det.ker) = p - 1 :=
    (Nat.card_congr (firstIsoOntoTarget det onto).toEquiv).trans codomain
  have factors := det.ker.index_mul_card
  rw [Subgroup.index_eq_card, quotient, glCount] at factors
  have pPos := prime.out.one_lt
  have divisorPos : 0 < p - 1 := by omega
  have square : p ^ 2 - p = p * (p - 1) := by
    rw [Nat.mul_sub, mul_one, pow_two]
  have equation : (p - 1) * Nat.card det.ker = (p - 1) * (p * (p ^ 2 - 1)) := by
    rw [factors, square]
    ac_rfl
  change Nat.card (SpecialLinearGroup.toGL (n := Fin 2) (R := ZMod p)).range = _
  rw [SpecialLinearGroup.range_toGL_eq_ker_det]
  exact Nat.eq_of_mul_eq_mul_left divisorPos equation

theorem firstIsoEx01CountForThree (glCount : Nat.card (GL (Fin 2) (ZMod 3)) = 48) :
    Nat.card (firstIsoEx01Special (K := ZMod 3) 1) = 24 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact firstIsoEx01DeterminantOneCount 3 glCount

variable {G H : Type*} [Group G] [Group H]

/-- Exercise 8 applies the universal property to the composite with the target projection. -/
theorem firstIsoEx08ByComposite (f : G →* H) (N : Subgroup G) (M : Subgroup H)
    [N.Normal] [M.Normal] (included : N.map f ≤ M) :
    (∃! g : G ⧸ N → H ⧸ M, ∀ a : G, g a = (f a : H ⧸ M)) ∧
      ∃ g : G ⧸ N →* H ⧸ M, ∀ a : G, g a = (f a : H ⧸ M) := by
  let q := QuotientGroup.mk' M
  let F := q.comp f
  have E (n : G) (hn : n ∈ N) : F n = 1 := by
    change q (f n) = 1
    exact (QuotientGroup.eq_one_iff _).mpr (included (Subgroup.mem_map.mpr ⟨n, hn, rfl⟩))
  have A : N ≤ F.ker := fun n hn => E n hn
  let g := universalInduced N F A
  have Gline (a : G) : g (a : G ⧸ N) = F a := universalInduced_apply N F A a
  have B (a : G) : g (a : G ⧸ N) = (f a : H ⧸ M) := Gline a
  refine ⟨⟨g, B, ?_⟩, ⟨g, B⟩⟩
  intro candidate hc
  exact cosetMapUnique N F candidate g hc Gline

theorem firstIsoEx08IdentityWitness :
    let N := AddSubgroup.zmultiples (2 : ℤ)
    ((0 : ℤ) : ℤ ⧸ N) = ((2 : ℤ) : ℤ ⧸ N) ∧
      AddMonoidHom.id ℤ 0 ≠ AddMonoidHom.id ℤ 2 := by
  dsimp only
  constructor
  · rw [QuotientAddGroup.eq]
    simp
  · decide

end FirstIsoExercises01And08
section FirstIsoExercises02And03

open AddSubgroup

private def firstIsoEx02Triple : ZMod 12 →+ ZMod 12 where
  toFun x := 3 * x
  map_zero' := mul_zero _
  map_add' x y := mul_add _ x y

theorem firstIsoEx02TripleKernelAndImage :
    (firstIsoEx02Triple.ker : Set (ZMod 12)) = (({0, 4, 8} : Finset (ZMod 12)) : Set (ZMod 12)) ∧
    (firstIsoEx02Triple.range : Set (ZMod 12)) = (({0, 3, 6, 9} : Finset (ZMod 12)) : Set (ZMod 12)) := by
  have kernel : ∀ x : ZMod 12, 3 * x = 0 ↔
      (x.val : ZMod 4) = 0 := by decide
  have div4 : ∀ x : ZMod 12, (x.val : ZMod 4) = 0 ↔ x ∈ ({0, 4, 8} : Finset (ZMod 12)) := by decide
  have multiples : ∀ y : ZMod 12, (∃ x : ZMod 12, 3 * x = y) ↔
      y ∈ ({0, 3, 6, 9} : Finset (ZMod 12)) := by decide
  exact ⟨Set.ext (fun x => (kernel x).trans (div4 x)), Set.ext multiples⟩

noncomputable def firstIsoEx02TripleQuotient :
    (ZMod 12 ⧸ firstIsoEx02Triple.ker) ≃+ firstIsoEx02Triple.range :=
  QuotientAddGroup.quotientKerEquivRange firstIsoEx02Triple

theorem firstIsoEx02TripleFibreTable (i : Fin 4) :
    let a : ZMod 12 := i.val
    (firstIsoEx02TripleQuotient (a : ZMod 12 ⧸ firstIsoEx02Triple.ker) : ZMod 12) = 3 * a ∧
    {x : ZMod 12 | firstIsoEx02Triple x = 3 * a} =
      (({a, a + 4, a + 8} : Finset (ZMod 12)) : Set (ZMod 12)) := by
  have lists : ∀ j : Fin 4, ∀ x : ZMod 12, 3 * x = 3 * (j.val : ZMod 12) ↔
      x ∈ ({(j.val : ZMod 12), (j.val : ZMod 12) + 4, (j.val : ZMod 12) + 8} : Finset (ZMod 12)) := by decide
  exact ⟨rfl, Set.ext (lists i)⟩

theorem firstIsoEx02TripleCyclicGenerators :
    AddSubgroup.zmultiples ((1 : ZMod 12) : ZMod 12 ⧸ firstIsoEx02Triple.ker) = ⊤ ∧
      AddSubgroup.zmultiples (⟨3, ⟨1, by decide⟩⟩ : firstIsoEx02Triple.range) = ⊤ := by
  let c : ZMod 12 ⧸ firstIsoEx02Triple.ker := ((1 : ZMod 12) : ZMod 12 ⧸ firstIsoEx02Triple.ker)
  have gen : AddSubgroup.zmultiples c = ⊤ := by
    apply top_unique
    intro q _
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective firstIsoEx02Triple.ker q
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective a
    refine AddSubgroup.mem_zmultiples_iff.mpr ⟨k, ?_⟩
    change k • QuotientAddGroup.mk' firstIsoEx02Triple.ker 1 =
      QuotientAddGroup.mk' firstIsoEx02Triple.ker (k : ZMod 12)
    rw [← map_zsmul, zsmul_eq_mul, mul_one]
  refine ⟨gen, ?_⟩
  have image := congrArg (AddSubgroup.map firstIsoEx02TripleQuotient.toAddMonoidHom) gen
  rw [AddMonoidHom.map_zmultiples, AddSubgroup.map_top] at image
  exact image.trans (AddMonoidHom.range_eq_top.mpr firstIsoEx02TripleQuotient.surjective)

private def firstIsoEx02ResiduePair : ℤ →+ ZMod 4 × ZMod 6 :=
  (Int.castAddHom (ZMod 4)).prod (Int.castAddHom (ZMod 6))

theorem firstIsoEx02ResiduePairKernel :
    firstIsoEx02ResiduePair.ker = zmultiples (12 : ℤ) := by
  ext x
  change (((x : ZMod 4), (x : ZMod 6)) = (0, 0)) ↔ x ∈ zmultiples (12 : ℤ)
  rw [Prod.mk.injEq, ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.intCast_zmod_eq_zero_iff_dvd,
    AddSubgroup.mem_zmultiples_iff]
  simp only [Int.zsmul_eq_mul, dvd_def]
  constructor
  · intro h
    obtain ⟨k, hk⟩ : (12 : ℤ) ∣ x := by omega
    exact ⟨k, (mul_comm k 12).trans hk.symm⟩
  · rintro ⟨k, rfl⟩
    exact ⟨⟨3 * k, by ring⟩, ⟨2 * k, by ring⟩⟩

noncomputable def firstIsoEx02PairQuotient :
    (ℤ ⧸ zmultiples (12 : ℤ)) ≃+ firstIsoEx02ResiduePair.range :=
  (QuotientAddGroup.quotientAddEquivOfEq firstIsoEx02ResiduePairKernel.symm).trans
    (QuotientAddGroup.quotientKerEquivRange firstIsoEx02ResiduePair)

theorem firstIsoEx02PairQuotient_apply (x : ℤ) :
    (firstIsoEx02PairQuotient (x : ℤ ⧸ zmultiples (12 : ℤ)) : ZMod 4 × ZMod 6) =
      ((x : ZMod 4), (x : ZMod 6)) := rfl

private def firstIsoEx02ParityPairs : Finset (ZMod 4 × ZMod 6) :=
  Finset.univ.filter fun p => p.1.val % 2 = p.2.val % 2

theorem firstIsoEx02PairImageCardAndParity :
    Nat.card firstIsoEx02ResiduePair.range = 12 ∧
      (firstIsoEx02ResiduePair.range : Set (ZMod 4 × ZMod 6)) =
        (firstIsoEx02ParityPairs : Set (ZMod 4 × ZMod 6)) := by
  have quotientSize : Nat.card (ℤ ⧸ zmultiples (12 : ℤ)) = 12 := by
    exact (Nat.card_congr (Int.quotientZMultiplesNatEquivZMod 12).toEquiv).trans (Nat.card_zmod 12)
  have rangeSize := (Nat.card_congr firstIsoEx02PairQuotient.symm.toEquiv).trans quotientSize
  refine ⟨rangeSize, ?_⟩
  classical
  let R := (firstIsoEx02ResiduePair.range : Set (ZMod 4 × ZMod 6)).toFinset
  have RCoerce : (R : Set (ZMod 4 × ZMod 6)) = firstIsoEx02ResiduePair.range :=
    Set.coe_toFinset _
  have RCard : R.card = 12 := by
    rw [← Nat.card_eq_finsetCard]
    have eq := congrArg (fun S : Set (ZMod 4 × ZMod 6) => Nat.card S) RCoerce
    exact eq.trans rangeSize
  have subset : R ⊆ firstIsoEx02ParityPairs := by
    intro p hp
    have hp' : p ∈ (R : Set (ZMod 4 × ZMod 6)) := hp
    rw [RCoerce] at hp'
    obtain ⟨x, rfl⟩ := AddMonoidHom.mem_range.mp hp'
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    change (x : ZMod 4).val % 2 = (x : ZMod 6).val % 2
    have parity4 (a : ZMod 4) : (a.val : ZMod 2).val = a.val % 2 := ZMod.val_natCast _ _
    have parity6 (a : ZMod 6) : (a.val : ZMod 2).val = a.val % 2 := ZMod.val_natCast _ _
    have cast4 : (((x : ZMod 4).val : ℕ) : ZMod 2) = (x : ZMod 2) := by
      exact (ZMod.natCast_val (R := ZMod 2) (x : ZMod 4)).trans (ZMod.cast_intCast (by decide : 2 ∣ 4) x)
    have cast6 : (((x : ZMod 6).val : ℕ) : ZMod 2) = (x : ZMod 2) := by
      exact (ZMod.natCast_val (R := ZMod 2) (x : ZMod 6)).trans (ZMod.cast_intCast (by decide : 2 ∣ 6) x)
    rw [← parity4, ← parity6, cast4, cast6]
  have count : firstIsoEx02ParityPairs.card = 2 * 3 + 2 * 3 := by decide
  have eq := Finset.eq_of_subset_of_card_le subset (by rw [RCard, count])
  exact RCoerce.symm.trans (congrArg (fun S : Finset (ZMod 4 × ZMod 6) =>
    (S : Set (ZMod 4 × ZMod 6))) eq)

private def firstIsoEx02Difference : ZMod 4 × ZMod 4 →+ ZMod 4 where
  toFun p := p.1 - p.2
  map_zero' := sub_self _
  map_add' a b := by change (a.1 + b.1) - (a.2 + b.2) = _; abel

theorem firstIsoEx02DifferenceKernelAndOnto :
    (firstIsoEx02Difference.ker : Set (ZMod 4 × ZMod 4)) = {p | p.1 = p.2} ∧
      Function.Surjective firstIsoEx02Difference := by
  refine ⟨Set.ext (fun _ => sub_eq_zero), fun x => ⟨(x, 0), ?_⟩⟩
  change x - 0 = x
  exact sub_zero x

noncomputable def firstIsoEx02DifferenceQuotient :
    ((ZMod 4 × ZMod 4) ⧸ firstIsoEx02Difference.ker) ≃+ ZMod 4 :=
  QuotientAddGroup.quotientKerEquivOfSurjective firstIsoEx02Difference
    firstIsoEx02DifferenceKernelAndOnto.2

theorem firstIsoEx02DifferenceQuotient_apply (a b : ZMod 4) :
    firstIsoEx02DifferenceQuotient
      (((a, b) : ZMod 4 × ZMod 4) : (ZMod 4 × ZMod 4) ⧸ firstIsoEx02Difference.ker) = a - b := rfl

private def firstIsoEx03IntScale (n : ℕ) (c : ℤ) : ℤ →+ ZMod n where
  toFun x := ((c * x : ℤ) : ZMod n)
  map_zero' := by rw [mul_zero, Int.cast_zero]
  map_add' x y := by rw [mul_add, Int.cast_add]

/-- Exercise 3 reduces well-definedness to membership of the generator of the
    subgroup of multiples in the kernel of the integer homomorphism. -/
theorem firstIsoEx03ScaleKernelContainment (m n : ℕ) (c : ℤ) :
    zmultiples (m : ℤ) ≤ (firstIsoEx03IntScale n c).ker ↔ (n : ℤ) ∣ c * m := by
  rw [zmultiples_le, AddMonoidHom.mem_ker, show firstIsoEx03IntScale n c m = ((c * m : ℤ) : ZMod n) by rfl]
  exact ZMod.intCast_zmod_eq_zero_iff_dvd _ _

private def firstIsoEx03Scale (m n : ℕ) (c : ℤ) (period : (n : ℤ) ∣ c * m) :
    ZMod m →+ ZMod n :=
  ZMod.lift m ⟨firstIsoEx03IntScale n c,
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr period⟩

theorem firstIsoEx03Scale_apply (m n : ℕ) (c : ℤ) (period : (n : ℤ) ∣ c * m) (x : ℤ) :
    firstIsoEx03Scale m n c period (x : ZMod m) = ((c * x : ℤ) : ZMod n) :=
  ZMod.lift_coe _ _ _

theorem firstIsoEx03FactorizationCriterion (m n : ℕ) (c : ℤ) :
    (∃ g : ZMod m → ZMod n, ∀ x : ℤ, g (x : ZMod m) = ((c * x : ℤ) : ZMod n)) ↔
      (n : ℤ) ∣ c * m := by
  constructor
  · rintro ⟨g, agree⟩
    have same := agree m
    rw [Int.cast_natCast, ZMod.natCast_self] at same
    have zero := agree 0
    rw [Int.cast_zero, mul_zero, Int.cast_zero] at zero
    have gen : (m : ℤ) ∈ (firstIsoEx03IntScale n c).ker := same.symm.trans zero
    exact (firstIsoEx03ScaleKernelContainment m n c).mp (zmultiples_le.mpr gen)
  · intro h
    exact ⟨firstIsoEx03Scale m n c h, firstIsoEx03Scale_apply m n c h⟩

theorem firstIsoEx03ImageAndKernelByRepresentatives (m n : ℕ) (c : ℤ)
    (period : (n : ℤ) ∣ c * m) :
    (firstIsoEx03Scale m n c period).range = (firstIsoEx03IntScale n c).range ∧
      (firstIsoEx03Scale m n c period).ker =
        (firstIsoEx03IntScale n c).ker.map (Int.castAddHom (ZMod m)) := by
  constructor
  · ext y
    constructor
    · rintro ⟨r, hr⟩
      obtain ⟨x, rfl⟩ := ZMod.intCast_surjective r
      exact ⟨x, (firstIsoEx03Scale_apply m n c period x).symm.trans hr⟩
    · rintro ⟨x, rfl⟩
      exact ⟨x, firstIsoEx03Scale_apply m n c period x⟩
  · ext r
    constructor
    · intro hr
      obtain ⟨x, rfl⟩ := ZMod.intCast_surjective r
      exact ⟨x, (firstIsoEx03Scale_apply m n c period x).symm.trans hr, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact (firstIsoEx03Scale_apply m n c period x).trans hx

private theorem firstIsoEx03ScaleVal (m n : ℕ) [NeZero m] (c : ℤ)
    (period : (n : ℤ) ∣ c * m) (x : ZMod m) :
    firstIsoEx03Scale m n c period x = ((c * (x.val : ℤ) : ℤ) : ZMod n) := by
  conv_lhs => rw [← ZMod.natCast_zmod_val x, ← Int.cast_natCast]
  exact firstIsoEx03Scale_apply m n c period x.val

private theorem firstIsoEx03ScaleTable (m n : ℕ) [NeZero m] (c : ℤ)
    (period : (n : ℤ) ∣ c * m) (K : Finset (ZMod m)) (I : Finset (ZMod n))
    (ker : ∀ x : ZMod m, (((c * (x.val : ℤ) : ℤ) : ZMod n) = 0) ↔ x ∈ K)
    (img : ∀ y : ZMod n, (∃ x : ZMod m, (((c * (x.val : ℤ) : ℤ) : ZMod n) = y)) ↔ y ∈ I) :
    ((firstIsoEx03Scale m n c period).ker : Set (ZMod m)) = K ∧
      ((firstIsoEx03Scale m n c period).range : Set (ZMod n)) = I := by
  exact ⟨Set.ext (fun x => by
      change firstIsoEx03Scale m n c period x = 0 ↔ x ∈ K
      rw [firstIsoEx03ScaleVal, ker]),
    Set.ext (fun y => by
      change (∃ x, firstIsoEx03Scale m n c period x = y) ↔ y ∈ I
      simpa only [firstIsoEx03ScaleVal] using img y)⟩

theorem firstIsoEx03CasesA_C_D :
    let a := firstIsoEx03Scale 10 5 1 (by decide)
    let c := firstIsoEx03Scale 5 10 2 (by decide)
    let d := firstIsoEx03Scale 6 9 3 (by decide)
    (a.ker : Set (ZMod 10)) = (({0, 5} : Finset (ZMod 10)) : Set (ZMod 10)) ∧
      (a.range : Set (ZMod 5)) = (Finset.univ : Finset (ZMod 5)) ∧
      (c.ker : Set (ZMod 5)) = (({0} : Finset (ZMod 5)) : Set (ZMod 5)) ∧
      (c.range : Set (ZMod 10)) = (({0, 2, 4, 6, 8} : Finset (ZMod 10)) : Set (ZMod 10)) ∧
      (d.ker : Set (ZMod 6)) = (({0, 3} : Finset (ZMod 6)) : Set (ZMod 6)) ∧
      (d.range : Set (ZMod 9)) = (({0, 3, 6} : Finset (ZMod 9)) : Set (ZMod 9)) := by
  obtain ⟨aK, aI⟩ := firstIsoEx03ScaleTable 10 5 1 (by decide) {0, 5} Finset.univ
    (by decide) (by decide)
  obtain ⟨cK, cI⟩ := firstIsoEx03ScaleTable 5 10 2 (by decide) {0} {0, 2, 4, 6, 8}
    (by decide) (by decide)
  obtain ⟨dK, dI⟩ := firstIsoEx03ScaleTable 6 9 3 (by decide) {0, 3} {0, 3, 6}
    (by decide) (by decide)
  exact ⟨aK, aI, cK, cI, dK, dI⟩

theorem firstIsoEx03CasesB_E :
    (0 : ZMod 5) = 5 ∧ (0 : ZMod 10) ≠ 5 ∧
      (0 : ZMod 6) = 6 ∧ (2 * 6 : ZMod 9) = 3 ∧ (0 : ZMod 9) ≠ 3 ∧
      ¬ (∃ g : ZMod 5 → ZMod 10, ∀ x : ℤ, g (x : ZMod 5) = (x : ZMod 10)) ∧
      ¬ (∃ g : ZMod 6 → ZMod 9, ∀ x : ℤ, g (x : ZMod 6) = ((2 * x : ℤ) : ZMod 9)) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩
  · have notDvd : ¬ (10 : ℤ) ∣ 1 * 5 := by decide
    simpa only [one_mul] using (mt (firstIsoEx03FactorizationCriterion 5 10 1).mp notDvd)
  · exact mt (firstIsoEx03FactorizationCriterion 6 9 2).mp (by decide)

end FirstIsoExercises02And03
section FirstIsoExercises04And05

open Subgroup
open Arche.Lessons.Cosets.NormalSubgroups

private theorem firstIsoExIndexCard {G : Type*} [Group G] [Finite G] (N : Subgroup G) :
    Nat.card (G ⧸ N) = Nat.card G / Nat.card N :=
  N.index_eq_card_div

private theorem firstIsoExRangeCardProduct {G H : Type*} [Group G] [Group H] (f : G →* H) :
    Nat.card G = Nat.card f.range * Nat.card f.ker := by
  calc
    Nat.card G = Nat.card (G ⧸ f.ker) * Nat.card f.ker := f.ker.index_mul_card.symm
    _ = Nat.card f.range * Nat.card f.ker :=
      congrArg (· * Nat.card f.ker) (Nat.card_congr (firstIsoByChecking f).toEquiv)

theorem firstIsoEx04SurjectiveOrderDivides {G H : Type*} [Group G] [Group H]
    (f : G →* H) (onto : Function.Surjective f) : Nat.card H ∣ Nat.card G := by
  have card : Nat.card f.range = Nat.card H :=
    (Nat.card_congr (firstIsoByChecking f).symm.toEquiv).trans
      (Nat.card_congr (firstIsoOntoTarget f onto).toEquiv)
  rw [firstIsoExRangeCardProduct f, card]
  exact dvd_mul_right _ _

noncomputable def firstIsoEx04SameKernelRangeEquiv {G H H' : Type*}
    [Group G] [Group H] [Group H'] (f : G →* H) (f' : G →* H') (same : f.ker = f'.ker) :
    f.range ≃* f'.range :=
  (firstIsoByChecking f).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq same).trans (firstIsoByChecking f'))

theorem firstIsoEx04PostcomposeAutomorphism {G H : Type*} [Group G] [Group H]
    (f f' : G →* H) (sameKernel : f.ker = f'.ker) (sameImage : f.range = f'.range) :
    ∃ α : f.range ≃* f.range, ∀ a : G, (α (f.rangeRestrict a) : H) = f' a := by
  refine ⟨(firstIsoEx04SameKernelRangeEquiv f f' sameKernel).trans
    (MulEquiv.subgroupCongr sameImage.symm), fun a => ?_⟩
  have hg : f.rangeRestrict a = firstIsoByChecking f (a : G ⧸ f.ker) :=
    Subtype.ext (firstIsoByChecking_apply f a).symm
  rw [hg]
  change ((firstIsoByChecking f')
    ((QuotientGroup.quotientMulEquivOfEq sameKernel)
      ((firstIsoByChecking f).symm ((firstIsoByChecking f) (a : G ⧸ f.ker)))) : H) = f' a
  rw [MulEquiv.symm_apply_apply]
  exact firstIsoByChecking_apply f' a

private abbrev FirstIsoExC3 := Multiplicative (ZMod 3)

theorem firstIsoEx04IdentityVersusInverse :
    let f := MonoidHom.id FirstIsoExC3
    let f' := (invMonoidHom : FirstIsoExC3 →* FirstIsoExC3)
    f.ker = ⊥ ∧ f'.ker = ⊥ ∧ f.range = ⊤ ∧ f'.range = ⊤ ∧ f ≠ f' := by
  dsimp only
  refine ⟨(MonoidHom.ker_eq_bot_iff _).mpr Function.injective_id,
    (MonoidHom.ker_eq_bot_iff _).mpr inv_injective,
    MonoidHom.range_eq_top.mpr Function.surjective_id,
    MonoidHom.range_eq_top.mpr inv_surjective, ?_⟩
  intro eq
  have atGenerator := DFunLike.congr_fun eq (Multiplicative.ofAdd (1 : ZMod 3))
  exact (by decide : (Multiplicative.ofAdd (1 : ZMod 3)) ≠
    (Multiplicative.ofAdd (1 : ZMod 3))⁻¹) atGenerator

private abbrev FirstIsoExS3 := Equiv.Perm (Fin 3)
private def firstIsoExS3t12 : FirstIsoExS3 := Equiv.swap 0 1
private def firstIsoExS3t13 : FirstIsoExS3 := Equiv.swap 0 2
private def firstIsoExS3t23 : FirstIsoExS3 := Equiv.swap 1 2
private def firstIsoExS3Cycle : FirstIsoExS3 := firstIsoExS3t12 * firstIsoExS3t23
private abbrev firstIsoExS3A3 := alternatingGroup (Fin 3)
private def firstIsoExS3A3Set : Finset FirstIsoExS3 := {1, firstIsoExS3Cycle, firstIsoExS3Cycle⁻¹}

private theorem firstIsoExS3A3Carrier : (firstIsoExS3A3 : Set FirstIsoExS3) = firstIsoExS3A3Set := by
  ext x
  have tab : ∀ a : FirstIsoExS3, Equiv.Perm.sign a = 1 ↔ a ∈ firstIsoExS3A3Set := by decide
  exact Equiv.Perm.mem_alternatingGroup.trans (tab x)

private theorem firstIsoExCardOfCarrier {G : Type*} [Group G] (N : Subgroup G)
    (S : Finset G) (eq : (N : Set G) = S) : Nat.card N = S.card := by
  change Nat.card (↑(N : Set G)) = _
  rw [eq]
  exact Nat.card_eq_finsetCard S

private theorem firstIsoExS3NormalList (N : Subgroup FirstIsoExS3) :
    N.Normal ↔ N = ⊥ ∨ N = firstIsoExS3A3 ∨ N = ⊤ := by
  obtain ⟨S, _, carrier, criteria⟩ := exercise01NormalSymmetricThree N
  change N.Normal ↔ S ∈ ({{1}, firstIsoExS3A3Set, Finset.univ} : Finset (Finset FirstIsoExS3)) at criteria
  constructor
  · intro hn
    have mem := criteria.mp hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at mem
    rcases mem with e | e | e
    · exact Or.inl (SetLike.coe_injective (by rw [carrier, e, Subgroup.coe_bot, Finset.coe_singleton]))
    · exact Or.inr (Or.inl (SetLike.coe_injective (by rw [carrier, e, firstIsoExS3A3Carrier])))
    · exact Or.inr (Or.inr (SetLike.coe_injective (by rw [carrier, e, Subgroup.coe_top, Finset.coe_univ])))
  · rintro (rfl | rfl | rfl) <;> infer_instance

private theorem firstIsoExS3Card : Nat.card FirstIsoExS3 = 6 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  decide

private theorem firstIsoExS3A3Card : Nat.card firstIsoExS3A3 = 3 :=
  (firstIsoExCardOfCarrier _ _ firstIsoExS3A3Carrier).trans (by decide)

theorem firstIsoEx04S3SubgroupNotQuotient :
    Nonempty (firstIsoExS3A3 ≃* FirstIsoExC3) ∧
      (∀ (N : Subgroup FirstIsoExS3) [N.Normal], IsEmpty ((FirstIsoExS3 ⧸ N) ≃* FirstIsoExC3)) := by
  have three : Nat.card FirstIsoExC3 = 3 := Nat.card_zmod 3
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  refine ⟨⟨mulEquivOfPrimeCardEq firstIsoExS3A3Card three⟩, ?_⟩
  intro N normal
  constructor
  intro e
  have eq := (Nat.card_congr e.toEquiv).trans three
  rcases (firstIsoExS3NormalList N).mp normal with rfl | rfl | rfl
  · rw [firstIsoExIndexCard, firstIsoExS3Card, Subgroup.card_bot] at eq
    exact (by decide : 6 / 1 ≠ (3 : ℕ)) eq
  · rw [firstIsoExIndexCard, firstIsoExS3Card, firstIsoExS3A3Card] at eq
    exact (by decide : 6 / 3 ≠ (3 : ℕ)) eq
  · rw [firstIsoExIndexCard, firstIsoExS3Card, Subgroup.card_top, firstIsoExS3Card] at eq
    exact (by decide : 6 / 6 ≠ (3 : ℕ)) eq

theorem firstIsoEx04S3TranspositionConjugates :
    firstIsoExS3t13 * firstIsoExS3t12 * firstIsoExS3t13⁻¹ = firstIsoExS3t23 ∧
      firstIsoExS3t23 ∉ zpowers firstIsoExS3t12 := by
  refine ⟨by decide, ?_⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [mem_zpowers_iff_mem_range_orderOf, orderOf_eq_prime (p := 2)
    (by decide : firstIsoExS3t12 ^ 2 = 1) (by decide : firstIsoExS3t12 ≠ 1)]
  decide

theorem firstIsoEx04SameOrderQuotient {G : Type*} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] (e : (G ⧸ N) ≃* G) : N = ⊥ := by
  have eq := Nat.card_congr e.toEquiv
  have pos : 0 < Nat.card G := Nat.card_pos
  have product := N.index_mul_card
  rw [Subgroup.index_eq_card, eq] at product
  apply (Subgroup.eq_bot_iff_card N).mpr
  exact Nat.eq_of_mul_eq_mul_left pos (product.trans (mul_one _).symm)

private abbrev FirstIsoExD4 := DihedralGroup 4
private def firstIsoExD4r : FirstIsoExD4 := DihedralGroup.r 1
private def firstIsoExD4s : FirstIsoExD4 := DihedralGroup.sr 0

/-- Corners are numbered 0–3 in Lean. In Mathlib's notation sr i is s times r^i. -/
private def firstIsoExCornerAction : FirstIsoExD4 → ZMod 4 → ZMod 4
  | .r i => fun x => i + x
  | .sr i => fun x => -(i + x)

private def firstIsoExD4Diagonal : Finset (ZMod 4) := {0, 2}
private def firstIsoExD4SecondDiagonal : Finset (ZMod 4) := {1, 3}
private def firstIsoExD4Edge : Finset (ZMod 4) := {0, 1}
private def firstIsoExD4SameEdges : Finset (Finset (ZMod 4)) := {{0, 1}, {2, 3}}
private def firstIsoExD4OppositeEdges : Finset (Finset (ZMod 4)) := {{1, 2}, {3, 0}}

private def firstIsoExD4Delta (a : FirstIsoExD4) : ℤˣ :=
  if firstIsoExD4Diagonal.image (firstIsoExCornerAction a) = firstIsoExD4Diagonal then 1 else -1

private def firstIsoExD4Mu (a : FirstIsoExD4) : ℤˣ :=
  if firstIsoExD4Edge.image (firstIsoExCornerAction a) ∈ firstIsoExD4SameEdges then 1 else -1

theorem firstIsoEx05CornerImages :
    firstIsoExD4Diagonal.image (firstIsoExCornerAction firstIsoExD4r) = {1, 3} ∧
    firstIsoExD4Edge.image (firstIsoExCornerAction firstIsoExD4r) = {1, 2} ∧
    firstIsoExD4Diagonal.image (firstIsoExCornerAction firstIsoExD4s) = {0, 2} ∧
    firstIsoExD4Edge.image (firstIsoExCornerAction firstIsoExD4s) = {0, 3} ∧
    firstIsoExD4Diagonal.image (firstIsoExCornerAction (firstIsoExD4r ^ 2)) = {0, 2} ∧
    firstIsoExD4Edge.image (firstIsoExCornerAction (firstIsoExD4r ^ 2)) = {2, 3} ∧
    firstIsoExD4Diagonal.image (firstIsoExCornerAction (firstIsoExD4r * firstIsoExD4s)) = {1, 3} ∧
    firstIsoExD4Edge.image (firstIsoExCornerAction (firstIsoExD4r * firstIsoExD4s)) = {0, 1} := by
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

private theorem firstIsoEx05DeltaAndMuProduct :
    ∀ a b : FirstIsoExD4,
      firstIsoExD4Delta (a * b) = firstIsoExD4Delta a * firstIsoExD4Delta b ∧
      firstIsoExD4Mu (a * b) = firstIsoExD4Mu a * firstIsoExD4Mu b := by decide

private def firstIsoExD4F : FirstIsoExD4 →* ℤˣ × ℤˣ where
  toFun a := (firstIsoExD4Delta a, firstIsoExD4Mu a)
  map_one' := by decide
  map_mul' a b := Prod.ext (firstIsoEx05DeltaAndMuProduct a b).1 (firstIsoEx05DeltaAndMuProduct a b).2

theorem firstIsoEx05D4FourValues :
    firstIsoExD4F firstIsoExD4r = (-1, -1) ∧
      firstIsoExD4F firstIsoExD4s = (1, -1) ∧
      firstIsoExD4F (firstIsoExD4r ^ 2) = (1, 1) ∧
      firstIsoExD4F (firstIsoExD4r * firstIsoExD4s) = (-1, 1) := by
  exact ⟨by decide, by decide, by decide, by decide⟩

private theorem firstIsoExD4FOnto : Function.Surjective firstIsoExD4F := by
  rintro ⟨x, y⟩
  obtain ⟨r, s, rr, rs⟩ := firstIsoEx05D4FourValues
  rcases Int.units_eq_one_or x with rfl | rfl <;> rcases Int.units_eq_one_or y with rfl | rfl
  · exact ⟨_, rr⟩
  · exact ⟨_, s⟩
  · exact ⟨_, rs⟩
  · exact ⟨_, r⟩

private theorem firstIsoExSignsCard : Nat.card ℤˣ = 2 := by
  let e : Fin 2 → ℤˣ := ![1, -1]
  have inj : Function.Injective e := by
    have : ∀ i j : Fin 2, e i = e j → i = j := by decide
    exact fun _ _ => this _ _
  have onto : Function.Surjective e := by
    intro x
    rcases Int.units_eq_one_or x with rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  exact (Nat.card_congr (Equiv.ofBijective e ⟨inj, onto⟩).symm).trans (Nat.card_fin 2)

private theorem firstIsoExD4CenterCarrier :
    (center FirstIsoExD4 : Set FirstIsoExD4) = (({1, firstIsoExD4r ^ 2} : Finset FirstIsoExD4) :
      Set FirstIsoExD4) := by
  have tab : ∀ x : FirstIsoExD4, (∀ y : FirstIsoExD4, y * x = x * y) ↔
      x ∈ ({1, firstIsoExD4r ^ 2} : Finset FirstIsoExD4) := by decide
  exact Set.ext fun x => mem_center_iff.trans (tab x)

theorem firstIsoEx05KernelFromOrderOfImage :
    firstIsoExD4F.ker = center FirstIsoExD4 ∧ Nat.card firstIsoExD4F.ker = 2 := by
  have rangeCard : Nat.card firstIsoExD4F.range = 4 := by
    rw [MonoidHom.range_eq_top.mpr firstIsoExD4FOnto, Subgroup.card_top, Nat.card_prod, firstIsoExSignsCard]
  have product := firstIsoExRangeCardProduct firstIsoExD4F
  rw [DihedralGroup.nat_card, rangeCard] at product
  have kernelCard : Nat.card firstIsoExD4F.ker = 2 := by omega
  have centerCard : Nat.card (center FirstIsoExD4) = 2 :=
    (firstIsoExCardOfCarrier _ _ firstIsoExD4CenterCarrier).trans (by decide)
  refine ⟨(Subgroup.eq_of_le_of_card_ge ?_ (by rw [centerCard, kernelCard])).symm, kernelCard⟩
  intro a ha
  change a ∈ (center FirstIsoExD4 : Set FirstIsoExD4) at ha
  rw [firstIsoExD4CenterCarrier] at ha
  have values : a = 1 ∨ a = firstIsoExD4r ^ 2 := by simpa using ha
  rcases values with rfl | rfl
  · exact firstIsoExD4F.ker.one_mem
  · exact firstIsoEx05D4FourValues.2.2.1

noncomputable def firstIsoEx05D4CentralQuotient :
    (FirstIsoExD4 ⧸ center FirstIsoExD4) ≃* (ℤˣ × ℤˣ) :=
  (QuotientGroup.quotientMulEquivOfEq firstIsoEx05KernelFromOrderOfImage.1.symm).trans
    (firstIsoOntoTarget firstIsoExD4F firstIsoExD4FOnto)

theorem firstIsoEx05SignProductIsKleinFour : IsKleinFour (ℤˣ × ℤˣ) := by
  refine ⟨by rw [Nat.card_prod, firstIsoExSignsCard], ?_⟩
  have square (u : ℤˣ) : u ^ 2 = 1 := by rcases Int.units_eq_one_or u with rfl | rfl <;> decide
  have pSquare (u : ℤˣ × ℤˣ) : u ^ 2 = 1 := Prod.ext (square u.1) (square u.2)
  have nonid : ((-1, 1) : ℤˣ × ℤˣ) ≠ 1 := by decide
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have order : orderOf ((-1, 1) : ℤˣ × ℤˣ) = 2 := orderOf_eq_prime (pSquare _) nonid
  exact Nat.dvd_antisymm (Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr pSquare)
    (order ▸ Monoid.order_dvd_exponent ((-1, 1) : ℤˣ × ℤˣ))

end FirstIsoExercises04And05
section FirstIsoExercises06And07

open Subgroup
open Arche.Lessons.Cosets.NormalSubgroups
open Arche.Lessons.Homomorphisms.KernelsAndProjections

private abbrev FirstIsoExC (n : ℕ) := Multiplicative (ZMod n)
private abbrev FirstIsoExV4 := ℤˣ × ℤˣ
private abbrev FirstIsoExQ8 := QuaternionGroup 2
private abbrev FirstIsoExA4 := alternatingGroup (Fin 4)

private def firstIsoExD4NormalCarrier : Fin 6 → Finset FirstIsoExD4 :=
  ![{1}, {1, firstIsoExD4r ^ 2}, {1, firstIsoExD4r, firstIsoExD4r ^ 2, firstIsoExD4r ^ 3},
    {1, firstIsoExD4r ^ 2, firstIsoExD4s, firstIsoExD4r ^ 2 * firstIsoExD4s},
    {1, firstIsoExD4r ^ 2, firstIsoExD4r * firstIsoExD4s, firstIsoExD4r ^ 3 * firstIsoExD4s},
    Finset.univ]

private def firstIsoExD4Normal (i : Fin 6) : Subgroup FirstIsoExD4 :=
  Subgroup.ofDiv (firstIsoExD4NormalCarrier i)
    ⟨1, (by decide : ∀ i, 1 ∈ firstIsoExD4NormalCarrier i) i⟩
    ((by decide : ∀ i, ∀ a ∈ firstIsoExD4NormalCarrier i, ∀ b ∈ firstIsoExD4NormalCarrier i,
      a / b ∈ firstIsoExD4NormalCarrier i) i)

private theorem firstIsoExD4Normals (N : Subgroup FirstIsoExD4) :
    N.Normal ↔ ∃ i : Fin 6, N = firstIsoExD4Normal i := by
  obtain ⟨S, carrier, normal⟩ := exercise02DihedralFourNormal N
  change N.Normal ↔ S ∈
    ({firstIsoExD4NormalCarrier 0, firstIsoExD4NormalCarrier 1, firstIsoExD4NormalCarrier 2,
      firstIsoExD4NormalCarrier 3, firstIsoExD4NormalCarrier 4, firstIsoExD4NormalCarrier 5} :
      Finset (Finset FirstIsoExD4)) at normal
  constructor
  · intro hn
    have mem := normal.mp hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at mem
    have aux (i : Fin 6) (eq : S = firstIsoExD4NormalCarrier i) :
        N = firstIsoExD4Normal i := SetLike.coe_injective (carrier.trans
          (congrArg (fun T : Finset FirstIsoExD4 => (T : Set FirstIsoExD4)) eq))
    rcases mem with e | e | e | e | e | e
    · exact ⟨0, aux 0 e⟩
    · exact ⟨1, aux 1 e⟩
    · exact ⟨2, aux 2 e⟩
    · exact ⟨3, aux 3 e⟩
    · exact ⟨4, aux 4 e⟩
    · exact ⟨5, aux 5 e⟩
  · rintro ⟨i, rfl⟩
    have tab : ∀ i : Fin 6, ∀ a ∈ firstIsoExD4NormalCarrier i, ∀ g : FirstIsoExD4,
        g * a * g⁻¹ ∈ firstIsoExD4NormalCarrier i := by decide
    exact ⟨tab i⟩

private theorem firstIsoExD4NormalCards (i : Fin 6) :
    Nat.card (firstIsoExD4Normal i) = (![1, 2, 4, 4, 4, 8] : Fin 6 → ℕ) i :=
  (firstIsoExCardOfCarrier _ _ rfl).trans
    ((by decide : ∀ i : Fin 6, (firstIsoExD4NormalCarrier i).card = (![1, 2, 4, 4, 4, 8] : Fin 6 → ℕ) i) i)

private theorem firstIsoExD4NormalBot : firstIsoExD4Normal 0 = ⊥ :=
  (Subgroup.eq_bot_iff_card _).mpr (firstIsoExD4NormalCards 0)

private theorem firstIsoExD4NormalCenter : firstIsoExD4Normal 1 = center FirstIsoExD4 :=
  SetLike.coe_injective firstIsoExD4CenterCarrier.symm

private theorem firstIsoExD4NormalTop : firstIsoExD4Normal 5 = ⊤ :=
  (Subgroup.card_eq_iff_eq_top _).mp ((firstIsoExD4NormalCards 5).trans
    (show 8 = Nat.card FirstIsoExD4 from (DihedralGroup.nat_card (n := 4)).symm))

private theorem firstIsoExQuotientKleinOfSquares {G : Type*} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] (card : Nat.card (G ⧸ N) = 4)
    (squares : ∀ x : G, x ^ 2 ∈ N) : IsKleinFour (G ⧸ N) := by
  refine ⟨card, ?_⟩
  have sq (x : G ⧸ N) : x ^ 2 = 1 := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N x
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr (squares g)
  have nt : Nontrivial (G ⧸ N) := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨x, nx⟩ := exists_ne (1 : G ⧸ N)
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have order : orderOf x = 2 := orderOf_eq_prime (sq x) nx
  exact Nat.dvd_antisymm (Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr sq)
    (order ▸ Monoid.order_dvd_exponent x)

private theorem firstIsoExD4CenterQuotientKlein : IsKleinFour (FirstIsoExD4 ⧸ center FirstIsoExD4) := by
  refine firstIsoExQuotientKleinOfSquares _ ?_ ?_
  · rw [firstIsoExIndexCard, DihedralGroup.nat_card, ← firstIsoExD4NormalCenter, firstIsoExD4NormalCards]
    decide
  · intro a
    change a ^ 2 ∈ (center FirstIsoExD4 : Set FirstIsoExD4)
    rw [firstIsoExD4CenterCarrier]
    have squares : ∀ x : FirstIsoExD4, x ^ 2 ∈ ({1, firstIsoExD4r ^ 2} : Finset FirstIsoExD4) := by decide
    exact squares a

private theorem firstIsoExTopQuotientSubsingleton {G : Type*} [Group G] :
    Subsingleton (G ⧸ (⊤ : Subgroup G)) :=
  ⟨fun x y => Quotient.inductionOn₂ x y fun a b => QuotientGroup.eq.mpr (Subgroup.mem_top (a⁻¹ * b))⟩

private theorem firstIsoExQuotientCardOne {G : Type*} [Group G] :
    Nat.card (G ⧸ (⊤ : Subgroup G)) = 1 :=
  Nat.card_eq_one_iff_unique.mpr ⟨firstIsoExTopQuotientSubsingleton, ⟨1⟩⟩

private def firstIsoExTrivialModel {G : Type*} [Group G] : (G ⧸ (⊤ : Subgroup G)) ≃* FirstIsoExC 1 := by
  have : Subsingleton (G ⧸ (⊤ : Subgroup G)) := firstIsoExTopQuotientSubsingleton
  exact
    { toFun := fun _ => 1
      invFun := fun _ => 1
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun _ => Subsingleton.elim _ _
      map_mul' := fun _ _ => Subsingleton.elim _ _ }

private theorem firstIsoExSmallQuotientModel {G : Type*} [Group G] (d : ℕ) [Fact d.Prime]
    (card : Nat.card G = d) : Nonempty (G ≃* FirstIsoExC d) :=
  ⟨mulEquivOfPrimeCardEq card (Nat.card_zmod d)⟩

private theorem firstIsoEx06S3QuotientModels (N : Subgroup FirstIsoExS3) [N.Normal] :
    Nonempty ((FirstIsoExS3 ⧸ N) ≃* FirstIsoExS3) ∨
    Nonempty ((FirstIsoExS3 ⧸ N) ≃* FirstIsoExC 2) ∨
    Nonempty ((FirstIsoExS3 ⧸ N) ≃* FirstIsoExC 1) := by
  rcases (firstIsoExS3NormalList N).mp inferInstance with rfl | rfl | rfl
  · exact Or.inl ⟨QuotientGroup.quotientBot⟩
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact Or.inr (Or.inl (firstIsoExSmallQuotientModel 2 (by
      rw [firstIsoExIndexCard, firstIsoExS3Card, firstIsoExS3A3Card])))
  · exact Or.inr (Or.inr ⟨firstIsoExTrivialModel⟩)

private theorem firstIsoEx06D4QuotientModels (N : Subgroup FirstIsoExD4) [normal : N.Normal] :
    Nonempty ((FirstIsoExD4 ⧸ N) ≃* FirstIsoExD4) ∨
    Nonempty ((FirstIsoExD4 ⧸ N) ≃* FirstIsoExV4) ∨
    Nonempty ((FirstIsoExD4 ⧸ N) ≃* FirstIsoExC 2) ∨
    Nonempty ((FirstIsoExD4 ⧸ N) ≃* FirstIsoExC 1) := by
  obtain ⟨i, rfl⟩ := (firstIsoExD4Normals N).mp normal
  by_cases bot : i = 0
  · subst i
    exact Or.inl ⟨(QuotientGroup.quotientMulEquivOfEq firstIsoExD4NormalBot).trans QuotientGroup.quotientBot⟩
  by_cases cent : i = 1
  · subst i
    have : IsKleinFour (FirstIsoExD4 ⧸ center FirstIsoExD4) := firstIsoExD4CenterQuotientKlein
    have : IsKleinFour FirstIsoExV4 := firstIsoEx05SignProductIsKleinFour
    obtain ⟨iso⟩ := IsKleinFour.nonempty_mulEquiv (G₁ := FirstIsoExD4 ⧸ center FirstIsoExD4) (G₂ := FirstIsoExV4)
    exact Or.inr (Or.inl ⟨(QuotientGroup.quotientMulEquivOfEq firstIsoExD4NormalCenter).trans iso⟩)
  by_cases top : i = 5
  · subst i
    exact Or.inr (Or.inr (Or.inr ⟨(QuotientGroup.quotientMulEquivOfEq firstIsoExD4NormalTop).trans
      firstIsoExTrivialModel⟩))
  have card : Nat.card (FirstIsoExD4 ⧸ firstIsoExD4Normal i) = 2 := by
    rw [firstIsoExIndexCard, DihedralGroup.nat_card, firstIsoExD4NormalCards]
    exact (by decide : ∀ i : Fin 6, i ≠ 0 → i ≠ 1 → i ≠ 5 →
      8 / (![1, 2, 4, 4, 4, 8] : Fin 6 → ℕ) i = 2) i bot cent top
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact Or.inr (Or.inr (Or.inl (firstIsoExSmallQuotientModel 2 card)))

private abbrev firstIsoExQ8i : FirstIsoExQ8 := QuaternionGroup.a 1
private abbrev firstIsoExQ8j : FirstIsoExQ8 := QuaternionGroup.xa 0
private abbrev firstIsoExQ8k := firstIsoExQ8i * firstIsoExQ8j
private abbrev firstIsoExQ8minus : FirstIsoExQ8 := QuaternionGroup.a 2

private theorem firstIsoExQ8CenterQuotientKlein : IsKleinFour (FirstIsoExQ8 ⧸ center FirstIsoExQ8) := by
  have facts := kernelsEx03Q8FourCosetsAndSquares
  refine firstIsoExQuotientKleinOfSquares _ facts.2.1 ?_
  intro x
  apply (QuotientGroup.eq_one_iff (G := FirstIsoExQ8) (x ^ 2)).mp
  change QuotientGroup.mk' (center FirstIsoExQ8) (x ^ 2) = 1
  rw [map_pow]
  exact facts.2.2 _

private theorem firstIsoExQ8OrderFour (a : FirstIsoExQ8) (square : a ^ 2 = firstIsoExQ8minus)
    (fourth : a ^ 4 = 1) : Nat.card (zpowers a) = 4 := by
  have div4 := orderOf_dvd_of_pow_eq_one fourth
  have not2 : ¬ orderOf a ∣ 2 := fun div2 =>
    (by decide : firstIsoExQ8minus ≠ 1) (square.symm.trans (orderOf_dvd_iff_pow_eq_one.mp div2))
  have options : ∀ i : Fin 5, i.val ∣ 4 → ¬ i.val ∣ 2 → i.val = 4 := by decide
  rw [Nat.card_zpowers]
  exact options ⟨orderOf a, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) div4)⟩ div4 not2

private theorem firstIsoEx06Q8QuotientModels (N : Subgroup FirstIsoExQ8) [N.Normal] :
    Nonempty ((FirstIsoExQ8 ⧸ N) ≃* FirstIsoExQ8) ∨
    Nonempty ((FirstIsoExQ8 ⧸ N) ≃* FirstIsoExV4) ∨
    Nonempty ((FirstIsoExQ8 ⧸ N) ≃* FirstIsoExC 2) ∨
    Nonempty ((FirstIsoExQ8 ⧸ N) ≃* FirstIsoExC 1) := by
  have quotient2 (a : FirstIsoExQ8) (card : Nat.card (zpowers a) = 4) [((zpowers a)).Normal] :
      Nonempty ((FirstIsoExQ8 ⧸ zpowers a) ≃* FirstIsoExC 2) := by
    have total : Nat.card FirstIsoExQ8 = 8 := by rw [Nat.card_eq_fintype_card]; decide
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact firstIsoExSmallQuotientModel 2 (by rw [firstIsoExIndexCard, total, card])
  rcases (kernelsEx03Q8AllSixSubgroups N).1 with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨QuotientGroup.quotientBot⟩
  · have : IsKleinFour (FirstIsoExQ8 ⧸ center FirstIsoExQ8) := firstIsoExQ8CenterQuotientKlein
    have : IsKleinFour FirstIsoExV4 := firstIsoEx05SignProductIsKleinFour
    exact Or.inr (Or.inl IsKleinFour.nonempty_mulEquiv)
  · have : (zpowers firstIsoExQ8i).Normal := exercise02QuaternionAllNormal _
    exact Or.inr (Or.inr (Or.inl (quotient2 firstIsoExQ8i (firstIsoExQ8OrderFour _ (by decide) (by decide)))))
  · have : (zpowers firstIsoExQ8j).Normal := exercise02QuaternionAllNormal _
    exact Or.inr (Or.inr (Or.inl (quotient2 firstIsoExQ8j (firstIsoExQ8OrderFour _ (by decide) (by decide)))))
  · have : (zpowers firstIsoExQ8k).Normal := exercise02QuaternionAllNormal _
    exact Or.inr (Or.inr (Or.inl (quotient2 firstIsoExQ8k (firstIsoExQ8OrderFour _ (by decide) (by decide)))))
  · exact Or.inr (Or.inr (Or.inr ⟨firstIsoExTrivialModel⟩))

theorem firstIsoEx06S3Images {H : Type*} [Group H] (f : FirstIsoExS3 →* H) :
    Nonempty (f.range ≃* FirstIsoExS3) ∨ Nonempty (f.range ≃* FirstIsoExC 2) ∨
      Nonempty (f.range ≃* FirstIsoExC 1) := by
  have transfer {X : Type} [Group X] (h : Nonempty ((FirstIsoExS3 ⧸ f.ker) ≃* X)) :
      Nonempty (f.range ≃* X) := h.map ((firstIsoByChecking f).symm.trans)
  rcases firstIsoEx06S3QuotientModels f.ker with h | h | h
  · exact Or.inl (transfer h)
  · exact Or.inr (Or.inl (transfer h))
  · exact Or.inr (Or.inr (transfer h))

theorem firstIsoEx06D4Images {H : Type*} [Group H] (f : FirstIsoExD4 →* H) :
    Nonempty (f.range ≃* FirstIsoExD4) ∨ Nonempty (f.range ≃* FirstIsoExV4) ∨
      Nonempty (f.range ≃* FirstIsoExC 2) ∨ Nonempty (f.range ≃* FirstIsoExC 1) := by
  have transfer {X : Type} [Group X] (h : Nonempty ((FirstIsoExD4 ⧸ f.ker) ≃* X)) :
      Nonempty (f.range ≃* X) := h.map ((firstIsoByChecking f).symm.trans)
  rcases firstIsoEx06D4QuotientModels f.ker with h | h | h | h
  · exact Or.inl (transfer h)
  · exact Or.inr (Or.inl (transfer h))
  · exact Or.inr (Or.inr (Or.inl (transfer h)))
  · exact Or.inr (Or.inr (Or.inr (transfer h)))

theorem firstIsoEx06Q8Images {H : Type*} [Group H] (f : FirstIsoExQ8 →* H) :
    Nonempty (f.range ≃* FirstIsoExQ8) ∨ Nonempty (f.range ≃* FirstIsoExV4) ∨
      Nonempty (f.range ≃* FirstIsoExC 2) ∨ Nonempty (f.range ≃* FirstIsoExC 1) := by
  have transfer {X : Type} [Group X] (h : Nonempty ((FirstIsoExQ8 ⧸ f.ker) ≃* X)) :
      Nonempty (f.range ≃* X) := h.map ((firstIsoByChecking f).symm.trans)
  rcases firstIsoEx06Q8QuotientModels f.ker with h | h | h | h
  · exact Or.inl (transfer h)
  · exact Or.inr (Or.inl (transfer h))
  · exact Or.inr (Or.inr (Or.inl (transfer h)))
  · exact Or.inr (Or.inr (Or.inr (transfer h)))

private theorem firstIsoExTwoOrderCriterion {G : Type*} [Group G] (x : G) :
    orderOf x = 2 ↔ x ≠ 1 ∧ x ^ 2 = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  constructor
  · intro order
    exact ⟨fun h => by rw [h, orderOf_one] at order; contradiction, order ▸ pow_orderOf_eq_one x⟩
  · rintro ⟨h, sq⟩
    exact orderOf_eq_prime sq h

theorem firstIsoEx06D4AndQ8DifferentInvolutionCounts :
    Nat.card {g : FirstIsoExD4 // g ≠ 1 ∧ g ^ 2 = 1} = 5 ∧
    Nat.card {g : FirstIsoExQ8 // g ≠ 1 ∧ g ^ 2 = 1} = 1 ∧
    ¬ Nonempty (FirstIsoExD4 ≃* FirstIsoExQ8) := by
  have d : Nat.card {g : FirstIsoExD4 // g ≠ 1 ∧ g ^ 2 = 1} = 5 := by
    rw [Nat.card_eq_fintype_card]
    decide
  have q : Nat.card {g : FirstIsoExQ8 // g ≠ 1 ∧ g ^ 2 = 1} = 1 := by
    rw [Nat.card_eq_fintype_card]
    decide
  refine ⟨d, q, ?_⟩
  rintro ⟨e⟩
  have congr : ∀ x : FirstIsoExD4, (x ≠ 1 ∧ x ^ 2 = 1) ↔ e x ≠ 1 ∧ (e x) ^ 2 = 1 := by
    intro x
    rw [← firstIsoExTwoOrderCriterion, ← firstIsoExTwoOrderCriterion, MulEquiv.orderOf_eq]
  have equiv : {x : FirstIsoExD4 // x ≠ 1 ∧ x ^ 2 = 1} ≃ {x : FirstIsoExQ8 // x ≠ 1 ∧ x ^ 2 = 1} :=
    e.toEquiv.subtypeEquiv (fun x => congr x)
  have same := Nat.card_congr equiv
  rw [d, q] at same
  contradiction

private def firstIsoExS3Normal (i : Fin 3) : Subgroup FirstIsoExS3 := ![⊥, firstIsoExS3A3, ⊤] i

private theorem firstIsoExS3EnumNormal (i : Fin 3) : (firstIsoExS3Normal i).Normal := by
  fin_cases i
  · exact inferInstanceAs ((⊥ : Subgroup FirstIsoExS3).Normal)
  · exact inferInstanceAs (firstIsoExS3A3.Normal)
  · exact inferInstanceAs ((⊤ : Subgroup FirstIsoExS3).Normal)

private theorem firstIsoExS3EnumCards (i : Fin 3) :
    Nat.card (firstIsoExS3Normal i) = (![1, 3, 6] : Fin 3 → ℕ) i := by
  fin_cases i
  · exact Subgroup.card_bot
  · exact firstIsoExS3A3Card
  · exact Subgroup.card_top.trans firstIsoExS3Card

private theorem firstIsoExS3EnumInjective : Function.Injective firstIsoExS3Normal := by
  intro i j eq
  have h := congrArg (fun N : Subgroup FirstIsoExS3 => Nat.card N) eq
  rw [firstIsoExS3EnumCards, firstIsoExS3EnumCards] at h
  exact (by decide : ∀ i j : Fin 3, (![1, 3, 6] : Fin 3 → ℕ) i =
    (![1, 3, 6] : Fin 3 → ℕ) j → i = j) i j h

private theorem firstIsoExS3EnumComplete (N : Subgroup FirstIsoExS3) (normal : N.Normal) :
    ∃ i : Fin 3, N = firstIsoExS3Normal i := by
  rcases (firstIsoExS3NormalList N).mp normal with rfl | rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩

private theorem firstIsoExD4EnumInjective : Function.Injective firstIsoExD4Normal := by
  intro i j eq
  have coe := congrArg (fun N : Subgroup FirstIsoExD4 => (N : Set FirstIsoExD4)) eq
  have same : firstIsoExD4NormalCarrier i = firstIsoExD4NormalCarrier j := Finset.coe_injective coe
  exact (by decide : ∀ i j : Fin 6, firstIsoExD4NormalCarrier i =
    firstIsoExD4NormalCarrier j → i = j) i j same

private def firstIsoExA4KleinCarrier : Finset (Equiv.Perm (Fin 4)) :=
  {1, Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.swap 0 2 * Equiv.swap 1 3,
    Equiv.swap 0 3 * Equiv.swap 1 2}

private def firstIsoExA4Klein : Subgroup FirstIsoExA4 :=
  (Subgroup.ofDiv firstIsoExA4KleinCarrier ⟨1, by decide⟩
    (by decide : ∀ a ∈ firstIsoExA4KleinCarrier, ∀ b ∈ firstIsoExA4KleinCarrier,
      a / b ∈ firstIsoExA4KleinCarrier)).comap (alternatingGroup (Fin 4)).subtype

private theorem firstIsoExA4NormalList (N : Subgroup FirstIsoExA4) :
    N.Normal ↔ N = ⊥ ∨ N = firstIsoExA4Klein ∨ N = ⊤ :=
  exercise07AlternatingFourNormals N

private theorem firstIsoExA4Card : Nat.card FirstIsoExA4 = 12 := by
  rw [Nat.card_eq_fintype_card]
  decide

private theorem firstIsoExA4KleinCard : Nat.card firstIsoExA4Klein = 4 := by
  let S : Finset FirstIsoExA4 := Finset.univ.filter fun p => p.val ∈ firstIsoExA4KleinCarrier
  have carrier : (firstIsoExA4Klein : Set FirstIsoExA4) = S := by
    ext p
    have : p ∈ S ↔ p.val ∈ firstIsoExA4KleinCarrier := by simp [S]
    exact this.symm
  exact (firstIsoExCardOfCarrier _ S carrier).trans (by decide)

private def firstIsoExA4Normal (i : Fin 3) : Subgroup FirstIsoExA4 := ![⊥, firstIsoExA4Klein, ⊤] i

private theorem firstIsoExA4EnumNormal (i : Fin 3) : (firstIsoExA4Normal i).Normal :=
  (firstIsoExA4NormalList _).mpr (by
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl))

private theorem firstIsoExA4EnumCards (i : Fin 3) :
    Nat.card (firstIsoExA4Normal i) = (![1, 4, 12] : Fin 3 → ℕ) i := by
  fin_cases i
  · exact Subgroup.card_bot
  · exact firstIsoExA4KleinCard
  · exact Subgroup.card_top.trans firstIsoExA4Card

private theorem firstIsoExA4EnumInjective : Function.Injective firstIsoExA4Normal := by
  intro i j eq
  have v := congrArg (fun N : Subgroup FirstIsoExA4 => Nat.card N) eq
  rw [firstIsoExA4EnumCards, firstIsoExA4EnumCards] at v
  exact (by decide : ∀ i j : Fin 3, (![1, 4, 12] : Fin 3 → ℕ) i =
    (![1, 4, 12] : Fin 3 → ℕ) j → i = j) i j v

private theorem firstIsoExA4EnumComplete (N : Subgroup FirstIsoExA4) (normal : N.Normal) :
    ∃ i : Fin 3, N = firstIsoExA4Normal i := by
  rcases (firstIsoExA4NormalList N).mp normal with rfl | rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩

private abbrev FirstIsoExInjectiveHom (G H : Type*) [Group G] [Group H] :=
  {f : G →* H // Function.Injective f}

private theorem firstIsoEx07HomKerProjection {G H : Type*} [Group G] [Group H]
    (N : Subgroup G) [N.Normal] (g : G ⧸ N →* H) (inj : Function.Injective g) :
    (g.comp (QuotientGroup.mk' N)).ker = N := by
  ext x
  change g (QuotientGroup.mk' N x) = 1 ↔ x ∈ N
  rw [← map_one g, inj.eq_iff]
  exact QuotientGroup.eq_one_iff x

private def firstIsoEx07OneKernelBijection {G H : Type*} [Group G] [Group H]
    (N : Subgroup G) [N.Normal] : {f : G →* H // f.ker = N} ≃ FirstIsoExInjectiveHom (G ⧸ N) H where
  toFun f :=
    ⟨universalInduced N f.val f.property.symm.le,
      (universalInducedInjectiveIff N f.val _).mpr f.property.symm⟩
  invFun g :=
    ⟨g.val.comp (QuotientGroup.mk' N), firstIsoEx07HomKerProjection N g.val g.property⟩
  left_inv f := Subtype.ext (MonoidHom.ext fun _ => rfl)
  right_inv g := by
    apply Subtype.ext
    apply MonoidHom.ext
    intro q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N q
    rfl

private noncomputable def firstIsoEx07PartitionByKernel {G H : Type*} [Group G] [Group H]
    {l : ℕ} (N : Fin l → Subgroup G) (inj : Function.Injective N)
    (complete : ∀ A : Subgroup G, A.Normal → ∃ i, A = N i) :
    (G →* H) ≃ (Σ i : Fin l, {f : G →* H // f.ker = N i}) :=
  (Equiv.ofBijective (fun pair : Σ i : Fin l, {f : G →* H // f.ker = N i} => pair.2.val)
    ⟨by
      rintro ⟨i, f, hf⟩ ⟨j, g, hg⟩ eq
      change f = g at eq
      obtain rfl : i = j := inj (hf.symm.trans ((congrArg MonoidHom.ker eq).trans hg))
      cases eq
      rfl,
    by
      intro f
      obtain ⟨i, hi⟩ := complete f.ker inferInstance
      exact ⟨⟨i, ⟨f, hi⟩⟩, rfl⟩⟩).symm

/-- Exercise 7 partitions maps by their exact kernel and applies the universal property on each part. -/
theorem firstIsoEx07SumOfInjectives {G H : Type*} [Group G] [Group H] [Finite G] [Finite H]
    {l : ℕ} (N : Fin l → Subgroup G) [normal : ∀ i, (N i).Normal] (inj : Function.Injective N)
    (complete : ∀ A : Subgroup G, A.Normal → ∃ i, A = N i) :
    Nat.card (G →* H) = ∑ i : Fin l, Nat.card (FirstIsoExInjectiveHom (G ⧸ N i) H) := by
  have : Finite (G →* H) := Finite.of_injective (fun f : G →* H => (f : G → H)) DFunLike.coe_injective
  rw [Nat.card_congr (firstIsoEx07PartitionByKernel N inj complete (H := H)), Nat.card_sigma]
  apply Finset.sum_congr rfl
  intro i _
  exact Nat.card_congr (firstIsoEx07OneKernelBijection (H := H) (N i))

private theorem firstIsoEx07NoInjections {G H : Type*} [Group G] [Group H] [IsCyclic H]
    (noncyclic : ¬ IsCyclic G) : Nat.card (FirstIsoExInjectiveHom G H) = 0 := by
  have : IsEmpty (FirstIsoExInjectiveHom G H) := ⟨fun f => noncyclic (isCyclic_of_injective f.val f.property)⟩
  exact Nat.card_of_isEmpty

private theorem firstIsoEx07TransportCount {G G' H : Type*} [Group G] [Group G'] [Group H]
    (e : G ≃* G') :
    Nat.card (FirstIsoExInjectiveHom G H) = Nat.card (FirstIsoExInjectiveHom G' H) := by
  let equiv : FirstIsoExInjectiveHom G H ≃ FirstIsoExInjectiveHom G' H :=
    { toFun := fun f => ⟨f.val.comp e.symm.toMonoidHom, f.property.comp e.symm.injective⟩
      invFun := fun g => ⟨g.val.comp e.toMonoidHom, g.property.comp e.injective⟩
      left_inv := fun f => Subtype.ext (MonoidHom.ext (fun x => congrArg f.val (e.symm_apply_apply x)))
      right_inv := fun g => Subtype.ext (MonoidHom.ext (fun x => congrArg g.val (e.apply_symm_apply x))) }
  exact Nat.card_congr equiv

private theorem firstIsoEx07CyclicCount {G H : Type*} [Group G] [Group H] [Finite G] [IsCyclic G] :
    Nat.card (FirstIsoExInjectiveHom G H) = Nat.card {x : H // orderOf x = Nat.card G} := by
  open Arche.Lessons.Homomorphisms.MapsFromCyclic in
  obtain ⟨a, ha⟩ := IsCyclic.exists_generator (α := G)
  have gen : zpowers a = ⊤ := top_unique (fun x _ => ha x)
  have card : orderOf a = Nat.card G := orderOf_eq_card_of_zpowers_eq_top gen
  let eval := Arche.Lessons.Homomorphisms.MapsFromCyclic.generatorImageEquiv (H := H) a gen
  have order (f : FirstIsoExInjectiveHom G H) : orderOf (f.val a) = Nat.card G :=
    ((Arche.Lessons.Homomorphisms.MapsFromCyclic.finiteCyclicInjectiveIffImageOrder a gen f.val).mp f.property).trans card
  let encode : FirstIsoExInjectiveHom G H → {x : H // orderOf x = Nat.card G} :=
    fun f => ⟨eval f.val, order f⟩
  apply Nat.card_congr (Equiv.ofBijective encode ⟨?_, ?_⟩)
  · intro f g same
    apply Subtype.ext
    apply eval.injective
    have eq : (f.val a : H) = g.val a :=
      congrArg (fun x : {x : H // orderOf x = Nat.card G} => x.val) same
    exact Subtype.ext eq
  · rintro ⟨x, hx⟩
    let y : {x : H // x ^ orderOf a = 1} := ⟨x, (hx.trans card.symm) ▸ pow_orderOf_eq_one x⟩
    let f := eval.symm y
    have eq : f a = x := congrArg Subtype.val (eval.apply_symm_apply y)
    have inj : Function.Injective f :=
      (Arche.Lessons.Homomorphisms.MapsFromCyclic.finiteCyclicInjectiveIffImageOrder a gen f).mpr
        (eq ▸ (hx.trans card.symm))
    exact ⟨⟨f, inj⟩, Subtype.ext eq⟩

private theorem firstIsoEx07OrderClassByGcd (m d : ℕ) [NeZero m] :
    Nat.card {x : FirstIsoExC m // orderOf x = d} =
      (Finset.univ.filter fun x : ZMod m => m / m.gcd x.val = d).card := by
  let S := Finset.univ.filter fun x : ZMod m => m / m.gcd x.val = d
  have order (x : ZMod m) : orderOf (Multiplicative.ofAdd x) = m / m.gcd x.val := by
    change addOrderOf x = _
    conv_lhs => rw [← ZMod.natCast_zmod_val x]
    exact ZMod.addOrderOf_coe x.val (NeZero.ne m)
  let e : {x : FirstIsoExC m // orderOf x = d} ≃ (↑S : Type) :=
    { toFun := fun x => ⟨x.val.toAdd, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (order _).symm.trans x.property⟩⟩
      invFun := fun x => ⟨Multiplicative.ofAdd x.val, (order _).trans (Finset.mem_filter.mp x.property).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Nat.card_congr e).trans (Nat.card_eq_finsetCard S)

private theorem firstIsoExNonCyclicOfNoncommuting {G : Type*} [Group G] {a b : G}
    (hne : a * b ≠ b * a) : ¬ IsCyclic G :=
  fun _ => hne (IsCyclic.isMulCommutative.is_comm.comm a b)

private theorem firstIsoEx07S3NonCyclic : ¬ IsCyclic FirstIsoExS3 :=
  firstIsoExNonCyclicOfNoncommuting (by decide : firstIsoExS3t12 * firstIsoExS3t23 ≠
    firstIsoExS3t23 * firstIsoExS3t12)

private theorem firstIsoEx07D4NonCyclic : ¬ IsCyclic FirstIsoExD4 :=
  firstIsoExNonCyclicOfNoncommuting (by decide : firstIsoExD4r * firstIsoExD4s ≠
    firstIsoExD4s * firstIsoExD4r)

private theorem firstIsoEx07A4NonCyclic : ¬ IsCyclic FirstIsoExA4 := by
  let a : FirstIsoExA4 := ⟨Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
  let b : FirstIsoExA4 := ⟨Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
  exact firstIsoExNonCyclicOfNoncommuting (by decide : a * b ≠ b * a)

private theorem firstIsoEx07CountPrimeQuotient {G : Type*} [Group G] [Finite G]
    (p m : ℕ) [Fact p.Prime] [NeZero m] (card : Nat.card G = p) :
    Nat.card (FirstIsoExInjectiveHom G (FirstIsoExC m)) =
      (Finset.univ.filter fun x : ZMod m => m / m.gcd x.val = p).card := by
  have : IsCyclic G := isCyclic_of_prime_card card
  rw [firstIsoEx07CyclicCount, card, firstIsoEx07OrderClassByGcd]

private theorem firstIsoEx07CountTrivialQuotient {G : Type*} [Group G] [Finite G]
    (m : ℕ) [NeZero m] (card : Nat.card G = 1) :
    Nat.card (FirstIsoExInjectiveHom G (FirstIsoExC m)) = 1 := by
  have : Subsingleton G := (Nat.card_eq_one_iff_unique.mp card).1
  have : IsCyclic G := isCyclic_of_subsingleton
  rw [firstIsoEx07CyclicCount, card]
  have eq : ∀ x : FirstIsoExC m, orderOf x = 1 ↔ x = 1 := fun _ => orderOf_eq_one_iff
  let base : {x : FirstIsoExC m // orderOf x = 1} := ⟨1, orderOf_one⟩
  have unique (x : {x : FirstIsoExC m // orderOf x = 1}) : x = base :=
    Subtype.ext ((eq x.val).mp x.property)
  exact Nat.card_eq_one_iff_unique.mpr
    ⟨⟨fun x y => (unique x).trans (unique y).symm⟩, ⟨base⟩⟩

theorem firstIsoEx07CountS3 : Nat.card (FirstIsoExS3 →* FirstIsoExC 6) = 2 := by
  have : ∀ i, (firstIsoExS3Normal i).Normal := firstIsoExS3EnumNormal
  have bot : Nat.card (FirstIsoExInjectiveHom (FirstIsoExS3 ⧸ firstIsoExS3Normal 0) (FirstIsoExC 6)) = 0 :=
    (firstIsoEx07TransportCount QuotientGroup.quotientBot).trans (firstIsoEx07NoInjections firstIsoEx07S3NonCyclic)
  have mid : Nat.card (FirstIsoExInjectiveHom (FirstIsoExS3 ⧸ firstIsoExS3Normal 1) (FirstIsoExC 6)) = 1 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rw [firstIsoEx07CountPrimeQuotient 2 6 (by
      rw [firstIsoExIndexCard, firstIsoExS3Card, firstIsoExS3EnumCards]; decide)]
    decide
  have top : Nat.card (FirstIsoExInjectiveHom (FirstIsoExS3 ⧸ firstIsoExS3Normal 2) (FirstIsoExC 6)) = 1 :=
    firstIsoEx07CountTrivialQuotient 6 firstIsoExQuotientCardOne
  rw [firstIsoEx07SumOfInjectives firstIsoExS3Normal firstIsoExS3EnumInjective firstIsoExS3EnumComplete,
    Fin.sum_univ_three, bot, mid, top]

theorem firstIsoEx07CountD4 : Nat.card (FirstIsoExD4 →* FirstIsoExC 4) = 4 := by
  have : ∀ i, (firstIsoExD4Normal i).Normal := fun i => (firstIsoExD4Normals _).mpr ⟨i, rfl⟩
  have rows (i : Fin 6) :
      Nat.card (FirstIsoExInjectiveHom (FirstIsoExD4 ⧸ firstIsoExD4Normal i) (FirstIsoExC 4)) =
        (![0, 0, 1, 1, 1, 1] : Fin 6 → ℕ) i := by
    by_cases bot : i = 0
    · subst i
      exact (firstIsoEx07TransportCount ((QuotientGroup.quotientMulEquivOfEq firstIsoExD4NormalBot).trans
        QuotientGroup.quotientBot)).trans (firstIsoEx07NoInjections firstIsoEx07D4NonCyclic)
    by_cases center : i = 1
    · subst i
      have : IsKleinFour (FirstIsoExD4 ⧸ Subgroup.center FirstIsoExD4) := firstIsoExD4CenterQuotientKlein
      exact (firstIsoEx07TransportCount (QuotientGroup.quotientMulEquivOfEq firstIsoExD4NormalCenter)).trans
        (firstIsoEx07NoInjections IsKleinFour.not_isCyclic)
    by_cases top : i = 5
    · subst i
      exact (firstIsoEx07TransportCount (QuotientGroup.quotientMulEquivOfEq firstIsoExD4NormalTop)).trans
        (firstIsoEx07CountTrivialQuotient 4 firstIsoExQuotientCardOne)
    have size : Nat.card (FirstIsoExD4 ⧸ firstIsoExD4Normal i) = 2 := by
      rw [firstIsoExIndexCard, DihedralGroup.nat_card, firstIsoExD4NormalCards]
      exact (by decide : ∀ i : Fin 6, i ≠ 0 → i ≠ 1 → i ≠ 5 →
        8 / (![1, 2, 4, 4, 4, 8] : Fin 6 → ℕ) i = 2) i bot center top
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rw [firstIsoEx07CountPrimeQuotient 2 4 size]
    exact (by decide : ∀ i : Fin 6, i ≠ 0 → i ≠ 1 → i ≠ 5 →
      (Finset.univ.filter fun x : ZMod 4 => 4 / Nat.gcd 4 x.val = 2).card =
      (![0, 0, 1, 1, 1, 1] : Fin 6 → ℕ) i) i bot center top
  rw [firstIsoEx07SumOfInjectives firstIsoExD4Normal firstIsoExD4EnumInjective
    (fun N h => (firstIsoExD4Normals N).mp h)]
  simp_rw [rows]
  decide

theorem firstIsoEx07CountA4 : Nat.card (FirstIsoExA4 →* FirstIsoExC 6) = 3 := by
  have : ∀ i, (firstIsoExA4Normal i).Normal := firstIsoExA4EnumNormal
  have bot : Nat.card (FirstIsoExInjectiveHom (FirstIsoExA4 ⧸ firstIsoExA4Normal 0) (FirstIsoExC 6)) = 0 :=
    (firstIsoEx07TransportCount QuotientGroup.quotientBot).trans (firstIsoEx07NoInjections firstIsoEx07A4NonCyclic)
  have mid : Nat.card (FirstIsoExInjectiveHom (FirstIsoExA4 ⧸ firstIsoExA4Normal 1) (FirstIsoExC 6)) = 2 := by
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    rw [firstIsoEx07CountPrimeQuotient 3 6 (by
      rw [firstIsoExIndexCard, firstIsoExA4Card, firstIsoExA4EnumCards]; decide)]
    decide
  have top : Nat.card (FirstIsoExInjectiveHom (FirstIsoExA4 ⧸ firstIsoExA4Normal 2) (FirstIsoExC 6)) = 1 :=
    firstIsoEx07CountTrivialQuotient 6 firstIsoExQuotientCardOne
  rw [firstIsoEx07SumOfInjectives firstIsoExA4Normal firstIsoExA4EnumInjective firstIsoExA4EnumComplete,
    Fin.sum_univ_three, bot, mid, top]

end FirstIsoExercises06And07
section FirstIsoExercisesEarlySupplement

open Subgroup

theorem firstIsoEx02TripleImageAndQuotientHaveOrderFour :
    Nat.card firstIsoEx02Triple.range = 4 ∧
    Nat.card (ZMod 12 ⧸ firstIsoEx02Triple.ker) = 4 := by
  have count : Nat.card firstIsoEx02Triple.range = 4 := by
    change Nat.card (↑(firstIsoEx02Triple.range : Set (ZMod 12))) = 4
    rw [firstIsoEx02TripleKernelAndImage.2]
    exact (Nat.card_eq_finsetCard ({0, 3, 6, 9} : Finset (ZMod 12))).trans (by decide)
  exact ⟨count, (Nat.card_congr firstIsoEx02TripleQuotient.toEquiv).trans count⟩

theorem firstIsoEx02ResiduePairIsProper :
    firstIsoEx02ResiduePair.range ≠ ⊤ ∧ Nat.card (ZMod 4 × ZMod 6) = 24 := by
  have total : Nat.card (ZMod 4 × ZMod 6) = 24 := by rw [Nat.card_prod, Nat.card_zmod, Nat.card_zmod]
  refine ⟨?_, total⟩
  intro eq
  have h := firstIsoEx02PairImageCardAndParity.1
  rw [eq, AddSubgroup.card_top, total] at h
  contradiction

theorem firstIsoEx03KernelCongruences (x : ℤ) :
    (firstIsoEx03IntScale 10 2 x = 0 ↔ (5 : ℤ) ∣ x) ∧
    (firstIsoEx03IntScale 9 3 x = 0 ↔ (3 : ℤ) ∣ x) := by
  change (((2 * x : ℤ) : ZMod 10) = 0 ↔ (5 : ℤ) ∣ x) ∧
    (((3 * x : ℤ) : ZMod 9) = 0 ↔ (3 : ℤ) ∣ x)
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.intCast_zmod_eq_zero_iff_dvd]
  omega

theorem firstIsoEx05DiagonalAndEdgePairPreservation :
    (∀ g h : FirstIsoExD4, ∀ x : ZMod 4,
      firstIsoExCornerAction (g * h) x = firstIsoExCornerAction g (firstIsoExCornerAction h x)) ∧
    (∀ g : FirstIsoExD4,
      ({firstIsoExD4Diagonal, firstIsoExD4SecondDiagonal} : Finset (Finset (ZMod 4))).image
        (Finset.image (firstIsoExCornerAction g)) =
        {firstIsoExD4Diagonal, firstIsoExD4SecondDiagonal}) ∧
    (∀ g : FirstIsoExD4,
      ({firstIsoExD4SameEdges, firstIsoExD4OppositeEdges} : Finset (Finset (Finset (ZMod 4)))).image
        (Finset.image (Finset.image (firstIsoExCornerAction g))) =
        {firstIsoExD4SameEdges, firstIsoExD4OppositeEdges}) := by
  exact ⟨by decide, by decide, by decide⟩

private abbrev FirstIsoExActualImage (G H : Type*) [Group G] [Group H] :=
  ∃ f : G →* H, Function.Surjective f

private theorem firstIsoExRealizeQuotient {G H : Type*} [Group G] [Group H] (N : Subgroup G)
    [N.Normal] (e : (G ⧸ N) ≃* H) : FirstIsoExActualImage G H :=
  ⟨e.toMonoidHom.comp (QuotientGroup.mk' N), e.surjective.comp (QuotientGroup.mk'_surjective N)⟩

theorem firstIsoEx06EachModelOccurs :
    (FirstIsoExActualImage FirstIsoExS3 FirstIsoExS3 ∧
      FirstIsoExActualImage FirstIsoExS3 (FirstIsoExC 2) ∧
      FirstIsoExActualImage FirstIsoExS3 (FirstIsoExC 1)) ∧
    (FirstIsoExActualImage FirstIsoExD4 FirstIsoExD4 ∧
      FirstIsoExActualImage FirstIsoExD4 FirstIsoExV4 ∧
      FirstIsoExActualImage FirstIsoExD4 (FirstIsoExC 2) ∧
      FirstIsoExActualImage FirstIsoExD4 (FirstIsoExC 1)) ∧
    (FirstIsoExActualImage FirstIsoExQ8 FirstIsoExQ8 ∧
      FirstIsoExActualImage FirstIsoExQ8 FirstIsoExV4 ∧
      FirstIsoExActualImage FirstIsoExQ8 (FirstIsoExC 2) ∧
      FirstIsoExActualImage FirstIsoExQ8 (FirstIsoExC 1)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have c2model {G : Type} [Group G] (N : Subgroup G) [N.Normal] (card : Nat.card (G ⧸ N) = 2) :
      FirstIsoExActualImage G (FirstIsoExC 2) :=
    firstIsoExRealizeQuotient N (mulEquivOfPrimeCardEq card (Nat.card_zmod 2))
  have r2 : (firstIsoExD4Normal 2).Normal := (firstIsoExD4Normals _).mpr ⟨2, rfl⟩
  have q2 : (zpowers firstIsoExQ8i).Normal := Arche.Lessons.Cosets.NormalSubgroups.exercise02QuaternionAllNormal _
  have : IsKleinFour (FirstIsoExQ8 ⧸ center FirstIsoExQ8) := firstIsoExQ8CenterQuotientKlein
  have : IsKleinFour FirstIsoExV4 := firstIsoEx05SignProductIsKleinFour
  obtain ⟨kleinQ⟩ := IsKleinFour.nonempty_mulEquiv
    (G₁ := FirstIsoExQ8 ⧸ center FirstIsoExQ8) (G₂ := FirstIsoExV4)
  refine ⟨⟨⟨MonoidHom.id _, Function.surjective_id⟩, c2model firstIsoExS3A3 ?_,
    firstIsoExRealizeQuotient ⊤ firstIsoExTrivialModel⟩,
    ⟨⟨MonoidHom.id _, Function.surjective_id⟩, firstIsoExRealizeQuotient _ firstIsoEx05D4CentralQuotient,
      c2model (firstIsoExD4Normal 2) ?_, firstIsoExRealizeQuotient ⊤ firstIsoExTrivialModel⟩,
    ⟨⟨MonoidHom.id _, Function.surjective_id⟩, firstIsoExRealizeQuotient _ kleinQ,
      c2model (zpowers firstIsoExQ8i) ?_, firstIsoExRealizeQuotient ⊤ firstIsoExTrivialModel⟩⟩
  · rw [firstIsoExIndexCard, firstIsoExS3Card, firstIsoExS3A3Card]
  · rw [firstIsoExIndexCard, DihedralGroup.nat_card, firstIsoExD4NormalCards]
    decide
  · have total : Nat.card FirstIsoExQ8 = 8 := by rw [Nat.card_eq_fintype_card]; decide
    rw [firstIsoExIndexCard, total, firstIsoExQ8OrderFour _ (by decide) (by decide)]

end FirstIsoExercisesEarlySupplement

end

section

open Subgroup
open Arche.Lessons.Homomorphisms.KernelsAndProjections

private abbrev FirstIso11C (n : ℕ) := Multiplicative (ZMod n)
private abbrev FirstIso11G := FirstIso11C 4 × FirstIso11C 2
private abbrev FirstIso11V := FirstIso11C 2 × FirstIso11C 2
private abbrev firstIso11a : FirstIso11G := (Multiplicative.ofAdd 1,1)
private abbrev firstIso11n : FirstIso11G := (Multiplicative.ofAdd 2,1)
private abbrev firstIso11m : FirstIso11G := (1,Multiplicative.ofAdd 1)

private def firstIso11PairSubgroup (x : FirstIso11G) (h : x*x=1) : Subgroup FirstIso11G :=
  ofDiv ({1,x} : Finset FirstIso11G) ⟨1,by simp⟩ (by
    intro a ha b hb
    change a ∈ ({1,x} : Finset FirstIso11G) at ha
    change b ∈ ({1,x} : Finset FirstIso11G) at hb
    change a*b⁻¹ ∈ ({1,x} : Finset FirstIso11G)
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb ⊢
    have xi : x⁻¹=x := mul_eq_one_iff_inv_eq.mp h
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [xi,h])

private def firstIso11N := firstIso11PairSubgroup firstIso11n (by decide)
private def firstIso11M := firstIso11PairSubgroup firstIso11m (by decide)

private theorem firstIso11PairSubgroupIsGenerated (x : FirstIso11G) (h : x*x=1) :
    firstIso11PairSubgroup x h = zpowers x := by
  apply le_antisymm
  · intro y hy
    change y ∈ ({1,x} : Finset FirstIso11G) at hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with h | h
    · exact h.symm ▸ (zpowers x).one_mem
    · exact h.symm ▸ mem_zpowers x
  · exact zpowers_le.mpr (by change x ∈ ({1,x} : Finset FirstIso11G); simp)

theorem firstIsoExercise09NamedSubgroups :
    firstIso11N = zpowers firstIso11n ∧ firstIso11M = zpowers firstIso11m ∧
    firstIso11N ≠ firstIso11M := by
  refine ⟨firstIso11PairSubgroupIsGenerated _ _,firstIso11PairSubgroupIsGenerated _ _,?_⟩
  intro eq
  have n : firstIso11n ∈ firstIso11N := (by decide : firstIso11n ∈ ({1,firstIso11n} : Finset _))
  have no : firstIso11n ∉ firstIso11M := (by decide : firstIso11n ∉ ({1,firstIso11m} : Finset _))
  exact no (eq ▸ n)

private noncomputable def firstIso11NtoM : firstIso11N ≃* firstIso11M := by
  let f (x : firstIso11N) : firstIso11M :=
    if x.val=1 then 1 else ⟨firstIso11m,(by decide : firstIso11m ∈ ({1,firstIso11m} : Finset _))⟩
  let g (x : firstIso11M) : firstIso11N :=
    if x.val=1 then 1 else ⟨firstIso11n,(by decide : firstIso11n ∈ ({1,firstIso11n} : Finset _))⟩
  have gN (x : firstIso11N) : x.val=1 ∨ x.val=firstIso11n := by
    have h := x.property
    change x.val ∈ ({1,firstIso11n} : Finset _) at h
    simpa using h
  have gM (x : firstIso11M) : x.val=1 ∨ x.val=firstIso11m := by
    have h := x.property
    change x.val ∈ ({1,firstIso11m} : Finset _) at h
    simpa using h
  let n : firstIso11N := ⟨firstIso11n,(by decide : firstIso11n ∈ ({1,firstIso11n} : Finset _))⟩
  let m : firstIso11M := ⟨firstIso11m,(by decide : firstIso11m ∈ ({1,firstIso11m} : Finset _))⟩
  have pN (x : firstIso11N) : x=1 ∨ x=n := (gN x).imp Subtype.ext Subtype.ext
  have pM (x : firstIso11M) : x=1 ∨ x=m := (gM x).imp Subtype.ext Subtype.ext
  have sqN : n*n=1 := Subtype.ext (by decide : firstIso11n * firstIso11n=1)
  have sqM : m*m=1 := Subtype.ext (by decide : firstIso11m * firstIso11m=1)
  have f1 : f 1=1 := by simp [f]
  have g1 : g 1=1 := by simp [g]
  have fn : f n=m := by dsimp [f,n,m]; rfl
  have gm : g m=n := by dsimp [g,n,m]
  exact
    { toFun := f, invFun := g,
      left_inv := fun x => by rcases pN x with rfl | rfl <;> simp only [f1,g1,fn,gm],
      right_inv := fun x => by rcases pM x with rfl | rfl <;> simp only [g1,f1,gm,fn],
      map_mul' := fun x y => by
        rcases pN x with rfl | rfl <;> rcases pN y with rfl | rfl <;> simp only [one_mul,mul_one,f1,fn,sqN,sqM] }

private def firstIso11Reduce : FirstIso11G →* FirstIso11V :=
  (((ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).toAddMonoidHom.toMultiplicative).comp
    (MonoidHom.fst _ _)).prod (MonoidHom.snd _ _)

private def firstIso11Project : FirstIso11G →* FirstIso11C 4 := MonoidHom.fst _ _

private noncomputable def firstIso11QuotientN : FirstIso11G ⧸ firstIso11N ≃* FirstIso11V := by
  have k : firstIso11N = firstIso11Reduce.ker := by
    ext x
    exact (by decide : ∀ x : FirstIso11G, x ∈ ({1,firstIso11n} : Finset _) ↔ firstIso11Reduce x=1) x
  exact (QuotientGroup.quotientMulEquivOfEq k).trans
    (firstIsoOntoTarget firstIso11Reduce (by decide : ∀ x : FirstIso11V, ∃ y : FirstIso11G, firstIso11Reduce y=x))

private noncomputable def firstIso11QuotientM : FirstIso11G ⧸ firstIso11M ≃* FirstIso11C 4 := by
  have k : firstIso11M = firstIso11Project.ker := by
    ext x
    exact (by decide : ∀ x : FirstIso11G, x ∈ ({1,firstIso11m} : Finset _) ↔ firstIso11Project x=1) x
  exact (QuotientGroup.quotientMulEquivOfEq k).trans
    (firstIsoOntoTarget firstIso11Project (fun x => ⟨(x,1),rfl⟩))

private theorem firstIso11KleinAndCyclicNotIso : ¬ Nonempty (FirstIso11V ≃* FirstIso11C 4) := by
  rintro ⟨e⟩
  let x := Multiplicative.ofAdd (1 : ZMod 4)
  have yes : (e.symm x)^2=1 := (by decide : ∀ y : FirstIso11V, y^2=1) _
  have bad := congrArg e yes
  rw [map_pow,e.apply_symm_apply,map_one] at bad
  exact (by decide : x^2 ≠ 1) bad

theorem firstIsoExercise09Counterexample :
    Nonempty (firstIso11N ≃* firstIso11M) ∧
    (canonicalProjection firstIso11M).ker = firstIso11M ∧
    (canonicalProjection firstIso11M).ker ≠ firstIso11N ∧
    ¬ Nonempty ((FirstIso11G ⧸ firstIso11N) ≃* (FirstIso11G ⧸ firstIso11M)) := by
  refine ⟨⟨firstIso11NtoM⟩,canonicalProjection_kernel _,?_,?_⟩
  · rw [canonicalProjection_kernel]
    exact Ne.symm firstIsoExercise09NamedSubgroups.2.2
  · rintro ⟨e⟩
    exact firstIso11KleinAndCyclicNotIso ⟨firstIso11QuotientN.symm.trans (e.trans firstIso11QuotientM)⟩

noncomputable def firstIsoExercise11AutomorphismQuotient {G : Type*} [Group G]
    (N M : Subgroup G) [N.Normal] [M.Normal] (α : G ≃* G) (image : N.map α.toMonoidHom = M) :
    G ⧸ N ≃* G ⧸ M := by
  let F := (canonicalProjection M).comp α.toMonoidHom
  have onto : Function.Surjective F := (canonicalProjection_surjective M).comp α.surjective
  have ker : F.ker=N := by
    ext x
    change α x ∈ (canonicalProjection M).ker ↔ x ∈ N
    rw [canonicalProjection_kernel,← image]
    exact ⟨fun ⟨y,hy,h⟩ => (α.injective h) ▸ hy,fun hx => ⟨x,hx,rfl⟩⟩
  exact (QuotientGroup.quotientMulEquivOfEq ker.symm).trans (firstIsoOntoTarget F onto)

theorem firstIsoExercise11AutomorphismQuotientFormula {G : Type*} [Group G]
    (N M : Subgroup G) [N.Normal] [M.Normal] (α : G ≃* G) (image : N.map α.toMonoidHom = M) (x : G) :
    firstIsoExercise11AutomorphismQuotient N M α image (x : G ⧸ N) = (α x : G ⧸ M) := rfl

theorem firstIsoExercise11NotAutomorphicByQuotients (α : FirstIso11G ≃* FirstIso11G) :
    α firstIso11n ≠ firstIso11m := by
  intro hit
  have eq : firstIso11N.map α.toMonoidHom = firstIso11M := by
    rw [firstIsoExercise09NamedSubgroups.1,firstIsoExercise09NamedSubgroups.2.1,MonoidHom.map_zpowers]
    rw [show α.toMonoidHom firstIso11n=firstIso11m from hit]
  exact firstIsoExercise09Counterexample.2.2.2 ⟨firstIsoExercise11AutomorphismQuotient _ _ α eq⟩

theorem firstIsoExercise11NotAutomorphicBySquares (α : FirstIso11G ≃* FirstIso11G) :
    α firstIso11n ≠ firstIso11m := by
  intro hit
  have sq : firstIso11a^2=firstIso11n := by decide
  have he := congrArg α sq
  rw [map_pow,hit] at he
  exact (by decide : ∀ x : FirstIso11G, x^2 ≠ firstIso11m) _ he

end

section

open Subgroup
open Arche.Lessons.Homomorphisms.KernelsAndProjections

theorem firstIsoExercise10InducedBijection {G H : Type*} [Group G] [Group H] [Finite H]
    (f : G →* H) (onto : Function.Surjective f) (N : Subgroup G) [N.Normal]
    (inside : N ≤ f.ker) (card : N.index = Nat.card H) :
    Function.Bijective (universalInduced N f inside) ∧ N = f.ker := by
  let g := universalInduced N f inside
  have gOnto : Function.Surjective g := by
    intro h
    obtain ⟨x,hx⟩ := onto h
    exact ⟨(x : G ⧸ N),hx⟩
  have size : Nat.card (G ⧸ N) = Nat.card H := card
  let : Finite (G ⧸ N) := Nat.finite_of_card_ne_zero (size.trans_ne Nat.card_pos.ne')
  have bij : Function.Bijective g := (Nat.bijective_iff_surjective_and_card g).mpr ⟨gOnto,size⟩
  exact ⟨bij,(universalInducedInjectiveIff N f inside).mp bij.1⟩

noncomputable def firstIsoCircleSquare : Circle →* Circle where
  toFun x := x^2
  map_one' := one_pow _
  map_mul' x y := mul_pow x y 2

theorem firstIsoCircleSquareSurjective : Function.Surjective firstIsoCircleSquare := by
  intro z
  obtain ⟨t,rfl⟩ := Circle.exp_surjective z
  refine ⟨Circle.exp (t/2),?_⟩
  change Circle.exp (t/2)^2 = Circle.exp t
  rw [pow_two,← Circle.exp_add]
  congr 1
  ring

theorem firstIsoExercise10InfiniteCounterexample :
    Cardinal.mk (Circle ⧸ (⊥ : Subgroup Circle)) = Cardinal.mk Circle ∧
    Function.Surjective firstIsoCircleSquare ∧
    (⊥ : Subgroup Circle) ≤ firstIsoCircleSquare.ker ∧
    (⊥ : Subgroup Circle) ≠ firstIsoCircleSquare.ker := by
  refine ⟨Cardinal.mk_congr (QuotientGroup.quotientBot.toEquiv),firstIsoCircleSquareSurjective,bot_le,?_⟩
  intro eq
  have mem : (-1 : Circle) ∈ firstIsoCircleSquare.ker := by
    change (-1 : Circle)^2=1
    norm_num
  rw [← eq,Subgroup.mem_bot] at mem
  exact (by norm_num : (-1 : ℂ) ≠ 1) (congrArg (fun z : Circle => (z : ℂ)) mem)

theorem firstIsoExercise12CoprimeIndexContainment {G : Type*} [Group G] [Finite G]
    (N K : Subgroup G) [N.Normal] (coprime : (Nat.card K).Coprime N.index) : K ≤ N := by
  let p := (canonicalProjection N).comp K.subtype
  have d1 := card_range_dvd p
  have d2 : Nat.card p.range ∣ N.index := p.range.card_subgroup_dvd_card
  have singleton : Nat.card p.range = 1 :=
    Nat.dvd_one.mp ((show Nat.gcd (Nat.card K) N.index = 1 from coprime) ▸ Nat.dvd_gcd d1 d2)
  have trivial : p.range = ⊥ := Subgroup.card_eq_one.mp singleton
  intro x hx
  have mem : p ⟨x,hx⟩ ∈ p.range := ⟨_,rfl⟩
  rw [trivial,Subgroup.mem_bot] at mem
  have k : x ∈ (canonicalProjection N).ker := mem
  rwa [canonicalProjection_kernel] at k

theorem firstIsoExercise12OnlySubgroupOfOrder {G : Type*} [Group G] [Finite G]
    (N K : Subgroup G) [N.Normal] (coprime : (Nat.card N).Coprime N.index)
    (size : Nat.card K = Nat.card N) : K = N := by
  apply Subgroup.eq_of_le_of_card_ge (firstIsoExercise12CoprimeIndexContainment N K (size.symm ▸ coprime))
  exact size.symm.le

theorem firstIsoExercise16RationalToFiniteTrivial {H : Type*} [Group H] [Finite H]
    (f : Multiplicative ℚ →* H) (x : Multiplicative ℚ) : f x = 1 := by
  let n := Nat.card H
  have pos : 0 < n := Nat.card_pos
  have nne : (n : ℚ) ≠ 0 := by exact_mod_cast pos.ne'
  let y := Multiplicative.ofAdd (x.toAdd/n)
  have power : y^n = x := by
    apply Multiplicative.toAdd.injective
    change n • (x.toAdd / n) = x.toAdd
    rw [nsmul_eq_mul]
    field_simp
  rw [← power,map_pow]
  exact pow_card_eq_one'

theorem firstIsoExercise16NoProperFiniteIndexRationalSubgroup (N : Subgroup (Multiplicative ℚ))
    [N.FiniteIndex] : N = ⊤ := by
  apply eq_top_iff.mpr
  intro x _
  have hx : x ∈ (canonicalProjection N).ker := firstIsoExercise16RationalToFiniteTrivial _ x
  rwa [canonicalProjection_kernel] at hx

theorem firstIsoExercise16FiniteToIntegersTrivial {G : Type*} [Group G] [Finite G]
    (f : G →* Multiplicative ℤ) (x : G) : f x = 1 := by
  have e := congrArg f (pow_orderOf_eq_one x)
  rw [map_pow,map_one] at e
  have a := congrArg Multiplicative.toAdd e
  change (orderOf x) • (f x).toAdd = 0 at a
  rw [nsmul_eq_mul] at a
  have nonzero : (orderOf x : ℤ) ≠ 0 := by exact_mod_cast (orderOf_pos x).ne'
  exact Multiplicative.toAdd.injective ((mul_eq_zero.mp a).resolve_left nonzero)

end

section

open Subgroup
open Arche.Lessons.Homomorphisms.KernelsAndProjections
open scoped Pointwise

section
variable {G : Type*} [Group G] (M N : Subgroup G) [M.Normal] [N.Normal]

def firstIsoExercise13Diagonal : G →* (G ⧸ M) × (G ⧸ N) :=
  (canonicalProjection M).prod (canonicalProjection N)

theorem firstIsoExercise13DiagonalKernel :
    (firstIsoExercise13Diagonal M N).ker = M ⊓ N := by
  ext x
  change ((x : G ⧸ M),(x : G ⧸ N)) = (1,1) ↔ _
  rw [Prod.mk.injEq,QuotientGroup.eq_one_iff,QuotientGroup.eq_one_iff]
  rfl

noncomputable def firstIsoExercise13Embedding : G ⧸ (M ⊓ N) ≃* (firstIsoExercise13Diagonal M N).range :=
  (QuotientGroup.quotientMulEquivOfEq (firstIsoExercise13DiagonalKernel M N).symm).trans
    (firstIsoByChecking (firstIsoExercise13Diagonal M N))

theorem firstIsoExercise13DiagonalSurjectivity :
    Function.Surjective (firstIsoExercise13Diagonal M N) ↔ (M : Set G) * (N : Set G) = Set.univ := by
  constructor
  · intro onto
    apply Set.eq_univ_of_forall
    intro g
    obtain ⟨x,hx⟩ := onto (1,(g : G ⧸ N))
    have hm : x ∈ M := (QuotientGroup.eq_one_iff x).mp (congrArg Prod.fst hx)
    have hn : x⁻¹*g ∈ N := QuotientGroup.eq.mp (congrArg Prod.snd hx)
    exact ⟨x,hm,x⁻¹*g,hn,by simp⟩
  · intro all
    rintro ⟨u,v⟩
    obtain ⟨a,rfl⟩ := canonicalProjection_surjective M u
    obtain ⟨b,rfl⟩ := canonicalProjection_surjective N v
    have mem : a⁻¹*b ∈ (M : Set G) * (N : Set G) := all.symm ▸ Set.mem_univ _
    obtain ⟨m,hm,n,hn,e⟩ := mem
    change m*n=a⁻¹*b at e
    have bEq : a*m=b*n⁻¹ := by
      calc
        a*m = a*(m*n)*n⁻¹ := by simp [mul_assoc]
        _ = b*n⁻¹ := by rw [e]; simp
    refine ⟨a*m,Prod.ext ?_ ?_⟩
    · change ((a*m : G) : G ⧸ M) = (a : G ⧸ M)
      symm
      apply QuotientGroup.eq.mpr
      rw [← mul_assoc,inv_mul_cancel,one_mul]
      exact hm
    · change ((a*m : G) : G ⧸ N) = (b : G ⧸ N)
      rw [bEq]
      symm
      apply QuotientGroup.eq.mpr
      rw [← mul_assoc,inv_mul_cancel,one_mul]
      exact N.inv_mem hn

noncomputable def firstIsoExercise13FullProduct (all : (M : Set G) * (N : Set G) = Set.univ) :
    G ⧸ (M ⊓ N) ≃* ((G ⧸ M) × (G ⧸ N)) :=
  (QuotientGroup.quotientMulEquivOfEq (firstIsoExercise13DiagonalKernel M N).symm).trans
    (firstIsoOntoTarget _ ((firstIsoExercise13DiagonalSurjectivity M N).mpr all))

theorem firstIsoExercise13FiniteConverse [Finite G]
    (e : G ⧸ (M ⊓ N) ≃* ((G ⧸ M) × (G ⧸ N))) :
    (M : Set G) * (N : Set G) = Set.univ := by
  let D := firstIsoExercise13Diagonal M N
  have eq := Nat.card_congr ((firstIsoExercise13Embedding M N).symm.trans e).toEquiv
  have onto : Function.Surjective D.range.subtype :=
    ((Nat.bijective_iff_injective_and_card D.range.subtype).mpr ⟨D.range.subtype_injective,eq⟩).2
  exact (firstIsoExercise13DiagonalSurjectivity M N).mp (fun y => by
    obtain ⟨⟨z,x,hx⟩,rfl⟩ := onto y
    exact ⟨x,hx⟩)

end

private def firstIsoExercise13CRTMap (m n : ℕ) : ℤ →+ ZMod m × ZMod n :=
  (Int.castAddHom (ZMod m)).prod (Int.castAddHom (ZMod n))

private theorem firstIsoExercise13CRTKer (m n : ℕ) (coprime : m.Coprime n) :
    (firstIsoExercise13CRTMap m n).ker = AddSubgroup.zmultiples ((m*n : ℕ) : ℤ) := by
  ext x
  change ((x : ZMod m),(x : ZMod n)) = (0,0) ↔ _
  rw [Prod.mk.injEq,ZMod.intCast_zmod_eq_zero_iff_dvd,ZMod.intCast_zmod_eq_zero_iff_dvd,
    Int.mem_zmultiples_iff,Int.natCast_dvd,Int.natCast_dvd,Int.natCast_dvd]
  rw [← Nat.lcm_dvd_iff,coprime.lcm_eq_mul]

theorem firstIsoExercise13BezoutSum (m n : ℕ) (coprime : m.Coprime n) :
    ∀ x : ℤ, ∃ a b : ℤ, x = a*m + b*n := by
  have eq := Nat.gcd_eq_gcd_ab m n
  have h : m.gcd n = 1 := coprime
  rw [h,Int.natCast_one] at eq
  intro x
  refine ⟨x * Nat.gcdA m n,x * Nat.gcdB m n,?_⟩
  calc
    x = x * 1 := (mul_one x).symm
    _ = _ := by
      conv_lhs => rw [eq]
      ring

private theorem firstIsoExercise13CRTMapSurj (m n : ℕ) (coprime : m.Coprime n) :
    Function.Surjective (firstIsoExercise13CRTMap m n) := by
  rintro ⟨a,b⟩
  obtain ⟨x,rfl⟩ := ZMod.intCast_surjective a
  obtain ⟨y,rfl⟩ := ZMod.intCast_surjective b
  obtain ⟨u,v,h⟩ := firstIsoExercise13BezoutSum m n coprime (y-x)
  refine ⟨x+u*m,Prod.ext ?_ ?_⟩
  · change ((x+u*m : ℤ) : ZMod m) = (x : ZMod m)
    push_cast
    simp
  · change ((x+u*m : ℤ) : ZMod n) = (y : ZMod n)
    have hy : x+u*m = y-v*n := by linarith
    rw [hy]
    push_cast
    simp

noncomputable def firstIsoExercise13CoprimeCRT (m n : ℕ) (coprime : m.Coprime n) :
    ZMod (m*n) ≃+ ZMod m × ZMod n :=
  (Int.quotientZMultiplesNatEquivZMod (m*n)).symm.trans
    ((QuotientAddGroup.quotientAddEquivOfEq (firstIsoExercise13CRTKer m n coprime).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _ (firstIsoExercise13CRTMapSurj m n coprime)))

end

section

open Subgroup
open Arche.Lessons.Homomorphisms.KernelsAndProjections

theorem firstIsoExercise14CommonTranspositionAndParity {S A : Type*} [Fintype S] [DecidableEq S]
    [CommGroup A] (p q : S) (pq : p ≠ q) (f : Equiv.Perm S →* A) :
    let c := f (Equiv.swap p q)
    (∀ x y : S, x ≠ y → f (Equiv.swap x y) = c) ∧ c*c = 1 ∧
      ∀ σ : Equiv.Perm S, f σ = if Equiv.Perm.sign σ = 1 then 1 else c := by
  dsimp only
  let c := f (Equiv.swap p q)
  have swaps (x y : S) (ne : x ≠ y) : f (Equiv.swap x y) = c := by
    obtain ⟨σ,hσ⟩ := isConj_iff.mp (Equiv.Perm.isConj_swap pq ne)
    rw [← hσ,map_mul,map_mul,map_inv,mul_comm (f σ) (f (Equiv.swap p q)),mul_assoc,mul_inv_cancel,mul_one]
  have square : c*c = 1 := by
    dsimp [c]
    rw [← map_mul,Equiv.swap_mul_self,map_one]
  refine ⟨swaps,square,?_⟩
  intro σ
  change f σ = if Equiv.Perm.sign σ = 1 then 1 else c
  induction σ using Equiv.Perm.swap_induction_on with
  | one => simp
  | swap_mul p x y ne ih =>
    rw [map_mul,swaps x y ne,ih,map_mul,Equiv.Perm.sign_swap ne]
    rcases Int.units_eq_one_or (Equiv.Perm.sign p) with h | h
    · simp [h]
    · simp [h,square]

theorem firstIsoExercise14ImageSize {n : ℕ} (ge : 2 ≤ n) {A : Type*} [CommGroup A]
    (f : Equiv.Perm (Fin n) →* A) :
    ∃ c : A, (f.range : Set A) ⊆ {1,c} ∧ Nat.card f.range ≤ 2 := by
  classical
  let p : Fin n := ⟨0,by omega⟩
  let q : Fin n := ⟨1,by omega⟩
  have pq : p ≠ q := by intro h; exact Nat.zero_ne_one (congrArg Fin.val h)
  let c := f (Equiv.swap p q)
  have parity := (firstIsoExercise14CommonTranspositionAndParity p q pq f).2.2
  have image : (f.range : Set A) ⊆ {1,c} := by
    rintro _ ⟨x,rfl⟩
    rw [parity x]
    split <;> simp [c]
  refine ⟨c,image,?_⟩
  let e : f.range → ({1,c} : Finset A) := fun x => ⟨x.val,by simpa using image x.property⟩
  have inj : Function.Injective e := fun _ _ h => Subtype.ext (congrArg (fun x : ({1,c} : Finset A) => x.val) h)
  exact (Nat.card_le_card_of_injective e inj).trans ((Nat.card_eq_finsetCard _).trans_le Finset.card_le_two)

theorem firstIsoExercise14NormalSubgroupOfAbelianQuotient {n : ℕ} (ge : 2 ≤ n)
    (N : Subgroup (Equiv.Perm (Fin n))) [N.Normal]
    (comm : ∀ a b : (Equiv.Perm (Fin n)) ⧸ N, a*b=b*a) :
    N = alternatingGroup (Fin n) ∨ N = ⊤ := by
  let G := Equiv.Perm (Fin n)
  let : CommGroup (G ⧸ N) := { (inferInstance : Group (G ⧸ N)) with mul_comm := comm }
  let f := canonicalProjection N
  let p : Fin n := ⟨0,by omega⟩
  let q : Fin n := ⟨1,by omega⟩
  have pq : p ≠ q := by intro h; exact Nat.zero_ne_one (congrArg Fin.val h)
  let c := f (Equiv.swap p q)
  have parity : ∀ σ : G, f σ = if Equiv.Perm.sign σ = 1 then 1 else c :=
    (firstIsoExercise14CommonTranspositionAndParity p q pq f).2.2
  by_cases trivial : c = 1
  · right
    apply eq_top_iff.mpr
    intro x _
    have ker : x ∈ f.ker := by
      change f x = 1
      rw [parity x,trivial]
      split <;> rfl
    rwa [canonicalProjection_kernel] at ker
  · left
    ext x
    have ker := canonicalProjection_kernel N
    change x ∈ N ↔ Equiv.Perm.sign x = 1
    have mem : x ∈ N ↔ f x = 1 := by
      change x ∈ N ↔ x ∈ f.ker
      rw [ker]
    rw [mem,parity x]
    split <;> simp_all

section
variable {G : Type*} [Group G] (f : G →* G) (idem : ∀ x : G, f (f x)=f x)

include idem in
theorem firstIsoExercise15FixesRange (i : f.range) : f i.val = i.val := by
  obtain ⟨y,e⟩ := i.property
  rw [← e,idem]

include idem in
theorem firstIsoExercise15UniqueKernelRange (x : G) :
    ∃! ki : f.ker × f.range, ki.1.val * ki.2.val = x := by
  let k : f.ker := ⟨x*(f x)⁻¹,by
    change f (x*(f x)⁻¹)=1
    rw [map_mul,map_inv,idem,mul_inv_cancel]⟩
  let i : f.range := ⟨f x,x,rfl⟩
  have ki : k.val*i.val=x := by
    change x*(f x)⁻¹*f x=x
    rw [mul_assoc,inv_mul_cancel,mul_one]
  refine ⟨(k,i),ki,?_⟩
  rintro ⟨k',i'⟩ (eq : k'.val*i'.val=x)
  have sameI : i'.val = i.val := by
    have e := congrArg f eq
    rw [map_mul,show f k'.val=1 from k'.property,firstIsoExercise15FixesRange f idem i',one_mul] at e
    exact e
  have sameK : k'.val = k.val := by
    apply mul_right_cancel (b := i.val)
    rw [← sameI,eq,sameI,ki]
  exact Prod.ext (Subtype.ext sameK) (Subtype.ext sameI)

noncomputable def firstIsoExercise15RangeToQuotient : f.range ≃* (G ⧸ f.ker) :=
  (firstIsoByChecking f).symm

include idem in
theorem firstIsoExercise15RangeToQuotientFormula (i : f.range) :
    firstIsoExercise15RangeToQuotient f i = (i.val : G ⧸ f.ker) := by
  apply (firstIsoByChecking f).injective
  change firstIsoByChecking f ((firstIsoByChecking f).symm i) = _
  rw [MulEquiv.apply_symm_apply]
  apply Subtype.ext
  rw [firstIsoByChecking_apply,firstIsoExercise15FixesRange f idem]

end

private abbrev FirstIso15S3 := Equiv.Perm (Fin 3)
private abbrev firstIso15t : FirstIso15S3 := Equiv.swap 0 1
private abbrev firstIso15u : FirstIso15S3 := Equiv.swap 0 2

private def firstIso15SignIntoS3 : ℤˣ →* FirstIso15S3 where
  toFun x := if x=1 then 1 else firstIso15t
  map_one' := by simp
  map_mul' x y := by
    rcases Int.units_eq_one_or x with rfl | rfl <;> rcases Int.units_eq_one_or y with rfl | rfl <;> decide

private def firstIso15Retraction : FirstIso15S3 →* FirstIso15S3 :=
  firstIso15SignIntoS3.comp Equiv.Perm.sign

theorem firstIsoExercise15S3RetractionExample :
    (∀ x, firstIso15Retraction (firstIso15Retraction x) = firstIso15Retraction x) ∧
    firstIso15Retraction.ker = alternatingGroup (Fin 3) ∧
    (firstIso15Retraction.range : Set FirstIso15S3) = {1,firstIso15t} ∧
    ¬ Nonempty (FirstIso15S3 ≃* (firstIso15Retraction.ker × firstIso15Retraction.range)) := by
  have k : firstIso15Retraction.ker = alternatingGroup (Fin 3) := by
    ext x
    exact (by decide : ∀ x : FirstIso15S3, firstIso15Retraction x=1 ↔ Equiv.Perm.sign x=1) x
  have R : ∀ x : FirstIso15S3, (∃ y, firstIso15Retraction y=x) ↔ x=1 ∨ x=firstIso15t := by decide
  refine ⟨by decide,k,Set.ext R,?_⟩
  rintro ⟨e⟩
  have kComm : ∀ a b : FirstIso15S3, firstIso15Retraction a=1 → firstIso15Retraction b=1 → a*b=b*a := by decide
  have rComm : ∀ a b : FirstIso15S3, (a=1 ∨ a=firstIso15t) → (b=1 ∨ b=firstIso15t) → a*b=b*a := by decide
  have comm (a b : firstIso15Retraction.ker × firstIso15Retraction.range) : a*b=b*a :=
    Prod.ext (Subtype.ext (kComm a.1.val b.1.val a.1.property b.1.property))
      (Subtype.ext (rComm a.2.val b.2.val ((R _).mp a.2.property) ((R _).mp b.2.property)))
  have contrary : firstIso15t*firstIso15u=firstIso15u*firstIso15t := by
    apply e.injective
    rw [map_mul,map_mul,comm]
  exact (by decide : firstIso15t*firstIso15u≠firstIso15u*firstIso15t) contrary

end

section

open Subgroup

theorem firstIsoExercise17CircleSquareKernel (z : Circle) :
    z ∈ firstIsoCircleSquare.ker ↔ z = 1 ∨ z = -1 := by
  constructor
  · intro h
    change z^2=1 at h
    exact (sq_eq_one_iff.mp (congrArg (fun z : Circle => (z : ℂ)) h)).imp Subtype.ext Subtype.ext
  · rintro (rfl | rfl)
    · change (1 : Circle)^2=1; norm_num
    · change (-1 : Circle)^2=1; norm_num

noncomputable def firstIsoExercise17CircleQuotient : Circle ⧸ firstIsoCircleSquare.ker ≃* Circle :=
  firstIsoOntoTarget firstIsoCircleSquare firstIsoCircleSquareSurjective

theorem firstIsoExercise17CircleNontrivialKernel : firstIsoCircleSquare.ker ≠ ⊥ := by
  have h := firstIsoExercise10InfiniteCounterexample.2.2.2
  exact h.symm

private noncomputable def firstIsoComplexPower (n : ℕ) : ℂˣ →* ℂˣ where
  toFun z := z^n
  map_one' := one_pow _
  map_mul' x y := mul_pow x y n

private theorem firstIsoComplexPowerSurjective (n : ℕ) (pos : 0 < n) :
    Function.Surjective (firstIsoComplexPower n) := by
  intro z
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq (z : ℂ) pos
  have ne : w ≠ 0 := by
    intro h
    rw [h,zero_pow pos.ne'] at hw
    exact z.ne_zero hw.symm
  exact ⟨Units.mk0 w ne,Units.ext hw⟩

theorem firstIsoExercise17ComplexSquareKernel (z : ℂˣ) :
    z ∈ (firstIsoComplexPower 2).ker ↔ z=1 ∨ z=-1 := by
  change z^2=1 ↔ _
  simpa only [one_pow] using (Units.sq_eq_sq_iff_eq_or_eq_neg (a := z) (b := 1))

noncomputable def firstIsoExercise17ComplexUnitsQuotient : ℂˣ ⧸ (firstIsoComplexPower 2).ker ≃* ℂˣ :=
  firstIsoOntoTarget _ (firstIsoComplexPowerSurjective 2 (by decide))

private abbrev FirstIsoRationalCircle := AddCircle (1 : ℚ)

private def firstIsoRationalCircleDouble : FirstIsoRationalCircle →+ FirstIsoRationalCircle where
  toFun z := 2 • z
  map_zero' := by simp
  map_add' x y := nsmul_add x y 2

theorem firstIsoExercise17RationalCircleDoubleSurj :
    Function.Surjective firstIsoRationalCircleDouble := by
  intro z
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1 : ℚ)) z
  refine ⟨((x/2 : ℚ) : FirstIsoRationalCircle),?_⟩
  have h : (2 : ℕ) • (x/2 : ℚ) = x := by rw [nsmul_eq_mul]; push_cast; ring
  change 2 • (((x/2 : ℚ) : FirstIsoRationalCircle)) = (x : FirstIsoRationalCircle)
  rw [← AddCircle.coe_nsmul,h]

theorem firstIsoExercise17RationalCircleKernel (z : FirstIsoRationalCircle) :
    z ∈ firstIsoRationalCircleDouble.ker ↔ z = 0 ∨ z = ((1/2 : ℚ) : FirstIsoRationalCircle) := by
  let : Fact (0 < (1 : ℚ)) := ⟨zero_lt_one⟩
  change 2 • z=0 ↔ _
  rw [AddCircle.nsmul_eq_zero_iff (by decide : 0 < 2)]
  constructor
  · rintro ⟨m,hm,rfl⟩
    interval_cases m <;> norm_num
  · rintro (rfl | rfl)
    · exact ⟨0,by decide,by norm_num⟩
    · exact ⟨1,by decide,by norm_num⟩

noncomputable def firstIsoExercise17RationalCircleQuotient :
    FirstIsoRationalCircle ⧸ firstIsoRationalCircleDouble.ker ≃+ FirstIsoRationalCircle :=
  QuotientAddGroup.quotientKerEquivOfSurjective _ firstIsoExercise17RationalCircleDoubleSurj

def firstIsoSequenceShift : (ℕ → ℤ) →+ (ℕ → ℤ) where
  toFun x n := x (n+1)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem firstIsoExercise17SequenceShiftSurj : Function.Surjective firstIsoSequenceShift := by
  intro y
  let x : ℕ → ℤ
    | 0 => 0
    | (n+1) => y n
  exact ⟨x,rfl⟩

theorem firstIsoExercise17SequenceShiftKernel (x : ℕ → ℤ) :
    x ∈ firstIsoSequenceShift.ker ↔ ∀ n : ℕ, x (n+1) = 0 := by
  change firstIsoSequenceShift x = 0 ↔ _
  exact ⟨fun h n => congrFun h n,fun h => funext h⟩

noncomputable def firstIsoExercise17SequenceShiftQuotient :
    (ℕ → ℤ) ⧸ firstIsoSequenceShift.ker ≃+ (ℕ → ℤ) :=
  QuotientAddGroup.quotientKerEquivOfSurjective _ firstIsoExercise17SequenceShiftSurj

theorem firstIsoExercise17FiniteGroupImpossible {G : Type*} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] (nontrivial : N ≠ ⊥) : ¬ Nonempty ((G ⧸ N) ≃* G) := by
  rintro ⟨e⟩
  have c := Nat.card_congr e.toEquiv
  have idx : N.index = Nat.card G := c
  have groupPos : 0 < Nat.card G := Nat.card_pos
  have count := N.index_mul_card
  rw [idx] at count
  have h : Nat.card N = 1 := Nat.eq_of_mul_eq_mul_left groupPos (count.trans (mul_one _).symm)
  exact nontrivial (Subgroup.card_eq_one.mp h)

theorem firstIsoExercise17IntegersImpossible (N : AddSubgroup ℤ) (nontrivial : N ≠ ⊥) :
    ¬ Nonempty ((ℤ ⧸ N) ≃+ ℤ) := by
  rintro ⟨e⟩
  let : IsAddCyclic N := AddSubgroup.isAddCyclic N
  obtain ⟨a,ha⟩ := isAddCyclic_iff_exists_zmultiples_eq_top.mp (show IsAddCyclic N from inferInstance)
  have gen : N = AddSubgroup.zmultiples a.val := by
    ext x
    constructor
    · intro hx
      have m : (⟨x,hx⟩ : N) ∈ AddSubgroup.zmultiples a := by rw [ha]; trivial
      obtain ⟨k,hk⟩ := AddSubgroup.mem_zmultiples_iff.mp m
      exact AddSubgroup.mem_zmultiples_iff.mpr ⟨k,congrArg Subtype.val hk⟩
    · intro hx
      obtain ⟨k,hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
      rw [← hk]
      exact N.zsmul_mem a.property _
  have nz : a.val ≠ 0 := by
    intro h
    apply nontrivial
    rw [gen,h]
    simp
  let : NeZero a.val.natAbs := ⟨Int.natAbs_ne_zero.mpr nz⟩
  let equiv := (QuotientAddGroup.quotientAddEquivOfEq gen).trans (Int.quotientZMultiplesEquivZMod a.val)
  let : Finite ℤ := Finite.of_injective _ (e.symm.trans equiv).injective
  exact not_finite ℤ

theorem firstIsoExercise17QuotedClassificationApplication
    (classification : ∀ (A B : Type) [CommGroup A] [CommGroup B],
      (∀ n > 0, Function.Surjective (fun a : A => a^n)) →
      (∀ n > 0, Function.Surjective (fun b : B => b^n)) →
      (Cardinal.aleph0 < Cardinal.mk (A ⧸ CommGroup.torsion A)) →
      Nonempty (CommGroup.torsion A ≃* CommGroup.torsion B) →
      Cardinal.mk (A ⧸ CommGroup.torsion A) = Cardinal.mk (B ⧸ CommGroup.torsion B) →
      Nonempty (A ≃* B))
    (uncountable : Cardinal.aleph0 < Cardinal.mk (Circle ⧸ CommGroup.torsion Circle))
    (torsionSame : Nonempty (CommGroup.torsion Circle ≃* CommGroup.torsion ℂˣ))
    (continuumQuotients : Cardinal.mk (Circle ⧸ CommGroup.torsion Circle) =
      Cardinal.mk (ℂˣ ⧸ CommGroup.torsion ℂˣ)) : Nonempty (Circle ≃* ℂˣ) := by
  apply classification Circle ℂˣ _ _ uncountable torsionSame continuumQuotients
  · intro n hn z
    obtain ⟨t,rfl⟩ := Circle.exp_surjective z
    refine ⟨Circle.exp (t/n),?_⟩
    change Circle.exp (t/n)^n = Circle.exp t
    rw [← Circle.exp_nsmul, nsmul_eq_mul]
    congr 1
    have ne : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
  · exact firstIsoComplexPowerSurjective

end

section

open AddSubgroup
open scoped BigOperators

abbrev FirstIsoLattice := ℤ × ℤ
abbrev firstIsoLine (a b : ℤ) := zmultiples ((a,b) : FirstIsoLattice)

def firstIsoBezoutMap (d : ℕ) (a b u v : ℤ) : FirstIsoLattice →+ ℤ × ZMod d where
  toFun p := (b*p.1-a*p.2, ((u*p.1+v*p.2 : ℤ) : ZMod d))
  map_zero' := by simp
  map_add' x y := by
    apply Prod.ext
    · change b*(x.1+y.1)-a*(x.2+y.2) = (b*x.1-a*x.2)+(b*y.1-a*y.2)
      ring
    · change (((u*(x.1+y.1)+v*(x.2+y.2) : ℤ) : ZMod d)) =
        ((u*x.1+v*x.2 : ℤ) : ZMod d) + ((u*y.1+v*y.2 : ℤ) : ZMod d)
      push_cast
      ring

theorem firstIsoExercise18PrimitiveOnLine {a b u v x y : ℤ}
    (bezout : u*a+v*b=1) (onLine : b*x-a*y=0) :
    x = a*(u*x+v*y) ∧ y = b*(u*x+v*y) := by
  have E : b*x=a*y := sub_eq_zero.mp onLine
  constructor
  · calc
      x = (u*a+v*b)*x := by rw [bezout,one_mul]
      _ = u*a*x+v*(b*x) := by ring
      _ = a*(u*x+v*y) := by rw [E]; ring
  · calc
      y = (u*a+v*b)*y := by rw [bezout,one_mul]
      _ = u*(a*y)+v*b*y := by ring
      _ = b*(u*x+v*y) := by rw [← E]; ring

theorem firstIsoExercise18BezoutKernel (d : ℕ) (a b u v : ℤ) (bezout : u*a+v*b=1) :
    (firstIsoBezoutMap d a b u v).ker = firstIsoLine ((d : ℤ)*a) ((d : ℤ)*b) := by
  ext p
  constructor
  · intro hp
    change firstIsoBezoutMap d a b u v p = 0 at hp
    have e1 : b*p.1-a*p.2=0 := congrArg Prod.fst hp
    have e2 : ((u*p.1+v*p.2 : ℤ) : ZMod d)=0 := congrArg Prod.snd hp
    obtain ⟨sx,sy⟩ := firstIsoExercise18PrimitiveOnLine bezout e1
    obtain ⟨s,hs⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mp e2
    apply mem_zmultiples_iff.mpr
    refine ⟨s, Prod.ext ?_ ?_⟩
    · change s*((d : ℤ)*a)=p.1
      rw [sx,hs]
      ring
    · change s*((d : ℤ)*b)=p.2
      rw [sy,hs]
      ring
  · intro hp
    obtain ⟨s,rfl⟩ := mem_zmultiples_iff.mp hp
    change firstIsoBezoutMap d a b u v (s • (((d : ℤ)*a),((d : ℤ)*b))) = 0
    rw [map_zsmul]
    suffices g : firstIsoBezoutMap d a b u v (((d : ℤ)*a),((d : ℤ)*b)) = 0 by rw [g, zsmul_zero]
    apply Prod.ext
    · change b*((d : ℤ)*a)-a*((d : ℤ)*b)=0
      ring
    · change ((u*((d : ℤ)*a)+v*((d : ℤ)*b) : ℤ) : ZMod d)=0
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mpr
      exact ⟨u*a+v*b,by ring⟩

theorem firstIsoExercise18BezoutSurjective (d : ℕ) (a b u v : ℤ) (bezout : u*a+v*b=1) :
    Function.Surjective (firstIsoBezoutMap d a b u v) := by
  rintro ⟨m,c⟩
  obtain ⟨z,rfl⟩ := ZMod.intCast_surjective c
  refine ⟨(v*m+a*z,-u*m+b*z),Prod.ext ?_ ?_⟩
  · change b*(v*m+a*z)-a*(-u*m+b*z)=m
    calc
      _ = (u*a+v*b)*m := by ring
      _ = m := by rw [bezout,one_mul]
  · change ((u*(v*m+a*z)+v*(-u*m+b*z) : ℤ) : ZMod d) = (z : ZMod d)
    congr 1
    calc
      _ = (u*a+v*b)*z := by ring
      _ = z := by rw [bezout,one_mul]

noncomputable def firstIsoExercise18BezoutQuotient (d : ℕ) (a b u v : ℤ) (bezout : u*a+v*b=1) :
    FirstIsoLattice ⧸ firstIsoLine ((d : ℤ)*a) ((d : ℤ)*b) ≃+ ℤ × ZMod d :=
  (QuotientAddGroup.quotientAddEquivOfEq (firstIsoExercise18BezoutKernel d a b u v bezout).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _ (firstIsoExercise18BezoutSurjective d a b u v bezout))

theorem firstIsoExercise18BezoutQuotientApply (d : ℕ) (a b u v : ℤ) (bezout : u*a+v*b=1) (p : FirstIsoLattice) :
    firstIsoExercise18BezoutQuotient d a b u v bezout (QuotientAddGroup.mk p) = firstIsoBezoutMap d a b u v p := rfl

theorem firstIsoExercise18GCDAux (a b : ℤ) (nz : a ≠ 0 ∨ b ≠ 0) :
    0 < a.gcd b ∧ ∃ a' b' u v : ℤ, a = ((a.gcd b : ℕ) : ℤ)*a' ∧ b = ((a.gcd b : ℕ) : ℤ)*b' ∧
      u*a'+v*b' = 1 := by
  obtain ⟨a',ha⟩ := Int.gcd_dvd_left a b
  obtain ⟨b',hb⟩ := Int.gcd_dvd_right a b
  have hn : a.gcd b ≠ 0 := by
    intro eq
    rw [eq,Int.natCast_zero,zero_mul] at ha hb
    exact nz.elim (fun h => h ha) (fun h => h hb)
  refine ⟨Nat.pos_of_ne_zero hn,a',b',Int.gcdA a b,Int.gcdB a b,ha,hb,?_⟩
  have common : (a.gcd b : ℤ)*1 = (a.gcd b : ℤ)*(Int.gcdA a b * a'+Int.gcdB a b * b') := by
    calc
      _ = (a.gcd b : ℤ) := mul_one _
      _ = a*Int.gcdA a b+b*Int.gcdB a b := Int.gcd_eq_gcd_ab a b
      _ = ((a.gcd b : ℤ)*a')*Int.gcdA a b+((a.gcd b : ℤ)*b')*Int.gcdB a b :=
        congrArg₂ (fun x y : ℤ => x*Int.gcdA a b+y*Int.gcdB a b) ha hb
      _ = _ := by ring
  exact (mul_left_cancel₀ (by exact_mod_cast hn) common).symm

theorem firstIsoExercise18QuotientGCD (a b : ℤ) (nz : a ≠ 0 ∨ b ≠ 0) :
    Nonempty (FirstIsoLattice ⧸ firstIsoLine a b ≃+ ℤ × ZMod (a.gcd b)) := by
  obtain ⟨_,a',b',u,v,ha,hb,e⟩ := firstIsoExercise18GCDAux a b nz
  have line : firstIsoLine a b = firstIsoLine ((a.gcd b : ℤ)*a') ((a.gcd b : ℤ)*b') :=
    congrArg zmultiples (Prod.ext ha hb)
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq line).trans
    (firstIsoExercise18BezoutQuotient (a.gcd b) a' b' u v e)⟩

private def firstIsoExercise18Map23 : FirstIsoLattice →+ ℤ where
  toFun p := 3*p.1-2*p.2
  map_zero' := by simp
  map_add' x y := by
    change 3*(x.1+y.1)-2*(x.2+y.2) = (3*x.1-2*x.2)+(3*y.1-2*y.2)
    ring

theorem firstIsoExercise18Case23 :
    firstIsoExercise18Map23.ker = firstIsoLine 2 3 ∧ Function.Surjective firstIsoExercise18Map23 := by
  constructor
  · ext p
    have e : firstIsoExercise18Map23 p=0 ↔ firstIsoBezoutMap 1 2 3 (-1) 1 p=0 := by
      exact ⟨fun h => Prod.ext h (Subsingleton.elim _ _),fun h => congrArg Prod.fst h⟩
    change firstIsoExercise18Map23 p=0 ↔ p ∈ firstIsoLine 2 3
    rw [e]
    have ker := firstIsoExercise18BezoutKernel 1 2 3 (-1) 1 (by norm_num)
    change p ∈ (firstIsoBezoutMap 1 2 3 (-1) 1).ker ↔ _
    simpa only [Nat.cast_one,one_mul] using SetLike.ext_iff.mp ker p
  · intro m
    exact ⟨(m,m),by change (3:ℤ)*m-2*m=m; ring⟩

theorem firstIsoExercise18ThreeOtherCases :
    (firstIsoBezoutMap 3 0 1 0 1).ker = firstIsoLine 0 3 ∧
    (firstIsoBezoutMap 2 1 1 1 0).ker = firstIsoLine 2 2 ∧
    (firstIsoBezoutMap 2 2 3 (-1) 1).ker = firstIsoLine 4 6 ∧
    Function.Surjective (firstIsoBezoutMap 3 0 1 0 1) ∧
    Function.Surjective (firstIsoBezoutMap 2 1 1 1 0) ∧
    Function.Surjective (firstIsoBezoutMap 2 2 3 (-1) 1) := by
  exact ⟨firstIsoExercise18BezoutKernel 3 0 1 0 1 (by decide),
    firstIsoExercise18BezoutKernel 2 1 1 1 0 (by decide),firstIsoExercise18BezoutKernel 2 2 3 (-1) 1 (by decide),
    firstIsoExercise18BezoutSurjective 3 0 1 0 1 (by decide),firstIsoExercise18BezoutSurjective 2 1 1 1 0 (by decide),
    firstIsoExercise18BezoutSurjective 2 2 3 (-1) 1 (by decide)⟩

theorem firstIsoExercise18TorsionIffOnLine (d : ℕ) [NeZero d] (a b u v : ℤ)
    (bezout : u*a+v*b=1) (p : FirstIsoLattice) :
    IsOfFinAddOrder (QuotientAddGroup.mk p : FirstIsoLattice ⧸ firstIsoLine ((d : ℤ)*a) ((d : ℤ)*b)) ↔
      ∃ s : ℤ, p = (s*a,s*b) := by
  let e := firstIsoExercise18BezoutQuotient d a b u v bezout
  have fin := Function.Injective.isOfFinAddOrder_iff (f := e.toAddMonoidHom) e.injective
    (x := (QuotientAddGroup.mk p : FirstIsoLattice ⧸ firstIsoLine ((d : ℤ)*a) ((d : ℤ)*b)))
  rw [← fin,IsOfFinAddOrder.prod_iff]
  change IsOfFinAddOrder (b*p.1-a*p.2) ∧ IsOfFinAddOrder (((u*p.1+v*p.2 : ℤ) : ZMod d)) ↔ _
  have intFin (x : ℤ) : IsOfFinAddOrder x ↔ x=0 := by
    constructor
    · intro h
      obtain ⟨n,np,hn⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp h
      rw [nsmul_eq_mul] at hn
      exact (mul_eq_zero.mp hn).resolve_left (by exact_mod_cast np.ne')
    · rintro rfl
      exact IsOfFinAddOrder.zero
  rw [intFin]
  refine ⟨fun h => ?_,?_⟩
  · have ⟨hx,hy⟩ := firstIsoExercise18PrimitiveOnLine bezout h.1
    exact ⟨u*p.1+v*p.2,Prod.ext (hx.trans (mul_comm _ _)) (hy.trans (mul_comm _ _))⟩
  · rintro ⟨s,rfl⟩
    exact ⟨by ring,isOfFinAddOrder_of_finite _⟩

def firstIsoExercise18UnimodularChange (a b u v : ℤ) (bezout : u*a+v*b=1) : FirstIsoLattice ≃+ FirstIsoLattice where
  toFun p := (b*p.1-a*p.2,u*p.1+v*p.2)
  invFun p := (v*p.1+a*p.2,-u*p.1+b*p.2)
  left_inv p := by
    apply Prod.ext
    · change v*(b*p.1-a*p.2)+a*(u*p.1+v*p.2)=p.1
      calc
        _ = (u*a+v*b)*p.1 := by ring
        _ = _ := by rw [bezout,one_mul]
    · change -u*(b*p.1-a*p.2)+b*(u*p.1+v*p.2)=p.2
      calc
        _ = (u*a+v*b)*p.2 := by ring
        _ = _ := by rw [bezout,one_mul]
  right_inv p := by
    apply Prod.ext
    · change b*(v*p.1+a*p.2)-a*(-u*p.1+b*p.2)=p.1
      calc
        _ = (u*a+v*b)*p.1 := by ring
        _ = _ := by rw [bezout,one_mul]
    · change u*(v*p.1+a*p.2)+v*(-u*p.1+b*p.2)=p.2
      calc
        _ = (u*a+v*b)*p.2 := by ring
        _ = _ := by rw [bezout,one_mul]
  map_add' p q := by
    apply Prod.ext <;> simp <;> ring

theorem firstIsoExercise18UnimodularMovesGenerator (d a b u v : ℤ) (e : u*a+v*b=1) :
    firstIsoExercise18UnimodularChange a b u v e (d*a,d*b) = (0,d) := by
  apply Prod.ext
  · change b*(d*a)-a*(d*b)=0
    ring
  · change u*(d*a)+v*(d*b)=d
    calc
      _ = d*(u*a+v*b) := by ring
      _ = _ := by rw [e,mul_one]

end

section

private abbrev firstIso18Quotient (d : ℕ) (a b : ℤ) := FirstIsoLattice ⧸ firstIsoLine ((d : ℤ)*a) ((d : ℤ)*b)

private theorem firstIso18IntegerFiniteIff (x : ℤ) : IsOfFinAddOrder x ↔ x=0 := by
  constructor
  · intro h
    obtain ⟨n,np,hn⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp h
    rw [nsmul_eq_mul] at hn
    exact (mul_eq_zero.mp hn).resolve_left (by exact_mod_cast np.ne')
  · rintro rfl
    exact IsOfFinAddOrder.zero

noncomputable def firstIsoExercise18TorsionByResidues (d : ℕ) [NeZero d] (a b u v : ℤ)
    (bezout : u*a+v*b=1) :
    ZMod d ≃+ AddCommGroup.torsion (firstIso18Quotient d a b) := by
  let e := firstIsoExercise18BezoutQuotient d a b u v bezout
  let firstZero (p : AddCommGroup.torsion (firstIso18Quotient d a b)) : (e p.val).1 = 0 := by
    have ann := e.toAddMonoidHom.isOfFinAddOrder p.property
    exact (firstIso18IntegerFiniteIff _).mp ((IsOfFinAddOrder.prod_iff.mp ann).1)
  exact
    { toFun := fun x => ⟨e.symm (0,x),e.symm.toAddMonoidHom.isOfFinAddOrder
        (IsOfFinAddOrder.zero.prod_mk (isOfFinAddOrder_of_finite x))⟩
      invFun := fun p => (e p.val).2
      left_inv := fun x => by
        change (e (e.symm (0,x))).2=x
        rw [AddEquiv.apply_symm_apply]
      right_inv := fun p => by
        apply Subtype.ext
        apply e.injective
        change e (e.symm (0,(e p.val).2))=e p.val
        rw [AddEquiv.apply_symm_apply]
        exact Prod.ext (firstZero p).symm rfl
      map_add' := fun x y => by
        apply Subtype.ext
        change e.symm (0,x+y)=e.symm (0,x)+e.symm (0,y)
        rw [← map_add]
        rfl }

theorem firstIsoExercise18TorsionResidueRepresentative (d : ℕ) [NeZero d] (a b u v : ℤ)
    (bezout : u*a+v*b=1) (k : ℤ) :
    (firstIsoExercise18TorsionByResidues d a b u v bezout (k : ZMod d)).val =
      (QuotientAddGroup.mk (k*a,k*b) : firstIso18Quotient d a b) := by
  let e := firstIsoExercise18BezoutQuotient d a b u v bezout
  apply e.injective
  change e (e.symm (0,(k : ZMod d))) =
    e (QuotientAddGroup.mk (k*a,k*b))
  rw [AddEquiv.apply_symm_apply,firstIsoExercise18BezoutQuotientApply]
  apply Prod.ext
  · change 0=b*(k*a)-a*(k*b)
    ring
  · change (k : ZMod d) = ((u*(k*a)+v*(k*b) : ℤ) : ZMod d)
    have h : u*(k*a)+v*(k*b)=k := by
      calc
        _ = k*(u*a+v*b) := by ring
        _ = k := by rw [bezout,mul_one]
    rw [h]

theorem firstIsoExercise18TorsionCyclicAndCount (d : ℕ) [NeZero d] (a b u v : ℤ)
    (bezout : u*a+v*b=1) :
    IsAddCyclic (AddCommGroup.torsion (firstIso18Quotient d a b)) ∧
      Nat.card (AddCommGroup.torsion (firstIso18Quotient d a b)) = d := by
  let e := firstIsoExercise18TorsionByResidues d a b u v bezout
  have cyc : IsAddCyclic (ZMod d) := isAddCyclic_iff_exists_zmultiples_eq_top.mpr
    ⟨1,eq_top_iff.mpr (fun x _ => by
      obtain ⟨k,rfl⟩ := ZMod.intCast_surjective x
      exact AddSubgroup.mem_zmultiples_iff.mpr ⟨k,zsmul_one k⟩)⟩
  exact ⟨e.isAddCyclic.mp cyc,(Nat.card_congr e.toEquiv).symm.trans (Nat.card_zmod d)⟩

theorem firstIsoExercise18TwoVectorDeterminant (a b c e : ℤ) (ne : a*e-b*c ≠ 0) :
    let N := AddSubgroup.closure ({![a,b],![c,e]} : Set (Fin 2 → ℤ))
    Nat.card ((Fin 2 → ℤ) ⧸ N) = (a*e-b*c).natAbs := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 2) ℤ := !![a,c;b,e]
  let N := AddSubgroup.closure ({![a,b],![c,e]} : Set (Fin 2 → ℤ))
  have det : A.det = a*e-b*c := Matrix.det_fin_two_of a c b e |>.trans (by ring)
  have cols := Matrix.linearIndependent_cols_of_det_ne_zero (show A.det ≠ 0 from det.symm ▸ ne)
  have colsRange : Set.range A.col = ({![a,b],![c,e]} : Set (Fin 2 → ℤ)) := by
    ext x
    simp only [Set.mem_range,Set.mem_insert_iff,Set.mem_singleton_iff]
    have col0 : A.col 0 = ![a,b] := by ext i; fin_cases i <;> simp [A,Matrix.col]
    have col1 : A.col 1 = ![c,e] := by ext i; fin_cases i <;> simp [A,Matrix.col]
    constructor
    · rintro ⟨i,rfl⟩
      fin_cases i
      · exact Or.inl col0
      · exact Or.inr col1
    · rintro (rfl | rfl)
      · exact ⟨0,col0⟩
      · exact ⟨1,col1⟩
  have sub : Submodule.span ℤ (Set.range A.col) = N.toIntSubmodule := by
    rw [colsRange,AddSubgroup.toIntSubmodule_closure]
  let B := (Module.Basis.span cols).map (LinearEquiv.ofEq _ _ sub)
  have coeB (i : Fin 2) : (B i : Fin 2 → ℤ) = A.col i := by
    change (Module.Basis.span cols i : Fin 2 → ℤ) = A.col i
    exact Module.Basis.coe_span_apply cols i
  have card : N.index = ((Pi.basisFun ℤ (Fin 2)).det (B ·)).natAbs :=
    AddSubgroup.index_eq_natAbs_det (Pi.basisFun ℤ (Fin 2)) N B
  change N.index = _
  rw [card, show (fun i => (B i : Fin 2 → ℤ)) = A.col from funext coeB, Pi.basisFun_det_apply]
  have h : Matrix.of A.col = A.transpose := rfl
  rw [h,Matrix.det_transpose,det]

end

section

open scoped Cardinal

private abbrev FirstIso17RealCircle := AddCircle (1 : ℝ)
private noncomputable abbrev FirstIso17CircleTorsion := CommGroup.torsion Circle
private abbrev FirstIso17ComplexTorsion := CommGroup.torsion ℂˣ

private noncomputable def firstIso17RealCircleHom : FirstIso17RealCircle →+ Additive Circle where
  toFun x := Additive.ofMul (AddCircle.toCircle x)
  map_zero' := AddCircle.toCircle_zero
  map_add' := AddCircle.toCircle_add

private theorem firstIso17RealCircleHomInjective : Function.Injective firstIso17RealCircleHom :=
  AddCircle.injective_toCircle one_ne_zero

private theorem firstIso17RealCircleHomSurjective : Function.Surjective firstIso17RealCircleHom := by
  intro z
  obtain ⟨x,hx⟩ := (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).surjective z.toMul
  refine ⟨x,?_⟩
  apply Additive.toMul.injective
  rwa [AddCircle.homeomorphCircle_apply] at hx

private noncomputable def firstIso17RationalToRealCircle : ℚ →+ FirstIso17RealCircle :=
  (QuotientAddGroup.mk' _).comp (Rat.castHom ℝ).toAddMonoidHom

private theorem firstIso17RationalToRealCircleKernel :
    firstIso17RationalToRealCircle.ker = AddSubgroup.zmultiples (1 : ℚ) := by
  ext q
  change ((q : ℝ) : FirstIso17RealCircle)=0 ↔ q ∈ AddSubgroup.zmultiples (1 : ℚ)
  rw [AddCircle.coe_eq_zero_iff,AddSubgroup.mem_zmultiples_iff]
  simp only [zsmul_eq_mul,mul_one]
  constructor
  · rintro ⟨k,h⟩
    exact ⟨k,by exact_mod_cast h⟩
  · rintro ⟨k,h⟩
    exact ⟨k,by exact_mod_cast h⟩

private theorem firstIso17RationalPointsAreTorsion (q : ℚ) :
    IsOfFinAddOrder (firstIso17RationalToRealCircle q) := by
  change IsOfFinAddOrder (((q : ℝ) : FirstIso17RealCircle))
  have h := AddCircle.isOfFinAddOrder_iff_exists_rat_eq_div (p := (1 : ℝ)) (a := (q : ℝ))
  exact h.mpr ⟨q,by rw [div_one]⟩

private noncomputable def firstIso17RationalTorsionMap : ℚ →+ Additive FirstIso17CircleTorsion where
  toFun q := Additive.ofMul ⟨(firstIso17RealCircleHom (firstIso17RationalToRealCircle q)).toMul,
    isOfFinAddOrder_ofMul_iff.mp
      (firstIso17RealCircleHom.isOfFinAddOrder (firstIso17RationalPointsAreTorsion q))⟩
  map_zero' := by
    apply Additive.toMul.injective
    apply Subtype.ext
    exact congrArg Additive.toMul ((firstIso17RealCircleHom.comp firstIso17RationalToRealCircle).map_zero)
  map_add' p q := by
    apply Additive.toMul.injective
    apply Subtype.ext
    exact congrArg Additive.toMul ((firstIso17RealCircleHom.comp firstIso17RationalToRealCircle).map_add p q)

private theorem firstIso17RationalTorsionSurjective : Function.Surjective firstIso17RationalTorsionMap := by
  intro z
  obtain ⟨x,hx⟩ := firstIso17RealCircleHomSurjective (Additive.ofMul z.toMul.val)
  have finite : IsOfFinAddOrder x := (firstIso17RealCircleHomInjective.isOfFinAddOrder_iff
    (f := firstIso17RealCircleHom)).mp (hx.symm ▸ isOfFinAddOrder_ofMul_iff.mpr z.toMul.property)
  obtain ⟨t,rfl⟩ := QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1 : ℝ)) x
  obtain ⟨q,hq⟩ := (AddCircle.isOfFinAddOrder_iff_exists_rat_eq_div (p := (1 : ℝ)) (a := t)).mp finite
  rw [div_one] at hq
  refine ⟨q,?_⟩
  apply Additive.toMul.injective
  apply Subtype.ext
  change (firstIso17RealCircleHom (((q : ℝ) : FirstIso17RealCircle))).toMul = z.toMul.val
  rw [hq]
  exact congrArg Additive.toMul hx

private theorem firstIso17RationalTorsionKernel :
    firstIso17RationalTorsionMap.ker = AddSubgroup.zmultiples (1 : ℚ) := by
  rw [← firstIso17RationalToRealCircleKernel]
  ext q
  constructor
  · intro h
    change firstIso17RationalTorsionMap q = 0 at h
    have q0 := congrArg (fun z : Additive FirstIso17CircleTorsion => Additive.ofMul z.toMul.val) h
    change firstIso17RealCircleHom (firstIso17RationalToRealCircle q) = 0 at q0
    exact firstIso17RealCircleHomInjective (q0.trans firstIso17RealCircleHom.map_zero.symm)
  · intro h
    change firstIso17RationalToRealCircle q=0 at h
    change firstIso17RationalTorsionMap q=0
    apply Additive.toMul.injective
    apply Subtype.ext
    change (firstIso17RealCircleHom (firstIso17RationalToRealCircle q)).toMul = 1
    rw [h,map_zero]
    rfl

noncomputable def firstIsoExercise17CircleTorsionIsQModZ :
    FirstIsoRationalCircle ≃+ Additive FirstIso17CircleTorsion :=
  (QuotientAddGroup.quotientAddEquivOfEq firstIso17RationalTorsionKernel.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _ firstIso17RationalTorsionSurjective)

noncomputable def firstIsoExercise17SameTorsion : FirstIso17CircleTorsion ≃* FirstIso17ComplexTorsion := by
  let f : FirstIso17CircleTorsion →* FirstIso17ComplexTorsion :=
    { toFun := fun z => ⟨Circle.toUnits z.val,Circle.toUnits.isOfFinOrder z.property⟩
      map_one' := Subtype.ext (map_one Circle.toUnits)
      map_mul' := fun x y => Subtype.ext (map_mul Circle.toUnits x.val y.val) }
  have inj : Function.Injective Circle.toUnits := fun x y h => Circle.ext (congrArg (fun z : ℂˣ => (z : ℂ)) h)
  apply MulEquiv.ofBijective f
  constructor
  · intro x y he
    exact Subtype.ext (inj (congrArg Subtype.val he))
  · intro v
    have norm : ‖(v.val : ℂ)‖ = 1 :=
      ((Units.coeHom ℂ).isOfFinOrder v.property).norm_eq_one
    let x : Circle := ⟨v.val.val,mem_sphere_zero_iff_norm.mpr norm⟩
    have eq : Circle.toUnits x = v.val := Units.ext rfl
    have hx : IsOfFinOrder x := (inj.isOfFinOrder_iff (f := Circle.toUnits)).mp (eq.symm ▸ v.property)
    exact ⟨⟨x,hx⟩,Subtype.ext eq⟩

private theorem firstIso17CardCircle : Cardinal.mk Circle = 𝔠 := by
  rw [Cardinal.mk_congr Circle.argEquiv,Cardinal.mk_Ioc_real]
  linarith [Real.pi_pos]

private theorem firstIso17CardComplexUnits : Cardinal.mk ℂˣ = 𝔠 := by
  apply le_antisymm
  · rw [← Cardinal.mk_complex]
    exact Cardinal.mk_le_of_injective Units.val_injective
  · rw [← firstIso17CardCircle]
    exact Cardinal.mk_le_of_injective (fun x y h => Circle.ext (congrArg (fun z : ℂˣ => (z : ℂ)) h) :
      Function.Injective Circle.toUnits)

private theorem firstIso17CardQuotientByCountable {G : Type} [Group G] (T : Subgroup G)
    (card : Cardinal.mk G = 𝔠) (count : Cardinal.mk T ≤ ℵ₀) :
    Cardinal.mk (G ⧸ T) = 𝔠 := by
  have prod : Cardinal.mk (G ⧸ T) * Cardinal.mk T = 𝔠 := by
    have ep := Cardinal.mk_congr (Subgroup.groupEquivQuotientProdSubgroup (s := T))
    rw [Cardinal.mk_prod,Cardinal.lift_id,Cardinal.lift_id,card] at ep
    exact ep.symm
  have maxEq : max (Cardinal.mk (G ⧸ T)) (Cardinal.mk T) = 𝔠 := by
    rw [← Cardinal.mul_eq_max' (by rw [prod]; exact Cardinal.aleph0_le_continuum),prod]
  have le : Cardinal.mk (G ⧸ T) ≤ 𝔠 := by rw [← maxEq]; exact le_max_left _ _
  have ge : 𝔠 ≤ Cardinal.mk (G ⧸ T) := by
    have bad : Cardinal.mk T < 𝔠 := count.trans_lt Cardinal.aleph0_lt_continuum
    rcases max_eq_iff.mp maxEq with ⟨e,_⟩ | ⟨e,_⟩
    · exact e.symm.le
    · exact (bad.ne e).elim
  exact le_antisymm le ge

theorem firstIsoExercise17BothTorsionQuotientsContinuum :
    Cardinal.mk (Circle ⧸ FirstIso17CircleTorsion) = 𝔠 ∧
    Cardinal.mk (ℂˣ ⧸ FirstIso17ComplexTorsion) = 𝔠 := by
  have ratCard : Cardinal.mk ℚ = ℵ₀ := Cardinal.mk_denumerable ℚ
  have small : Cardinal.mk FirstIso17CircleTorsion ≤ ℵ₀ := by
    rw [← ratCard]
    exact Cardinal.mk_le_of_surjective (show Function.Surjective
      (fun q : ℚ => (firstIso17RationalTorsionMap q).toMul) from
        Additive.toMul.surjective.comp firstIso17RationalTorsionSurjective)
  exact ⟨firstIso17CardQuotientByCountable _ firstIso17CardCircle small,
    firstIso17CardQuotientByCountable _ firstIso17CardComplexUnits
      ((Cardinal.mk_congr firstIsoExercise17SameTorsion.toEquiv).symm.trans_le small)⟩

theorem firstIsoExercise17CircleAndComplexUnitsFromClassification
    (classification : ∀ (A B : Type) [CommGroup A] [CommGroup B],
      (∀ n > 0, Function.Surjective (fun a : A => a^n)) →
      (∀ n > 0, Function.Surjective (fun b : B => b^n)) →
      (ℵ₀ < Cardinal.mk (A ⧸ CommGroup.torsion A)) →
      Nonempty (CommGroup.torsion A ≃* CommGroup.torsion B) →
      Cardinal.mk (A ⧸ CommGroup.torsion A) = Cardinal.mk (B ⧸ CommGroup.torsion B) →
      Nonempty (A ≃* B)) : Nonempty (Circle ≃* ℂˣ) :=
  firstIsoExercise17QuotedClassificationApplication classification
    (firstIsoExercise17BothTorsionQuotientsContinuum.1.symm ▸ Cardinal.aleph0_lt_continuum)
    ⟨firstIsoExercise17SameTorsion⟩
    (firstIsoExercise17BothTorsionQuotientsContinuum.1.trans firstIsoExercise17BothTorsionQuotientsContinuum.2.symm)

end

section

open scoped Cardinal

private abbrev firstIso17TorsionQuotient (A : Type) [AddCommGroup A] := A ⧸ AddCommGroup.torsion A

private theorem firstIso17TorsionDivisible (A : Type) [AddCommGroup A]
    (divisible : ∀ n : ℕ, 0 < n → Function.Surjective (fun a : A => n • a))
    (n : ℕ) (np : 0 < n) :
    Function.Surjective (fun a : AddCommGroup.torsion A => n • a) := by
  intro t
  obtain ⟨m,mp,ann⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp t.property
  obtain ⟨x,hx⟩ := divisible n np t.val
  change n • x = t.val at hx
  have xTorsion : x ∈ AddCommGroup.torsion A :=
    isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨m*n,Nat.mul_pos mp np,by rwa [Nat.mul_comm m n,mul_nsmul,hx]⟩
  exact ⟨⟨x,xTorsion⟩,Subtype.ext hx⟩

private noncomputable def firstIso17SplitOffTorsion (A : Type) [AddCommGroup A]
    (divisible : ∀ n : ℕ, 0 < n → Function.Surjective (fun a : A => n • a)) :
    A ≃+ AddCommGroup.torsion A × firstIso17TorsionQuotient A := by
  let T := AddCommGroup.torsion A
  let : DivisibleBy T ℕ := divisibleByOfSMulRightSurj T ℕ (fun hn => firstIso17TorsionDivisible A divisible _ (Nat.pos_of_ne_zero hn))
  let : DivisibleBy T ℤ := AddGroup.divisibleByIntOfDivisibleByNat T
  let extension := (Module.Baer.of_divisible T).extension_property_addMonoidHom
    T.subtype Subtype.val_injective (AddMonoidHom.id T)
  let r := extension.choose
  have rr := extension.choose_spec
  let q := QuotientAddGroup.mk' T
  have retract (t : T) : r t.val = t := congrArg (fun h : T →+ T => h t) rr
  have qzero (t : T) : q t.val = 0 := (QuotientAddGroup.eq_zero_iff _).mpr t.property
  let p := r.prod q
  apply AddEquiv.ofBijective p
  constructor
  · intro x y he
    have rSame : r x = r y := congrArg Prod.fst he
    have qSame : q x = q y := congrArg Prod.snd he
    have m : x-y ∈ T := (QuotientAddGroup.eq_zero_iff _).mp (by
      change q (x-y)=0
      rw [map_sub,qSame,sub_self])
    have zero : r (x-y)=0 := by rw [map_sub,rSame,sub_self]
    have eq := retract ⟨x-y,m⟩
    change r (x-y) = ⟨x-y,m⟩ at eq
    rw [zero] at eq
    exact sub_eq_zero.mp (congrArg Subtype.val eq.symm)
  · rintro ⟨t,z⟩
    obtain ⟨x,hx⟩ := QuotientAddGroup.mk'_surjective T z
    let u : T := t-r x
    refine ⟨x+u.val,Prod.ext ?_ ?_⟩
    · change r (x+u.val)=t
      rw [map_add,retract]
      change r x + (t-r x)=t
      abel
    · change q (x+u.val)=z
      rw [map_add,qzero,add_zero,hx]

private theorem firstIso17QuotientNoTorsion (A : Type) [AddCommGroup A] {n : ℕ}
    (np : 0 < n) (x : firstIso17TorsionQuotient A) (ann : n • x=0) : x=0 := by
  let T := AddCommGroup.torsion A
  obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective T x
  have aT : n • a ∈ T := (QuotientAddGroup.eq_zero_iff _).mp (by
    change (QuotientAddGroup.mk' T) (n • a)=0
    rwa [map_nsmul])
  obtain ⟨m,mp,ha⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp aT
  exact (QuotientAddGroup.eq_zero_iff _).mpr
    (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨m*n,Nat.mul_pos mp np,by rwa [Nat.mul_comm m n,mul_nsmul]⟩)

private noncomputable def firstIso17QuotientToRationalSpace (A : Type) [AddCommGroup A]
    (divisible : ∀ n : ℕ, 0 < n → Function.Surjective (fun a : A => n • a)) :
    firstIso17TorsionQuotient A ≃+ DivisibleHull (firstIso17TorsionQuotient A) := by
  let Q := firstIso17TorsionQuotient A
  let f := DivisibleHull.coeAddMonoidHom Q
  apply AddEquiv.ofBijective f
  constructor
  · intro x y h
    change DivisibleHull.mk x 1 = DivisibleHull.mk y 1 at h
    obtain ⟨k,hk⟩ := DivisibleHull.mk_eq_mk.mp h
    change k.val • 1 • x = k.val • 1 • y at hk
    simp only [one_nsmul] at hk
    have hd : k.val • (x-y)=0 := by rw [nsmul_sub,hk,sub_self]
    exact sub_eq_zero.mp (firstIso17QuotientNoTorsion A k.property _ hd)
  · intro u
    induction u using DivisibleHull.ind with
    | mk x k =>
      obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective (AddCommGroup.torsion A) x
      obtain ⟨b,hb⟩ := divisible k.val k.property a
      change k.val • b = a at hb
      let q := QuotientAddGroup.mk' (AddCommGroup.torsion A)
      have hd : k.val • q b = q a := by rw [← map_nsmul,hb]
      refine ⟨q b,?_⟩
      change DivisibleHull.mk (q b) 1 = DivisibleHull.mk (q a) k
      exact DivisibleHull.mk_eq_mk.mpr ⟨1,by simpa using hd⟩

private theorem firstIso17ClassificationByTorsionAndUncountableQuotient
    (A B : Type) [CommGroup A] [CommGroup B]
    (divA : ∀ n > 0, Function.Surjective (fun a : A => a^n))
    (divB : ∀ n > 0, Function.Surjective (fun b : B => b^n))
    (large : ℵ₀ < Cardinal.mk (A ⧸ CommGroup.torsion A))
    (sameT : Nonempty (CommGroup.torsion A ≃* CommGroup.torsion B))
    (sameQ : Cardinal.mk (A ⧸ CommGroup.torsion A) = Cardinal.mk (B ⧸ CommGroup.torsion B)) :
    Nonempty (A ≃* B) := by
  let A' := Additive A
  let B' := Additive B
  have divA' : ∀ n : ℕ, 0 < n → Function.Surjective (fun a : A' => n • a) := divA
  have divB' : ∀ n : ℕ, 0 < n → Function.Surjective (fun b : B' => n • b) := divB
  let EA := firstIso17QuotientToRationalSpace A' divA'
  let EB := firstIso17QuotientToRationalSpace B' divB'
  have ca := Cardinal.mk_congr EA.toEquiv
  have cb := Cardinal.mk_congr EB.toEquiv
  have sizeA : Cardinal.mk (A ⧸ CommGroup.torsion A) = Cardinal.mk (DivisibleHull (firstIso17TorsionQuotient A')) := ca
  have sizeB : Cardinal.mk (B ⧸ CommGroup.torsion B) = Cardinal.mk (DivisibleHull (firstIso17TorsionQuotient B')) := cb
  have ra : Module.rank ℚ (DivisibleHull (firstIso17TorsionQuotient A')) =
      Cardinal.mk (DivisibleHull (firstIso17TorsionQuotient A')) := by
    apply Module.Free.rank_eq_mk_of_infinite_lt
    rw [Cardinal.mk_denumerable ℚ,← sizeA]
    simpa only [Cardinal.lift_id] using large
  have rb : Module.rank ℚ (DivisibleHull (firstIso17TorsionQuotient B')) =
      Cardinal.mk (DivisibleHull (firstIso17TorsionQuotient B')) := by
    apply Module.Free.rank_eq_mk_of_infinite_lt
    rw [Cardinal.mk_denumerable ℚ,← sizeB,← sameQ]
    simpa only [Cardinal.lift_id] using large
  let lin : DivisibleHull (firstIso17TorsionQuotient A') ≃ₗ[ℚ] DivisibleHull (firstIso17TorsionQuotient B') :=
    LinearEquiv.ofRankEq _ _ (ra.trans (sizeA.symm.trans (sameQ.trans (sizeB.trans rb.symm))))
  let qiso := EA.trans (lin.toAddEquiv.trans EB.symm)
  obtain ⟨tiso⟩ := sameT
  let tiso' : AddCommGroup.torsion A' ≃+ AddCommGroup.torsion B' := tiso.toAdditive
  let res := (firstIso17SplitOffTorsion A' divA').trans
    ((tiso'.prodCongr qiso).trans (firstIso17SplitOffTorsion B' divB').symm)
  exact ⟨res.toMultiplicative⟩

theorem firstIsoExercise17CircleAndComplexUnits :
    Nonempty (Circle ≃* ℂˣ) :=
  firstIsoExercise17CircleAndComplexUnitsFromClassification firstIso17ClassificationByTorsionAndUncountableQuotient

end

section

open Subgroup
open Arche.Lessons.Homomorphisms.KernelsAndProjections

theorem firstIsoExercise11SquaresCharacteristic (α : FirstIso11G ≃* FirstIso11G) :
    firstIso11N.map α.toMonoidHom = firstIso11N := by
  have sq : ∀ x : FirstIso11G, x ∈ ({1,firstIso11n} : Finset _) ↔ ∃ y : FirstIso11G, y^2=x := by decide
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨z,rfl⟩ := (sq y).mp hy
    exact (sq _).mpr ⟨α z,(map_pow α z 2).symm⟩
  · intro hx
    obtain ⟨z,rfl⟩ := (sq x).mp hx
    refine ⟨(α.symm z)^2,(sq _).mpr ⟨α.symm z,rfl⟩,?_⟩
    rw [MulEquiv.coe_toMonoidHom,map_pow,α.apply_symm_apply]

theorem firstIsoExercise13BothCoordinateProjectionsSurject {G : Type*} [Group G]
    (M N : Subgroup G) [M.Normal] [N.Normal] :
    Function.Surjective (fun z : (firstIsoExercise13Diagonal M N).range => z.val.1) ∧
    Function.Surjective (fun z : (firstIsoExercise13Diagonal M N).range => z.val.2) := by
  constructor
  · intro x
    obtain ⟨a,rfl⟩ := canonicalProjection_surjective M x
    exact ⟨⟨firstIsoExercise13Diagonal M N a,a,rfl⟩,rfl⟩
  · intro x
    obtain ⟨a,rfl⟩ := canonicalProjection_surjective N x
    exact ⟨⟨firstIsoExercise13Diagonal M N a,a,rfl⟩,rfl⟩

theorem firstIsoExercise13CRTFormula (m n : ℕ) (coprime : m.Coprime n) (x : ℤ) :
    firstIsoExercise13CoprimeCRT m n coprime (x : ZMod (m*n)) = ((x : ZMod m),(x : ZMod n)) := by
  unfold firstIsoExercise13CoprimeCRT
  have hx : (Int.quotientZMultiplesNatEquivZMod (m*n)).symm (x : ZMod (m*n)) =
    QuotientAddGroup.mk x := by
    apply (Int.quotientZMultiplesNatEquivZMod (m*n)).injective
    rw [AddEquiv.apply_symm_apply]
    rfl
  change _ = _
  rw [AddEquiv.trans_apply,hx]
  rfl

theorem firstIsoExercise15ExactProductFactors :
    Nonempty ((firstIso15Retraction.ker × firstIso15Retraction.range) ≃*
      (Multiplicative (ZMod 3) × Multiplicative (ZMod 2))) := by
  let k := firstIso15Retraction.ker
  let s := firstIso15Retraction.range
  let K := (Finset.univ : Finset FirstIso15S3).filter fun x => firstIso15Retraction x=1
  let S := (Finset.univ : Finset FirstIso15S3).image firstIso15Retraction
  have sizeK : Nat.card k=3 :=
    (Nat.subtype_card K (fun x => by change x ∈ K ↔ firstIso15Retraction x=1; simp [K])).trans (by decide)
  have sizeS : Nat.card s=2 :=
    (Nat.subtype_card S (fun x => by change x ∈ S ↔ ∃ y, firstIso15Retraction y=x; simp [S])).trans (by decide)
  let a : k := ⟨firstIso15t*firstIso15u,by change firstIso15Retraction (firstIso15t*firstIso15u)=1; decide⟩
  let b : s := ⟨firstIso15t,firstIso15t,by decide⟩
  have ordA : orderOf a=3 := by
    rw [← orderOf_injective k.subtype k.subtype_injective]
    exact orderOf_eq_prime (by decide) (by decide)
  have ordB : orderOf b=2 := by
    rw [← orderOf_injective s.subtype s.subtype_injective]
    exact orderOf_eq_prime (by decide) (by decide)
  let e1 : Multiplicative (ZMod 3) ≃* k := ((ZMod.ringEquivCongr sizeK.symm).toAddEquiv.toMultiplicative).trans
    (zmodCyclicMulEquiv (isCyclic_of_orderOf_eq_card a (ordA.trans sizeK.symm)))
  let e2 : Multiplicative (ZMod 2) ≃* s := ((ZMod.ringEquivCongr sizeS.symm).toAddEquiv.toMultiplicative).trans
    (zmodCyclicMulEquiv (isCyclic_of_orderOf_eq_card b (ordB.trans sizeS.symm)))
  exact ⟨e1.symm.prodCongr e2.symm⟩

end

end Arche.Lessons.Homomorphisms.FirstIsomorphism
