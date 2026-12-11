import Mathlib
import Arche.Lessons.Homomorphisms.FirstIsomorphism
import Arche.Lessons.Homomorphisms.KernelsAndProjections
import Arche.Lessons.Cosets.QuotientByCentre

namespace Arche.Lessons.Homomorphisms.Automorphisms

open Subgroup
open Arche.Lessons.Homomorphisms.FirstIsomorphism
open Arche.Lessons.Homomorphisms.KernelsAndProjections

section Basics

variable {G : Type*} [Group G]

-- automorphism-group.proof-subgroup-of-sym
def multiplicativePermutations (G : Type*) [Group G] : Subgroup (Equiv.Perm G) where
  carrier := {f | ∀ x y, f (x*y) = f x * f y}
  one_mem' := fun _ _ => rfl
  mul_mem' := fun {f g} hf hg x y => by
    have mulF : ∀ a b, f (a*b) = f a * f b := hf
    have mulG : ∀ a b, g (a*b) = g a * g b := hg
    change f (g (x*y)) = f (g x) * f (g y)
    rw [mulG,mulF]
  inv_mem' := fun {f} hf x y => by
    apply f.injective
    change f (f.symm (x*y)) = f (f.symm x * f.symm y)
    rw [hf]
    simp only [Equiv.apply_symm_apply]

def automorphismsAsMultiplicativePermutations (G : Type*) [Group G] :
    MulAut G ≃* multiplicativePermutations G where
  toFun f := ⟨f.toEquiv, f.map_mul⟩
  invFun f := { f.val with map_mul' := f.property }
  left_inv f := by ext x; rfl
  right_inv f := Subtype.ext (by rfl)
  map_mul' f g := Subtype.ext (by rfl)

private theorem conjugationComposeValue (g h x : G) :
    g*(h*x*h⁻¹)*g⁻¹ = (g*h)*x*(g*h)⁻¹ := by group

-- conjugation-automorphism.proof-compute
def conjugationAutomorphism (g : G) : MulAut G where
  toFun x := g*x*g⁻¹
  invFun x := g⁻¹*x*(g⁻¹)⁻¹
  left_inv x := by
    change g⁻¹*(g*x*g⁻¹)*(g⁻¹)⁻¹ = x
    rw [conjugationComposeValue]
    simp
  right_inv x := by
    change g*(g⁻¹*x*(g⁻¹)⁻¹)*g⁻¹ = x
    rw [conjugationComposeValue]
    simp
  map_mul' x y := by group

def conjugationHom (G : Type*) [Group G] : G →* MulAut G where
  toFun := conjugationAutomorphism
  map_one' := by ext x; change (1 : G)*x*1⁻¹ = x; simp
  map_mul' g h := by ext x; exact (conjugationComposeValue g h x).symm

theorem conjugationInverse (g : G) :
    (conjugationAutomorphism g)⁻¹ = conjugationAutomorphism g⁻¹ := by
  ext x
  rfl

theorem conjugationKernel (G : Type*) [Group G] : (conjugationHom G).ker = center G := by
  ext g
  change conjugationAutomorphism g = 1 ↔ g ∈ center G
  rw [Subgroup.mem_center_iff]
  constructor
  · intro h x
    have e : g*x*g⁻¹ = x := congrArg (fun f : MulAut G => f x) h
    calc
      x*g = (g*x*g⁻¹)*g := by rw [e]
      _ = g*x := by group
  · intro h
    ext x
    change g*x*g⁻¹ = x
    rw [← h x,mul_assoc,mul_inv_cancel,mul_one]

abbrev innerAutomorphisms (G : Type*) [Group G] : Subgroup (MulAut G) :=
  (conjugationHom G).range

theorem conjugatingAConjugation (f : MulAut G) (a : G) :
    f * conjugationAutomorphism a * f⁻¹ = conjugationAutomorphism (f a) := by
  ext x
  change f (a*f.symm x*a⁻¹) = f a*x*(f a)⁻¹
  rw [map_mul,map_mul,map_inv,f.apply_symm_apply]

instance innerAutomorphismsNormal (G : Type*) [Group G] : (innerAutomorphisms G).Normal := by
  constructor
  rintro _ ⟨a,rfl⟩ f
  exact ⟨f a,(conjugatingAConjugation f a).symm⟩

private def conjugationOntoInner (G : Type*) [Group G] : G →* innerAutomorphisms G :=
  (conjugationHom G).rangeRestrict

private theorem conjugationOntoInnerSurjective (G : Type*) [Group G] :
    Function.Surjective (conjugationOntoInner G) := by
  rintro ⟨_,x,rfl⟩
  exact ⟨x,rfl⟩

-- inner-automorphisms.proof-first-isomorphism
noncomputable def innerIsoByFirstIso (G : Type*) [Group G] :
    G ⧸ center G ≃* innerAutomorphisms G := by
  let c := conjugationOntoInner G
  have ker : c.ker = center G := by
    rw [show c.ker = (conjugationHom G).ker from MonoidHom.ker_rangeRestrict _,conjugationKernel]
  exact (QuotientGroup.quotientMulEquivOfEq ker.symm).trans
    (firstIsoOntoTarget c (conjugationOntoInnerSurjective G))

theorem orderOfInnerFromCentre [Finite G] :
    Nat.card (innerAutomorphisms G) = Nat.card G / Nat.card (center G) := by
  rw [← Nat.card_congr (innerIsoByFirstIso G).toEquiv,← Subgroup.index_eq_card,Subgroup.index_eq_card_div]

theorem sameConjugationIffSameCentralCoset (g h : G) :
    conjugationOntoInner G g = conjugationOntoInner G h ↔ (g : G ⧸ center G) = h := by
  let c := conjugationHom G
  have underlying : conjugationOntoInner G g = conjugationOntoInner G h ↔ c g = c h :=
    ⟨congrArg Subtype.val,fun e => Subtype.ext e⟩
  rw [underlying, eq_comm (a := (g : G ⧸ center G)), QuotientGroup.eq]
  have hc : center G = c.ker := (conjugationKernel G).symm
  rw [hc,MonoidHom.mem_ker,map_mul,map_inv,inv_mul_eq_one]
  exact eq_comm

-- inner-automorphisms.proof-cosets-of-centre
noncomputable def innerIsoByComparingCosets (G : Type*) [Group G] :
    G ⧸ center G ≃* innerAutomorphisms G := by
  let c := conjugationOntoInner G
  let q : G ⧸ center G → innerAutomorphisms G := Quotient.lift c
    (fun _ _ h => (sameConjugationIffSameCentralCoset _ _).mpr (Quotient.sound h))
  let hom : G ⧸ center G →* innerAutomorphisms G :=
    { toFun := q
      map_one' := c.map_one
      map_mul' := fun a b => Quotient.inductionOn₂ a b fun x y => c.map_mul x y }
  refine MulEquiv.ofBijective hom ⟨?_,?_⟩
  · intro a b
    exact Quotient.inductionOn₂ a b fun _ _ h => (sameConjugationIffSameCentralCoset _ _).mp h
  · intro b
    obtain ⟨x,rfl⟩ := conjugationOntoInnerSurjective G b
    exact ⟨x,rfl⟩

abbrev outerAutomorphisms (G : Type*) [Group G] := MulAut G ⧸ innerAutomorphisms G

-- outer-automorphism-group.proof-quotient-by-normal
theorem sameOuterAutomorphismIffInnerDifference (f g : MulAut G) :
    (f : outerAutomorphisms G) = g ↔ ∃ k ∈ innerAutomorphisms G, f = g*k := by
  rw [eq_comm (a := (f : outerAutomorphisms G)),QuotientGroup.eq]
  constructor
  · intro h
    exact ⟨g⁻¹*f,h,by group⟩
  · rintro ⟨k,hk,rfl⟩
    rwa [inv_mul_cancel_left]

theorem outerTrivialIffAllInner :
    Subsingleton (outerAutomorphisms G) ↔ innerAutomorphisms G = ⊤ := by
  constructor
  · intro hs
    apply top_unique
    intro f _
    exact QuotientGroup.eq_one_iff _ |>.mp (hs.allEq (f : outerAutomorphisms G) 1)
  · intro h
    constructor
    intro x y
    refine Quotient.inductionOn₂ x y fun f g => QuotientGroup.eq.mpr ?_
    rw [h]
    exact Subgroup.mem_top _

theorem groupCommutesIffInnerTrivial :
    (∀ x y : G, x*y = y*x) ↔ innerAutomorphisms G = ⊥ := by
  constructor
  · intro comm
    apply bot_unique
    rintro _ ⟨a,rfl⟩
    apply Subgroup.mem_bot.mpr
    change a ∈ (conjugationHom G).ker
    rw [conjugationKernel,Subgroup.mem_center_iff]
    exact fun x => comm x a
  · intro h x y
    have belongs : conjugationHom G y ∈ innerAutomorphisms G := ⟨y,rfl⟩
    rw [h] at belongs
    have ker : y ∈ (conjugationHom G).ker := Subgroup.mem_bot.mp belongs
    rw [conjugationKernel,Subgroup.mem_center_iff] at ker
    exact ker x

noncomputable def abelianOuterIso (comm : ∀ x y : G, x*y = y*x) :
    MulAut G ≃* outerAutomorphisms G := by
  let π := canonicalProjection (innerAutomorphisms G)
  have ker : π.ker = ⊥ := (canonicalProjection_kernel _).trans (groupCommutesIffInnerTrivial.mp comm)
  exact MulEquiv.ofBijective π ⟨(MonoidHom.ker_eq_bot_iff π).mp ker, canonicalProjection_surjective _⟩

-- inn-not-cyclic.proof-through-central-quotient
theorem cyclicInnerTrivialThroughCentre (cyclic : IsCyclic (innerAutomorphisms G)) :
    innerAutomorphisms G = ⊥ := by
  have qcyc : IsCyclic (G ⧸ center G) := (innerIsoByFirstIso G).symm.isCyclic.mp cyclic
  exact groupCommutesIffInnerTrivial.mp
    (Arche.Lessons.Cosets.QuotientByCentre.cyclicQuotientByCentreByPowerProducts qcyc).1

-- inn-not-cyclic.proof-inside-inn
theorem cyclicInnerTrivialByPowerProducts (cyclic : IsCyclic (innerAutomorphisms G)) :
    innerAutomorphisms G = ⊥ := by
  obtain ⟨c,gen⟩ := isCyclic_iff_exists_zpowers_eq_top.mp cyclic
  obtain ⟨a,rfl⟩ := conjugationOntoInnerSurjective G c
  let f := conjugationOntoInner G
  have split (x : G) : ∃ m : ℤ, ∃ z ∈ center G, x = a^m*z := by
    have belongs : f x ∈ zpowers (f a) := gen ▸ Subgroup.mem_top _
    obtain ⟨m,hm⟩ := mem_zpowers_iff.mp belongs
    have central : (a^m)⁻¹*x ∈ center G := by
      rw [← conjugationKernel]
      change conjugationHom G ((a^m)⁻¹*x) = 1
      rw [map_mul,map_inv]
      apply inv_mul_eq_one.mpr
      exact congrArg Subtype.val ((f.map_zpow a m).trans hm)
    exact ⟨m,(a^m)⁻¹*x,central,by group⟩
  apply groupCommutesIffInnerTrivial.mp
  intro x y
  obtain ⟨m,z,hz,rfl⟩ := split x
  obtain ⟨n,w,hw,rfl⟩ := split y
  calc
    (a^m*z)*(a^n*w) = (a^m*a^n)*(z*w) := by
      rw [mul_assoc, ← mul_assoc z, (Subgroup.mem_center_iff.mp hz (a^n)).symm]
      group
    _ = (a^n*a^m)*(w*z) := by
      rw [← zpow_add,← zpow_add,add_comm m n,Subgroup.mem_center_iff.mp hw z]
    _ = a^n*((a^m*w)*z) := by group
    _ = a^n*((w*a^m)*z) := by rw [Subgroup.mem_center_iff.mp hw (a^m)]
    _ = (a^n*w)*(a^m*z) := by group

end Basics

section

open Subgroup

section ClassPreservation

variable {G : Type*} [Group G]

def conjugacyClassSet (x : G) : Set G := {y | ∃ g : G, g*x*g⁻¹ = y}

theorem orderStratumPreserved (f : MulAut G) (n : ℕ) :
    f '' {x : G | orderOf x = n} = {x : G | orderOf x = n} := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (f.orderOf_eq x).trans hx
  · intro hy
    refine ⟨f.symm y, (f.symm.orderOf_eq y).trans hy, f.apply_symm_apply y⟩

theorem centrePreservedByAutomorphisms (f : MulAut G) :
    (center G).map f.toMonoidHom = center G := by
  have preserve (e : MulAut G) (x : G) (hx : x ∈ center G) : e x ∈ center G := by
    rw [Subgroup.mem_center_iff] at hx ⊢
    intro y
    obtain ⟨z,rfl⟩ := e.surjective y
    rw [← map_mul,← map_mul,hx]
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact preserve f x hx
  · intro hy
    exact ⟨f.symm y,preserve f.symm y hy,f.apply_symm_apply y⟩

-- automorphisms-permute-classes.proof-push-through-f
theorem automorphismMapsConjugacyClass (f : MulAut G) (x : G) :
    f '' conjugacyClassSet x = conjugacyClassSet (f x) := by
  have push (g : G) : f (g*x*g⁻¹) = f g*f x*(f g)⁻¹ := by
    rw [map_mul,map_mul,map_inv]
  ext y
  constructor
  · rintro ⟨z,⟨g,rfl⟩,rfl⟩
    exact ⟨f g,(push g).symm⟩
  · rintro ⟨h,rfl⟩
    obtain ⟨g,rfl⟩ := f.surjective h
    exact ⟨g*x*g⁻¹,⟨g,rfl⟩,push g⟩

noncomputable def conjugacyClassSizePreserved (f : MulAut G) (x : G) :
    conjugacyClassSet x ≃ conjugacyClassSet (f x) := by
  apply Equiv.ofBijective
    (fun z => ⟨f z, automorphismMapsConjugacyClass f x ▸ ⟨z,z.property,rfl⟩⟩)
  refine ⟨fun a b e => Subtype.ext (f.injective (congrArg Subtype.val e)), ?_⟩
  intro y
  have hy : (y : G) ∈ f '' conjugacyClassSet x :=
    (automorphismMapsConjugacyClass f x).symm ▸ y.property
  obtain ⟨z,hz,eq⟩ := hy
  exact ⟨⟨z,hz⟩,Subtype.ext eq⟩

theorem conjugationPreservesEachClass (g x : G) :
    conjugationAutomorphism g '' conjugacyClassSet x = conjugacyClassSet x := by
  rw [automorphismMapsConjugacyClass]
  change conjugacyClassSet (g*x*g⁻¹) = conjugacyClassSet x
  ext y
  constructor
  · rintro ⟨k,rfl⟩
    exact ⟨k*g,(conjugationComposeValue k g x).symm⟩
  · rintro ⟨k,rfl⟩
    refine ⟨k*g⁻¹,?_⟩
    rw [conjugationComposeValue]
    simp

end ClassPreservation

section FixedPointProofs

variable {G : Type*} [Group G]

-- inversion-automorphism.proof-cancel
theorem inversionMultiplicativeIffCommutes :
    (∀ x y : G, (x*y)⁻¹ = x⁻¹*y⁻¹) ↔ (∀ x y : G, x*y = y*x) := by
  constructor
  · intro h x y
    have e := h y⁻¹ x⁻¹
    rw [mul_inv_rev,inv_inv,inv_inv] at e
    exact e
  · intro h x y
    rw [mul_inv_rev,h]

def inversionAutomorphism (comm : ∀ x y : G, x*y = y*x) : MulAut G where
  toFun := Inv.inv
  invFun := Inv.inv
  left_inv := inv_inv
  right_inv := inv_inv
  map_mul' := inversionMultiplicativeIffCommutes.mpr comm

theorem squaringMultiplicativeIffCommutes :
    (∀ x y : G, (x*y)^2 = x^2*y^2) ↔ (∀ x y : G, x*y = y*x) := by
  constructor
  · intro h x y
    have e := congrArg (fun z : G => x⁻¹*z*y⁻¹) (h x y)
    calc
      x*y = x⁻¹*(x^2*y^2)*y⁻¹ := by simp only [pow_two]; group
      _ = x⁻¹*(x*y)^2*y⁻¹ := e.symm
      _ = y*x := by simp only [pow_two]; group
  · intro h x y
    exact (show Commute x y from h x y).mul_pow 2

def automorphismDifference (f : MulAut G) (a : G) : G := a⁻¹*f a

def automorphismFixedSubgroup (f : MulAut G) : Subgroup G where
  carrier := {a | f a = a}
  one_mem' := f.map_one
  mul_mem' := fun {a b} ha hb => by
    change f a = a at ha
    change f b = b at hb
    change f (a*b) = a*b
    rw [map_mul,ha,hb]
  inv_mem' := fun {a} ha => by
    change f a = a at ha
    change f a⁻¹ = a⁻¹
    rw [map_inv,ha]

theorem sameDifferenceIffFixed (f : MulAut G) (a b : G) :
    automorphismDifference f a = automorphismDifference f b ↔
      b*a⁻¹ ∈ automorphismFixedSubgroup f := by
  change a⁻¹*f a = b⁻¹*f b ↔ f (b*a⁻¹) = b*a⁻¹
  rw [map_mul,map_inv]
  constructor
  · intro e
    calc
      f b*(f a)⁻¹ = b*(b⁻¹*f b)*(f a)⁻¹ := by group
      _ = b*(a⁻¹*f a)*(f a)⁻¹ := by rw [← e]
      _ = b*a⁻¹ := by group
  · intro e
    calc
      a⁻¹*f a = b⁻¹*(b*a⁻¹)*f a := by group
      _ = b⁻¹*(f b*(f a)⁻¹)*f a := by rw [← e]
      _ = b⁻¹*f b := by group

-- fixed-point-free-automorphism.proof-injective-then-count
theorem automorphismDifferenceInjective (f : MulAut G)
    (fixed : ∀ a : G, f a = a → a = 1) : Function.Injective (automorphismDifference f) := by
  intro a b equal
  have e := fixed _ ((sameDifferenceIffFixed f a b).mp equal)
  exact (mul_inv_eq_one.mp e).symm

theorem automorphismDifferenceBijective [Finite G] (f : MulAut G)
    (fixed : ∀ a : G, f a = a → a = 1) : Function.Bijective (automorphismDifference f) := by
  let := Fintype.ofFinite G
  exact ⟨automorphismDifferenceInjective f fixed,
    Finite.injective_iff_surjective.mp (automorphismDifferenceInjective f fixed)⟩

theorem fixedPointFreeInvolutionIsInversion [Finite G] (f : MulAut G)
    (fixed : ∀ a : G, f a = a → a = 1) (invol : Function.Involutive f) :
    (∀ x : G, f x = x⁻¹) ∧ (∀ x y : G, x*y = y*x) ∧ Odd (Nat.card G) := by
  have acts (x : G) : f x = x⁻¹ := by
    obtain ⟨a,rfl⟩ := (automorphismDifferenceBijective f fixed).2 x
    unfold automorphismDifference
    rw [map_mul,map_inv,invol,mul_inv_rev,inv_inv]
  have comm : ∀ x y : G, x*y = y*x := inversionMultiplicativeIffCommutes.mp fun x y => by
    rw [← acts (x*y),map_mul,acts x,acts y]
  refine ⟨acts,comm,?_⟩
  by_contra notOdd
  have even : Even (Nat.card G) := Nat.not_odd_iff_even.mp notOdd
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨t,ht⟩ := exists_prime_orderOf_dvd_card' 2 (even_iff_two_dvd.mp even)
  have sq : t*t = 1 := by rw [← pow_two,← ht,pow_orderOf_eq_one]
  have self : t⁻¹ = t := mul_eq_one_iff_inv_eq.mp sq
  have tis1 := fixed t ((acts t).trans self)
  subst t
  simp at ht

open scoped Pointwise
open MulOpposite

-- fixed-point-free-automorphism.proof-fibres-of-phi
theorem differenceFibreIsRightCoset (f : MulAut G) (a : G) :
    {b | automorphismDifference f b = automorphismDifference f a} =
      op a • (automorphismFixedSubgroup f : Set G) := by
  ext b
  rw [Set.mem_ofPred_eq,eq_comm (a := automorphismDifference f b),
    sameDifferenceIffFixed,mem_rightCoset_iff]
  rfl

noncomputable def differenceValuesCountCosets (f : MulAut G) :
    (G ⧸ automorphismFixedSubgroup f) ≃ Set.range (automorphismDifference f) := by
  let F := automorphismFixedSubgroup f
  let mapRep (x : G) : Set.range (automorphismDifference f) :=
    ⟨automorphismDifference f x⁻¹,⟨x⁻¹,rfl⟩⟩
  have same (a b : G) : (a : G ⧸ F) = b ↔ mapRep a = mapRep b := by
    rw [QuotientGroup.eq]
    constructor
    · intro h
      apply Subtype.ext
      apply (sameDifferenceIffFixed f a⁻¹ b⁻¹).mpr
      have h' := F.inv_mem h
      simpa only [mul_inv_rev,inv_inv] using h'
    · intro h
      have m := (sameDifferenceIffFixed f a⁻¹ b⁻¹).mp (congrArg Subtype.val h)
      have h' : (a⁻¹*b)⁻¹ ∈ F := by simpa only [mul_inv_rev,inv_inv] using m
      simpa only [inv_inv] using F.inv_mem h'
  let mapQuot : G ⧸ F → Set.range (automorphismDifference f) :=
    Quotient.lift mapRep (fun a b h => (same a b).mp (Quotient.sound h))
  refine Equiv.ofBijective mapQuot ⟨?_,?_⟩
  · exact fun a b => Quotient.inductionOn₂ a b fun x y h => (same x y).mpr h
  · rintro ⟨_,x,rfl⟩
    refine ⟨(x⁻¹ : G),Subtype.ext ?_⟩
    change automorphismDifference f (x⁻¹)⁻¹ = automorphismDifference f x
    rw [inv_inv]

theorem differenceValueCardinality (f : MulAut G) :
    Nat.card (Set.range (automorphismDifference f)) = (automorphismFixedSubgroup f).index :=
  (Nat.card_congr (differenceValuesCountCosets f)).symm

end FixedPointProofs

end

section

open Subgroup

section NamedProofSupplement

variable {G : Type*} [Group G]

noncomputable def innerIsoOnCentrelessGroup (h : center G = ⊥) : G ≃* innerAutomorphisms G := by
  let c := conjugationOntoInner G
  have inj : Function.Injective c := by
    intro x y he
    have same := (sameConjugationIffSameCentralCoset x y).mp he
    rw [QuotientGroup.eq,h,Subgroup.mem_bot,inv_mul_eq_one] at same
    exact same
  exact MulEquiv.ofBijective c ⟨inj,conjugationOntoInnerSurjective G⟩

theorem automorphismMovingElementToDifferentClassIsOuter (f : MulAut G) (x : G)
    (moved : f x ∉ conjugacyClassSet x) : f ∉ innerAutomorphisms G := by
  rintro ⟨a,rfl⟩
  exact moved ⟨a,rfl⟩

theorem automorphismDifferenceInjectiveIffTrivialFixed (f : MulAut G) :
    Function.Injective (automorphismDifference f) ↔ ∀ a : G, f a = a → a = 1 := by
  constructor
  · intro inj a ha
    apply inj
    have eq : automorphismDifference f 1 = automorphismDifference f a :=
      (sameDifferenceIffFixed f 1 a).mpr (show f (a*1⁻¹) = a*1⁻¹ by simpa only [inv_one,mul_one] using ha)
    exact eq.symm
  · exact automorphismDifferenceInjective f

-- fixed-point-free-automorphism.proof-fibres-of-phi, the separate finite count.
theorem automorphismDifferenceBijectiveByFibreCount [Finite G] (f : MulAut G)
    (fixed : ∀ a : G, f a = a → a = 1) : Function.Bijective (automorphismDifference f) := by
  let F := automorphismFixedSubgroup f
  have trivial : F = ⊥ := by
    apply bot_unique
    exact fun x hx => Subgroup.mem_bot.mpr (fixed x hx)
  have size := differenceValueCardinality f
  change Nat.card (Set.range (automorphismDifference f)) = F.index at size
  rw [trivial,Subgroup.index_bot] at size
  let includeRange : Set.range (automorphismDifference f) → G := Subtype.val
  have fills : Function.Surjective includeRange :=
    ((Nat.bijective_iff_injective_and_card includeRange).mpr ⟨Subtype.val_injective,size⟩).surjective
  refine ⟨automorphismDifferenceInjective f fixed, fun x => ?_⟩
  obtain ⟨⟨_,y,rfl⟩,rfl⟩ := fills x
  exact ⟨y,rfl⟩

end NamedProofSupplement

end

section

section SmallAutomorphismActions

open Finset Subgroup

private def auRestrict {G : Type*} [Group G] {P : G → Prop}
    (stable : ∀ (f : MulAut G) (x : G), P (f x) ↔ P x) :
    MulAut G →* Equiv.Perm {x : G // P x} where
  toFun f :=
    { toFun := fun x => ⟨f x.val, (stable f _).mpr x.property⟩
      invFun := fun x => ⟨f.symm x.val, (stable f.symm _).mpr x.property⟩
      left_inv := fun _ => Subtype.ext (f.symm_apply_apply _)
      right_inv := fun _ => Subtype.ext (f.apply_symm_apply _) }
  map_one' := Equiv.ext (fun _ => Subtype.ext rfl)
  map_mul' _ _ := Equiv.ext (fun _ => Subtype.ext rfl)

private theorem auAutFinite (G : Type*) [Group G] [Finite G] : Finite (MulAut G) := by
  apply Finite.of_injective (fun f : MulAut G => f.toEquiv)
  intro x y h
  exact MulEquiv.ext (fun g => DFunLike.congr_fun h g)

private theorem auPermutationCardThree {X : Type*} [Fintype X] (h : Nat.card X = 3) :
    Nat.card (Equiv.Perm X) = 6 := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_perm, ← Nat.card_eq_fintype_card, h]
  rfl

abbrev AutomorphismsS3 := Equiv.Perm (Fin 3)
def automorphismsS3t12 : AutomorphismsS3 := Equiv.swap 0 1
def automorphismsS3t13 : AutomorphismsS3 := Equiv.swap 0 2
def automorphismsS3t23 : AutomorphismsS3 := Equiv.swap 1 2
def automorphismsS3cycle : AutomorphismsS3 := automorphismsS3t12 * automorphismsS3t23
private abbrev AuS3 := AutomorphismsS3
private abbrev auT := automorphismsS3t12
private abbrev auU := automorphismsS3t13
private abbrev auV := automorphismsS3t23
private abbrev auP := automorphismsS3cycle

private def auTranspositions : Finset AuS3 := {auT, auU, auV}
private def auThreeCycles : Finset AuS3 := {auP, auP⁻¹}

private theorem auPrimeOrderCharacterization {G : Type*} [Group G] (p : ℕ) [Fact (Nat.Prime p)] (g : G) :
    orderOf g = p ↔ g^p = 1 ∧ g ≠ 1 := by
  constructor
  · intro order
    constructor
    · simpa only [order] using pow_orderOf_eq_one g
    · intro one
      rw [one, orderOf_one] at order
      exact (Fact.out : Nat.Prime p).ne_one order.symm
  · rintro ⟨hp,he⟩
    exact orderOf_eq_prime (p := p) hp he

private theorem auTranspositionsHaveOrderTwo (x : AuS3) :
    x ∈ auTranspositions ↔ orderOf x = 2 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [auPrimeOrderCharacterization]
  exact (by decide : ∀ x : AuS3, x ∈ auTranspositions ↔ x^2 = 1 ∧ x ≠ 1) x

private theorem auThreeCyclesHaveOrderThree (x : AuS3) :
    x ∈ auThreeCycles ↔ orderOf x = 3 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [auPrimeOrderCharacterization]
  exact (by decide : ∀ x : AuS3, x ∈ auThreeCycles ↔ x^3 = 1 ∧ x ≠ 1) x

private theorem auTranspositionsStable (f : MulAut AuS3) (x : AuS3) :
    f x ∈ auTranspositions ↔ x ∈ auTranspositions := by
  rw [auTranspositionsHaveOrderTwo, auTranspositionsHaveOrderTwo]
  change orderOf (f.toMonoidHom x) = 2 ↔ _
  rw [orderOf_injective f.toMonoidHom f.injective]

private def auS3Action : MulAut AuS3 →* Equiv.Perm auTranspositions :=
  auRestrict auTranspositionsStable

private theorem auS3AutomorphismFromGenerators (f g : MulAut AuS3)
    (ht : f auT = g auT) (hp : f auP = g auP) : f = g := by
  apply MulEquiv.ext
  intro x
  have words : ∀ x : AuS3, ∃ k : Fin 3, x = auP^k.val ∨ x = auT*auP^k.val := by decide
  obtain ⟨k, rfl | rfl⟩ := words x
  · rw [map_pow, map_pow, hp]
  · rw [map_mul, map_mul, map_pow, map_pow, ht, hp]

theorem automorphismsS3ConjugationTable :
    (fun g : Fin 6 => (conjugationAutomorphism (![1,auT,auU,auV,auP,auP⁻¹] g)) ∘
      (![auT,auU,auV] : Fin 3 → AuS3)) =
      ![![auT,auU,auV], ![auT,auV,auU], ![auV,auU,auT],
         ![auU,auT,auV], ![auV,auT,auU], ![auU,auV,auT]] := by
  funext g x
  exact (by decide : ∀ (g : Fin 6) (x : Fin 3),
    (![1,auT,auU,auV,auP,auP⁻¹] g : AuS3) * ![auT,auU,auV] x *
      (![1,auT,auU,auV,auP,auP⁻¹] g : AuS3)⁻¹ =
      (![![auT,auU,auV], ![auT,auV,auU], ![auV,auU,auT],
         ![auU,auT,auV], ![auV,auT,auU], ![auU,auV,auT]] : Fin 6 → Fin 3 → AuS3) g x) g x

theorem automorphismsS3CentreTrivial : center AuS3 = ⊥ := by
  ext x
  rw [Subgroup.mem_center_iff, Subgroup.mem_bot]
  exact (by decide : ∀ x : AuS3, (∀ y : AuS3, y*x = x*y) ↔ x = 1) x

private theorem auS3ConjugationInjective : Function.Injective (conjugationHom AuS3) := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  rw [conjugationKernel, automorphismsS3CentreTrivial]

private theorem auS3ActionInjective : Function.Injective auS3Action := by
  intro f g equality
  have h (x : AuS3) (member : x ∈ auTranspositions) : f x = g x :=
    congrArg (fun p : Equiv.Perm auTranspositions => (p ⟨x,member⟩).val) equality
  apply auS3AutomorphismFromGenerators f g
  · exact h auT (by decide)
  · rw [show auP = auT * auV from rfl, map_mul, map_mul, h auT (by decide), h auV (by decide)]

theorem automorphismsS3CountByAction :
    Nat.card (MulAut AuS3) = 6 ∧ Function.Injective auS3Action ∧
    Function.Surjective (conjugationHom AuS3) := by
  let : Finite (MulAut AuS3) := auAutFinite AuS3
  have six : Nat.card AuS3 = 6 := Nat.card_eq_fintype_card.trans (by decide)
  have size := auPermutationCardThree ((Nat.card_eq_finsetCard auTranspositions).trans (by decide))
  have low := Nat.card_le_card_of_injective _ auS3ConjugationInjective
  have high := Nat.card_le_card_of_injective _ auS3ActionInjective
  rw [six] at low
  rw [size] at high
  have count : Nat.card (MulAut AuS3) = 6 := le_antisymm high low
  exact ⟨count,auS3ActionInjective,
    ((Nat.bijective_iff_injective_and_card _).mpr ⟨auS3ConjugationInjective,six.trans count.symm⟩).surjective⟩

private def auS3GeneratorImages (f : MulAut AuS3) : auTranspositions × auThreeCycles :=
  (⟨f auT, (auTranspositionsStable f _).mpr (by decide)⟩, ⟨f auP, by
    rw [auThreeCyclesHaveOrderThree]
    change orderOf (f.toMonoidHom auP) = 3
    rw [orderOf_injective f.toMonoidHom f.injective, ← auThreeCyclesHaveOrderThree]
    decide⟩)

theorem automorphismsS3CountByGeneratorImages :
    Function.Injective auS3GeneratorImages ∧ Nat.card (MulAut AuS3) = 6 ∧
    Function.Surjective (conjugationHom AuS3) := by
  let : Finite (MulAut AuS3) := auAutFinite AuS3
  have inj : Function.Injective auS3GeneratorImages := by
    intro f g h
    exact auS3AutomorphismFromGenerators f g (congrArg (fun x => x.1.val) h)
      (congrArg (fun x => x.2.val) h)
  have low := Nat.card_le_card_of_injective _ auS3ConjugationInjective
  have high := Nat.card_le_card_of_injective _ inj
  have six : Nat.card AuS3 = 6 := Nat.card_eq_fintype_card.trans (by decide)
  have t : Nat.card auTranspositions = 3 := (Nat.card_eq_finsetCard auTranspositions).trans (by decide)
  have p : Nat.card auThreeCycles = 2 := (Nat.card_eq_finsetCard auThreeCycles).trans (by decide)
  rw [six] at low
  rw [Nat.card_prod,t,p] at high
  have count : Nat.card (MulAut AuS3) = 6 := le_antisymm high low
  exact ⟨inj,count,
    ((Nat.bijective_iff_injective_and_card _).mpr ⟨auS3ConjugationInjective,six.trans count.symm⟩).surjective⟩

noncomputable def automorphismsS3AllConjugations : AuS3 ≃* MulAut AuS3 :=
  MulEquiv.ofBijective (conjugationHom AuS3)
    ⟨auS3ConjugationInjective, automorphismsS3CountByAction.2.2⟩

theorem automorphismsS3GroupOrders :
    Nat.card (MulAut AuS3) = 6 ∧ Nat.card (innerAutomorphisms AuS3) = 6 ∧
    Nat.card (outerAutomorphisms AuS3) = 1 := by
  have top : innerAutomorphisms AuS3 = ⊤ :=
    MonoidHom.range_eq_top_of_surjective _ automorphismsS3CountByAction.2.2
  have six : Nat.card AuS3 = 6 := Nat.card_eq_fintype_card.trans (by decide)
  refine ⟨automorphismsS3CountByAction.1, ?_, ?_⟩
  · rw [orderOfInnerFromCentre, automorphismsS3CentreTrivial, Subgroup.card_bot, six, Nat.div_one]
  · rw [show Nat.card (outerAutomorphisms AuS3) = (innerAutomorphisms AuS3).index from rfl, top, Subgroup.index_top]

end SmallAutomorphismActions
section KleinFourProofs

open Finset Subgroup

abbrev AutomorphismsV4 := Multiplicative (ZMod 2 × ZMod 2)
def automorphismsV4a : AutomorphismsV4 := Multiplicative.ofAdd (1,0)
def automorphismsV4b : AutomorphismsV4 := Multiplicative.ofAdd (0,1)
def automorphismsV4c : AutomorphismsV4 := Multiplicative.ofAdd (1,1)
private abbrev AuV4 := AutomorphismsV4
private abbrev auVa := automorphismsV4a
private abbrev auVb := automorphismsV4b
private abbrev auVc := automorphismsV4c
private abbrev AuV4Nonidentity := {x : AuV4 // x ≠ 1}

private theorem auV4Square (x : AuV4) : x^2 = 1 :=
  (by decide : ∀ x : AuV4, x^2 = 1) x

private def auVElement (i : Fin 4) : AuV4 := ![1,auVa,auVb,auVc] i

private theorem auV4Third (x y z : AuV4) (hx : x ≠ 1) (hy : y ≠ 1) (hz : z ≠ 1)
    (diff : x ≠ y) (zx : z ≠ x) (zy : z ≠ y) : x*y = z := by
  have covers : ∀ x : AuV4, ∃ i : Fin 4, auVElement i = x := by decide
  obtain ⟨i,rfl⟩ := covers x
  obtain ⟨j,rfl⟩ := covers y
  obtain ⟨k,rfl⟩ := covers z
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    first | decide | exact (hx rfl).elim | exact (hy rfl).elim | exact (hz rfl).elim |
      exact (diff rfl).elim | exact (zx rfl).elim | exact (zy rfl).elim

private theorem auV4NonidentityPreserved (f : MulAut AuV4) (x : AuV4) :
    f x ≠ 1 ↔ x ≠ 1 := by
  constructor
  · intro neq eq
    exact neq (eq ▸ map_one f)
  · intro neq eq
    exact neq (f.injective (eq.trans (map_one f).symm))

private def auV4Restriction : MulAut AuV4 →* Equiv.Perm AuV4Nonidentity :=
  auRestrict auV4NonidentityPreserved

private def auV4ExtendValue (p : Equiv.Perm AuV4Nonidentity) (x : AuV4) : AuV4 :=
  if h : x = 1 then 1 else (p ⟨x,h⟩).val

private theorem auV4ExtendValueAtNonidentity (p : Equiv.Perm AuV4Nonidentity)
    (x : AuV4) (h : x ≠ 1) : auV4ExtendValue p x = (p ⟨x,h⟩).val := by
  simp [auV4ExtendValue,h]

private def auV4ExtendPerm (p : Equiv.Perm AuV4Nonidentity) : Equiv.Perm AuV4 where
  toFun := auV4ExtendValue p
  invFun := auV4ExtendValue p.symm
  left_inv x := by
    by_cases h : x = 1
    · simp [h,auV4ExtendValue]
    · rw [auV4ExtendValueAtNonidentity p x h, auV4ExtendValueAtNonidentity p.symm _ (p ⟨x,h⟩).property]
      exact congrArg (fun z : AuV4Nonidentity => z.val) (p.symm_apply_apply ⟨x,h⟩)
  right_inv x := by
    by_cases h : x = 1
    · simp [h,auV4ExtendValue]
    · rw [auV4ExtendValueAtNonidentity p.symm x h, auV4ExtendValueAtNonidentity p _ (p.symm ⟨x,h⟩).property]
      exact congrArg (fun z : AuV4Nonidentity => z.val) (p.apply_symm_apply ⟨x,h⟩)

private def auV4ExtendAut (p : Equiv.Perm AuV4Nonidentity) : MulAut AuV4 where
  toEquiv := auV4ExtendPerm p
  map_mul' x y := by
    let f := auV4ExtendPerm p
    have one : f 1 = 1 := by simp [f,auV4ExtendPerm,auV4ExtendValue]
    change f (x*y) = f x * f y
    by_cases hx : x = 1
    · rw [hx,one_mul,one,one_mul]
    by_cases hy : y = 1
    · rw [hy,mul_one,one,mul_one]
    by_cases eq : x = y
    · rw [← eq, ← pow_two, ← pow_two, auV4Square, auV4Square, one]
    have z : x*y ≠ 1 := by
      intro id
      have inv : x⁻¹ = y := mul_eq_one_iff_inv_eq.mp id
      have fixed : x⁻¹ = x := mul_eq_one_iff_inv_eq.mp (by simpa only [pow_two] using auV4Square x)
      exact eq (fixed.symm.trans inv)
    have fx : f x ≠ 1 := fun h => hx (f.injective (h.trans one.symm))
    have fy : f y ≠ 1 := fun h => hy (f.injective (h.trans one.symm))
    have fz : f (x*y) ≠ 1 := fun h => z (f.injective (h.trans one.symm))
    have zx : x*y ≠ x := fun h => hy (mul_left_cancel (h.trans (mul_one x).symm))
    have zy : x*y ≠ y := fun h => hx (mul_right_cancel (h.trans (one_mul y).symm))
    exact (auV4Third (f x) (f y) (f (x*y)) fx fy fz
      (fun h => eq (f.injective h)) (fun h => zx (f.injective h)) (fun h => zy (f.injective h))).symm

private theorem auV4RestrictionInjective : Function.Injective auV4Restriction := by
  intro f g equality
  apply MulEquiv.ext
  intro x
  by_cases hx : x = 1
  · rw [hx,map_one,map_one]
  · exact congrArg (fun p : Equiv.Perm AuV4Nonidentity => (p ⟨x,hx⟩).val) equality

private theorem auV4RestrictionOnto : Function.Surjective auV4Restriction := by
  intro p
  refine ⟨auV4ExtendAut p, ?_⟩
  apply Equiv.ext
  intro ⟨x,hx⟩
  apply Subtype.ext
  change auV4ExtendValue p x = (p ⟨x,hx⟩).val
  exact auV4ExtendValueAtNonidentity p x hx

private def auV4NonidentityValue (i : Fin 3) : AuV4 := ![auVa,auVb,auVc] i
private def auV4NonidentityLabel (i : Fin 3) : AuV4Nonidentity :=
  ⟨auV4NonidentityValue i, (by decide : ∀ i, auV4NonidentityValue i ≠ 1) i⟩

private noncomputable def auV4NonidentityEquiv : Fin 3 ≃ AuV4Nonidentity :=
  Equiv.ofBijective auV4NonidentityLabel ⟨by
    intro i j h
    exact (by decide : ∀ i j, auV4NonidentityValue i = auV4NonidentityValue j → i=j)
      _ _ (congrArg (fun z : AuV4Nonidentity => z.val) h),
  by
    intro x
    obtain ⟨i,hi⟩ := (by decide : ∀ x : AuV4, x ≠ 1 → ∃ i : Fin 3, auV4NonidentityValue i = x)
      x.val x.property
    exact ⟨i,Subtype.ext hi⟩⟩

noncomputable def automorphismsV4ByTable : MulAut AuV4 ≃* Equiv.Perm (Fin 3) :=
  (MulEquiv.ofBijective auV4Restriction ⟨auV4RestrictionInjective,auV4RestrictionOnto⟩).trans
    auV4NonidentityEquiv.symm.permCongrHom

theorem automorphismsV4TableAndOrders :
    auVa*auVb = auVc ∧ auVb*auVc = auVa ∧ auVc*auVa = auVb ∧
    Nat.card (MulAut AuV4) = 6 ∧ Nat.card (innerAutomorphisms AuV4) = 1 ∧
    Nat.card (outerAutomorphisms AuV4) = 6 := by
  have count : Nat.card (MulAut AuV4) = 6 :=
    (Nat.card_congr automorphismsV4ByTable.toEquiv).trans (Nat.card_eq_fintype_card.trans (by decide))
  have top : center AuV4 = ⊤ := Subgroup.center_eq_top
  have inn : Nat.card (innerAutomorphisms AuV4) = 1 := by
    rw [orderOfInnerFromCentre, top, Subgroup.card_top, Nat.div_self Nat.card_pos]
  exact ⟨by decide,by decide,by decide,count,inn,
    (Nat.card_congr (abelianOuterIso (G := AuV4) mul_comm).symm.toEquiv).trans count⟩

end KleinFourProofs
section KleinLinearProof

open Finset

private abbrev AuPlane := ZMod 2 × ZMod 2
private abbrev AuPlaneGL := AuPlane ≃ₗ[ZMod 2] AuPlane
private def auPlaneA : AuPlane := (1,0)
private def auPlaneB : AuPlane := (0,1)

private def auLinearize (f : MulAut AuV4) : AuPlaneGL where
  toEquiv := f.toEquiv
  map_add' x y := map_mul f (Multiplicative.ofAdd x) (Multiplicative.ofAdd y)
  map_smul' r x := by
    change (f (Multiplicative.ofAdd (r • x))).toAdd = r • (f (Multiplicative.ofAdd x)).toAdd
    rcases (by decide : ∀ r : ZMod 2, r = 0 ∨ r = 1) r with rfl | rfl
    · simp only [zero_smul]
      exact congrArg (fun y : AuV4 => y.toAdd) (map_one f)
    · simp only [one_smul]

def automorphismsV4LinearIdentification : MulAut AuV4 ≃* AuPlaneGL where
  toFun := auLinearize
  invFun e :=
    { toEquiv := e.toEquiv
      map_mul' x y := map_add e x.toAdd y.toAdd }
  left_inv _f := MulEquiv.ext (fun _ => rfl)
  right_inv _e := LinearEquiv.ext (fun _ => rfl)
  map_mul' _ _ := LinearEquiv.ext (fun _ => rfl)

private theorem auPlaneBasisExpansion (x : AuPlane) :
    x = x.1 • auPlaneA + x.2 • auPlaneB := by
  rcases x with ⟨x,y⟩
  ext <;> simp [auPlaneA, auPlaneB]

private def auBasisPair : Type := {p : AuPlane × AuPlane // p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 ≠ p.2}

private def auLinearWithColumns (a b : AuPlane) : AuPlane →ₗ[ZMod 2] AuPlane where
  toFun x := x.1 • a + x.2 • b
  map_add' x y := by
    change (x.1+y.1) • a + (x.2+y.2) • b = (x.1 • a+x.2 • b)+(y.1 • a+y.2 • b)
    rw [add_smul,add_smul,add_add_add_comm]
  map_smul' s x := by
    change (s*x.1) • a + (s*x.2) • b = s • (x.1 • a+x.2 • b)
    rw [smul_add,smul_smul,smul_smul]

private theorem auLinearColumnsA (a b : AuPlane) : auLinearWithColumns a b auPlaneA = a := by
  change (1 : ZMod 2) • a + (0 : ZMod 2) • b = a
  simp

private theorem auLinearColumnsB (a b : AuPlane) : auLinearWithColumns a b auPlaneB = b := by
  change (0 : ZMod 2) • a + (1 : ZMod 2) • b = b
  simp

private theorem auLinearColumnsInjective (a b : AuPlane) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    Function.Injective (auLinearWithColumns a b) := by
  intro x y he
  let f := auLinearWithColumns a b
  have zero : f (x-y) = 0 := by rw [map_sub,he,sub_self]
  have choices : ∀ v : AuPlane, v = 0 ∨ v = auPlaneA ∨ v = auPlaneB ∨ v = auPlaneA + auPlaneB := by decide
  rcases choices (x-y) with h | h | h | h
  · exact sub_eq_zero.mp h
  · rw [h, show f auPlaneA = a from auLinearColumnsA a b] at zero
    exact (ha zero).elim
  · rw [h, show f auPlaneB = b from auLinearColumnsB a b] at zero
    exact (hb zero).elim
  · rw [h,map_add, show f auPlaneA = a from auLinearColumnsA a b,
      show f auPlaneB = b from auLinearColumnsB a b] at zero
    have same := eq_neg_of_add_eq_zero_left zero
    have neg : -b = b := (by decide : ∀ b : AuPlane, -b = b) b
    exact (hab (same.trans neg)).elim

private noncomputable def auLinearFromBasisPair (p : auBasisPair) : AuPlaneGL :=
  LinearEquiv.ofBijective (auLinearWithColumns p.val.1 p.val.2)
    (Finite.injective_iff_bijective.mp (auLinearColumnsInjective _ _ p.property.1 p.property.2.1 p.property.2.2))

private noncomputable def auBasisImagesEquiv : AuPlaneGL ≃ auBasisPair where
  toFun e := ⟨(e auPlaneA,e auPlaneB),
    fun eq => (by decide : auPlaneA ≠ 0) (e.injective (eq.trans (map_zero e).symm)),
    fun eq => (by decide : auPlaneB ≠ 0) (e.injective (eq.trans (map_zero e).symm)),
    fun eq => (by decide : auPlaneA ≠ auPlaneB) (e.injective eq)⟩
  invFun := auLinearFromBasisPair
  left_inv e := by
    apply LinearEquiv.ext
    intro x
    change x.1 • e auPlaneA + x.2 • e auPlaneB = e x
    rw [← map_smul,← map_smul,← map_add]
    exact congrArg e (auPlaneBasisExpansion x).symm
  right_inv p := Subtype.ext (Prod.ext (auLinearColumnsA _ _) (auLinearColumnsB _ _))

private theorem auBasisPairCount : Nat.card auBasisPair = 3*2 := by
  let I : Finset (AuPlane × AuPlane) := univ.filter (fun p => p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 ≠ p.2)
  let e : auBasisPair ≃ I := Equiv.subtypeEquivProp (funext fun x => propext (by simp [I]))
  exact (Nat.card_congr e).trans ((Nat.card_eq_finsetCard _).trans (by decide))

theorem automorphismsV4LinearBasisCount :
    (Nat.card {x : AuPlane // x ≠ 0} = 3) ∧
    (∀ a : AuPlane, a ≠ 0 → Nat.card {b : AuPlane // b ≠ 0 ∧ b ≠ a} = 2) ∧
    Nat.card AuPlaneGL = 3*2 ∧ Nat.card (MulAut AuV4) = 6 := by
  have count := (Nat.card_congr auBasisImagesEquiv).trans auBasisPairCount
  refine ⟨?_,?_,count,(Nat.card_congr automorphismsV4LinearIdentification.toEquiv).trans count⟩
  · let I : Finset AuPlane := univ.filter (fun x => x ≠ 0)
    let e : {x : AuPlane // x ≠ 0} ≃ I := Equiv.subtypeEquivProp (funext fun x => propext (by simp [I]))
    exact (Nat.card_congr e).trans ((Nat.card_eq_finsetCard _).trans (by decide))
  · intro a ha
    let I : Finset AuPlane := univ.filter (fun b => b ≠ 0 ∧ b ≠ a)
    let e : {b : AuPlane // b ≠ 0 ∧ b ≠ a} ≃ I :=
      Equiv.subtypeEquivProp (funext fun x => propext (by simp [I]))
    have p : I.card = 2 := (by decide : ∀ a : AuPlane, a ≠ 0 →
      (univ.filter (fun b : AuPlane => b ≠ 0 ∧ b ≠ a)).card = 2) a ha
    exact (Nat.card_congr e).trans ((Nat.card_eq_finsetCard _).trans p)

noncomputable def automorphismsV4ByLinearCount :
    MulAut AuV4 ≃* Equiv.Perm (Fin 3) := by
  let : Finite (MulAut AuV4) := auAutFinite AuV4
  have cards : Nat.card (MulAut AuV4) = Nat.card (Equiv.Perm AuV4Nonidentity) :=
    automorphismsV4LinearBasisCount.2.2.2.trans
      ((Nat.card_congr auV4NonidentityEquiv.symm.permCongrHom.toEquiv).trans
        (Nat.card_eq_fintype_card.trans (by decide))).symm
  exact (MulEquiv.ofBijective auV4Restriction
    ((Nat.bijective_iff_injective_and_card _).mpr ⟨auV4RestrictionInjective,cards⟩)).trans
    auV4NonidentityEquiv.symm.permCongrHom

end KleinLinearProof
section SquareAutomorphisms

open Finset Subgroup

abbrev AutomorphismsD4 := DihedralGroup 4
def automorphismsD4r : AutomorphismsD4 := DihedralGroup.r 1
def automorphismsD4s : AutomorphismsD4 := DihedralGroup.sr 0
private abbrev AuD4 := AutomorphismsD4
private abbrev auR := automorphismsD4r
private abbrev auS := automorphismsD4s
private def auD4Rots : Finset AuD4 := {1, auR, auR^2, auR^3}
private def auD4Refs : Finset AuD4 := {auS, auR*auS, auR^2*auS, auR^3*auS}
private def auD4Order4 : Finset AuD4 := {auR, auR^3}
private def auD4Central : Finset AuD4 := {1, auR^2}

private def auD4Conjugates (x : AuD4) : Finset AuD4 := univ.image (fun g => g*x*g⁻¹)

theorem automorphismsD4ConjugacyAndCentre :
    auD4Conjugates 1 = {1} ∧ auD4Conjugates (auR^2) = {auR^2} ∧
    auD4Conjugates auR = {auR, auR^3} ∧ auD4Conjugates auS = {auS, auR^2*auS} ∧
    auD4Conjugates (auR*auS) = {auR*auS, auR^3*auS} ∧
    (center AuD4 : Set AuD4) = auD4Central := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
  ext x
  change x ∈ center AuD4 ↔ x ∈ auD4Central
  rw [Subgroup.mem_center_iff]
  exact (by decide : ∀ x : AuD4, (∀ y : AuD4, y*x = x*y) ↔ x ∈ auD4Central) x

private theorem auOrderFourByPowers {G : Type*} [Group G] {x : G}
    (four : x^4 = 1) (two : x^2 ≠ 1) : orderOf x = 4 := by
  apply orderOf_eq_of_pow_and_pow_div_prime four
  intro p prime d
  have le : p ≤ 4 := Nat.le_of_dvd (by decide) d
  have lower := prime.two_le
  interval_cases p
  · exact two
  · exact ((by decide : ¬ (3 : ℕ) ∣ 4) d).elim
  · exact ((by decide : ¬ Nat.Prime 4) prime).elim

private theorem auD4Order4ByTable (x : AuD4) : x ∈ auD4Order4 ↔ orderOf x = 4 := by
  have four : ∀ x : AuD4, x^4 = 1 := by decide
  have two : x ∈ auD4Order4 ↔ x^2 ≠ 1 :=
    (by decide : ∀ x : AuD4, x ∈ auD4Order4 ↔ x^2 ≠ 1) x
  rw [two]
  refine ⟨auOrderFourByPowers (four x), ?_⟩
  intro order pow
  have d := orderOf_dvd_iff_pow_eq_one.mpr pow
  rw [order] at d
  exact (by decide : ¬ (4 : ℕ) ∣ 2) d

private theorem auD4ImageOfR (f : MulAut AuD4) : f auR ∈ auD4Order4 := by
  rw [auD4Order4ByTable]
  change orderOf (f.toMonoidHom auR) = 4
  rw [orderOf_injective f.toMonoidHom f.injective]
  exact DihedralGroup.orderOf_r_one

private theorem auD4ImageOfS (f : MulAut AuD4) : f auS ∈ auD4Refs := by
  have rotation : f auS ∉ auD4Rots := by
    intro inside
    obtain ⟨k,e⟩ := (by decide : ∀ (a b : AuD4), a ∈ auD4Rots → b ∈ auD4Order4 →
      ∃ k : Fin 4, b^k.val = a) (f auS) (f auR) inside (auD4ImageOfR f)
    have impossible := f.injective ((map_pow f _ _).trans e)
    exact (by decide : ∀ k : Fin 4, auR^k.val ≠ auS) k impossible
  exact (by decide : ∀ x : AuD4, x ∉ auD4Rots → x ∈ auD4Refs) _ rotation

private theorem auD4GeneratorsDetermine (f g : MulAut AuD4) (hr : f auR = g auR) (hs : f auS = g auS) :
    f = g := by
  apply MulEquiv.ext
  intro x
  obtain ⟨k, rfl | rfl⟩ := (by decide : ∀ x : AuD4, ∃ k : Fin 4, x = auR^k.val ∨ x = auR^k.val*auS) x
  · rw [map_pow,map_pow,hr]
  · rw [map_mul,map_mul,map_pow,map_pow,hr,hs]

private def auD4GeneratorImages (f : MulAut AuD4) : auD4Order4 × auD4Refs :=
  (⟨f auR,auD4ImageOfR f⟩,⟨f auS,auD4ImageOfS f⟩)

private theorem auD4AtMostEight : Nat.card (MulAut AuD4) ≤ 8 := by
  have inj : Function.Injective auD4GeneratorImages := fun f g h =>
    auD4GeneratorsDetermine f g (congrArg (fun x => x.1.val) h) (congrArg (fun x => x.2.val) h)
  have size := Nat.card_le_card_of_injective auD4GeneratorImages inj
  have h2 : Nat.card auD4Order4 = 2 := (Nat.card_eq_finsetCard _).trans (by decide)
  have h4 : Nat.card auD4Refs = 4 := (Nat.card_eq_finsetCard _).trans (by decide)
  rw [Nat.card_prod,h2,h4] at size
  exact size

private def auD4ShiftValue : AuD4 → AuD4
  | .r i => .r i
  | .sr i => .sr (i-1)

private def auD4ShiftBack : AuD4 → AuD4
  | .r i => .r i
  | .sr i => .sr (i+1)

def automorphismsD4OuterShift : MulAut AuD4 where
  toFun := auD4ShiftValue
  invFun := auD4ShiftBack
  left_inv := (by decide : ∀ x : AuD4, auD4ShiftBack (auD4ShiftValue x) = x)
  right_inv := (by decide : ∀ x : AuD4, auD4ShiftValue (auD4ShiftBack x) = x)
  map_mul' := (by decide : ∀ x y, auD4ShiftValue (x*y) = auD4ShiftValue x * auD4ShiftValue y)

private def auD4Word (i : ZMod 4) (e : Bool) : AuD4 :=
  DihedralGroup.r i * (if e then auS else 1)

private def auBoolBit (b : Bool) : ZMod 4 := if b then 1 else 0
private def auBoolSign (b : Bool) : ZMod 4 := if b then -1 else 1

theorem automorphismsD4ShiftWrittenWordFormula (a b : ZMod 4) (e d : Bool) :
    auD4Word a e * auD4Word b d = auD4Word (a + auBoolSign e * b) (xor e d) ∧
    automorphismsD4OuterShift (auD4Word a e) = auD4Word (a + auBoolBit e) e ∧
    automorphismsD4OuterShift.symm (auD4Word a e) = auD4Word (a - auBoolBit e) e ∧
    a + auBoolSign e * b + auBoolBit (xor e d) =
      a + auBoolBit e + auBoolSign e * (b + auBoolBit d) := by
  exact (by decide : ∀ (a b : ZMod 4) (e d : Bool),
    auD4Word a e * auD4Word b d = auD4Word (a + auBoolSign e * b) (xor e d) ∧
    automorphismsD4OuterShift (auD4Word a e) = auD4Word (a + auBoolBit e) e ∧
    automorphismsD4OuterShift.symm (auD4Word a e) = auD4Word (a - auBoolBit e) e ∧
    a + auBoolSign e * b + auBoolBit (xor e d) =
      a + auBoolBit e + auBoolSign e * (b + auBoolBit d)) a b e d

theorem automorphismsD4ShiftIsOuter :
    automorphismsD4OuterShift auR = auR ∧
    automorphismsD4OuterShift auS = auR*auS ∧
    automorphismsD4OuterShift ∉ innerAutomorphisms AuD4 ∧
    automorphismsD4OuterShift ^ 2 = conjugationAutomorphism auR := by
  refine ⟨by decide,by decide,?_,?_⟩
  · rintro ⟨g,e⟩
    have wrong := congrArg (fun f : MulAut AuD4 => f auS) e
    exact (by decide : ∀ g : AuD4, g*auS*g⁻¹ ≠ auR*auS) g wrong
  · apply MulEquiv.ext
    intro x
    exact (by decide : ∀ x : AuD4, automorphismsD4OuterShift (automorphismsD4OuterShift x) =
      auR*x*auR⁻¹) x

theorem automorphismsD4GroupOrders :
    Nat.card (MulAut AuD4) = 8 ∧ Nat.card (innerAutomorphisms AuD4) = 4 ∧
    Nat.card (outerAutomorphisms AuD4) = 2 := by
  let : Finite (MulAut AuD4) := auAutFinite AuD4
  have d4 : Nat.card AuD4 = 8 := Nat.card_eq_fintype_card.trans (by decide)
  have c2 : Nat.card (center AuD4) = 2 := by
    change Nat.card (center AuD4 : Set AuD4) = 2
    rw [automorphismsD4ConjugacyAndCentre.2.2.2.2.2]
    exact (Nat.card_eq_finsetCard auD4Central).trans (by decide)
  have inn : Nat.card (innerAutomorphisms AuD4) = 4 := by
    rw [orderOfInnerFromCentre,d4,c2]
  have lt : innerAutomorphisms AuD4 < ⊤ := by
    apply lt_of_le_of_ne le_top
    intro eq
    exact automorphismsD4ShiftIsOuter.2.2.1 (eq.symm ▸ (Subgroup.mem_top _))
  have more := Subgroup.card_lt_of_lt lt
  rw [Subgroup.card_top,inn] at more
  have d := (innerAutomorphisms AuD4).card_subgroup_dvd_card
  have upper := auD4AtMostEight
  rw [inn] at d
  have count : Nat.card (MulAut AuD4) = 8 := by omega
  refine ⟨count,inn,?_⟩
  change (innerAutomorphisms AuD4).index = 2
  rw [Subgroup.index_eq_card_div,count,inn]

end SquareAutomorphisms
section SmallCyclicAndIntegerAutomorphisms

open Finset Subgroup

abbrev AutomorphismsCyclic (n : ℕ) := Multiplicative (ZMod n)
private abbrev AuC (n : ℕ) := AutomorphismsCyclic n
def automorphismsCyclicGenerator (n : ℕ) : AuC n := Multiplicative.ofAdd 1
private abbrev auA := automorphismsCyclicGenerator

private theorem auCyclicWord (n : ℕ) [NeZero n] (x : AuC n) : auA n ^ x.toAdd.val = x := by
  change Multiplicative.ofAdd (x.toAdd.val • (1 : ZMod n)) = x
  rw [nsmul_one, ZMod.natCast_zmod_val]
  rfl

private theorem auCyclicOrderOfGenerator (n : ℕ) : orderOf (auA n) = n :=
  (orderOf_ofAdd_eq_addOrderOf (1 : ZMod n)).trans (ZMod.addOrderOf_one n)

private def auPowerHom {G : Type*} [CommGroup G] (k : ℕ) : G →* G where
  toFun x := x^k
  map_one' := one_pow _
  map_mul' x y := mul_pow x y k

private noncomputable def auCyclicAutGivenGenerator (n : ℕ) [NeZero n]
    (x : {x : AuC n // orderOf x = n}) : MulAut (AuC n) := by
  let f : AuC n →* AuC n := auPowerHom x.val.toAdd.val
  have v : f (auA n) = x.val := auCyclicWord n x.val
  have range : f.range = ⊤ := by
    have le : zpowers x.val ≤ f.range := zpowers_le.mpr ⟨auA n,v⟩
    have all : zpowers x.val = ⊤ := Subgroup.eq_top_of_card_eq (zpowers x.val)
      ((Nat.card_zpowers _).trans (x.property.trans (Nat.card_zmod n).symm))
    exact top_unique (all ▸ le)
  exact MulEquiv.ofBijective f (Finite.surjective_iff_bijective.mp (MonoidHom.range_eq_top.mp range))

private noncomputable def auCyclicGeneratorImages (n : ℕ) [NeZero n] :
    MulAut (AuC n) ≃ {x : AuC n // orderOf x = n} where
  toFun f := ⟨f (auA n),(orderOf_injective f.toMonoidHom f.injective (auA n)).trans
    (auCyclicOrderOfGenerator n)⟩
  invFun := auCyclicAutGivenGenerator n
  left_inv f := by
    apply MulEquiv.ext
    intro x
    have atGen : auCyclicAutGivenGenerator n
        ⟨f (auA n),(orderOf_injective f.toMonoidHom f.injective _).trans (auCyclicOrderOfGenerator n)⟩
        (auA n) = f (auA n) := auCyclicWord n _
    conv_lhs => rw [← auCyclicWord n x, map_pow, atGen]
    conv_rhs => rw [← auCyclicWord n x, map_pow]
  right_inv x := Subtype.ext (auCyclicWord n x.val)

private theorem auCyclicAutCardFromExponents (n : ℕ) [NeZero n] :
    Nat.card (MulAut (AuC n)) = ((univ : Finset (AuC n)).filter
      (fun x => n / n.gcd x.toAdd.val = n)).card := by
  let e : {x : AuC n // orderOf x = n} ≃ ((univ : Finset (AuC n)).filter
      (fun x => n / n.gcd x.toAdd.val = n)) :=
    Equiv.subtypeEquivProp (funext fun x => propext (by
      have rule : orderOf x = n / n.gcd x.toAdd.val := by
        conv_lhs => rw [show x = Multiplicative.ofAdd x.toAdd from rfl, orderOf_ofAdd_eq_addOrderOf]
        exact (congrArg addOrderOf (ZMod.natCast_zmod_val x.toAdd).symm).trans
          (ZMod.addOrderOf_coe x.toAdd.val (NeZero.ne _))
      rw [rule]
      simp))
  exact (Nat.card_congr ((auCyclicGeneratorImages n).trans e)).trans (Nat.card_eq_finsetCard _)

theorem automorphismsSmallCyclicCounts :
    Nat.card (MulAut (AuC 2)) = 1 ∧ Nat.card (MulAut (AuC 3)) = 2 ∧
    Nat.card (MulAut (AuC 4)) = 2 ∧ Nat.card (MulAut (AuC 5)) = 4 ∧
    Nat.card (MulAut (AuC 6)) = 2 := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> (rw [auCyclicAutCardFromExponents]; decide)

theorem automorphismsCyclicOuterEqualsAut (n : ℕ) :
    Nat.card (innerAutomorphisms (AuC n)) = 1 ∧
    Nat.card (outerAutomorphisms (AuC n)) = Nat.card (MulAut (AuC n)) := by
  have h : innerAutomorphisms (AuC n) = ⊥ := groupCommutesIffInnerTrivial.mp mul_comm
  exact ⟨by rw [h,Subgroup.card_bot], Nat.card_congr (abelianOuterIso (G := AuC n) mul_comm).symm.toEquiv⟩

private abbrev AuZ := Multiplicative ℤ
private def auZOne : AuZ := Multiplicative.ofAdd 1
def automorphismsIntegerNeg : MulAut AuZ where
  toFun x := x⁻¹
  invFun x := x⁻¹
  left_inv := inv_inv
  right_inv := inv_inv
  map_mul' x y := (mul_inv_rev x y).trans (mul_comm _ _)

private theorem auZScaling (f : MulAut AuZ) (n : ℤ) :
    (f (Multiplicative.ofAdd n)).toAdd = n * (f auZOne).toAdd := by
  have power : auZOne^n = Multiplicative.ofAdd n := by
    change Multiplicative.ofAdd (n • (1 : ℤ)) = Multiplicative.ofAdd n
    simp
  have e := congrArg (fun x : AuZ => x.toAdd) (map_zpow f auZOne n)
  rw [power] at e
  change (f (Multiplicative.ofAdd n)).toAdd = n • (f auZOne).toAdd at e
  rw [zsmul_eq_mul] at e
  exact e

theorem automorphismsIntegersExactlySigns (f : MulAut AuZ) :
    (∀ n : ℤ, (f (Multiplicative.ofAdd n)).toAdd = n * (f auZOne).toAdd) ∧
    ((f auZOne).toAdd = 1 ∨ (f auZOne).toAdd = -1) ∧
    (f = 1 ∨ f = automorphismsIntegerNeg) := by
  obtain ⟨n,e⟩ := f.surjective auZOne
  have e' : n.toAdd * (f auZOne).toAdd = 1 := by rw [← auZScaling,show Multiplicative.ofAdd n.toAdd = n from rfl,e]; rfl
  have d : (f auZOne).toAdd ∣ 1 := ⟨n.toAdd, e'.symm.trans (mul_comm _ _)⟩
  have cases : (f auZOne).toAdd = 1 ∨ (f auZOne).toAdd = -1 :=
    Int.isUnit_iff.mp (isUnit_iff_dvd_one.mpr d)
  refine ⟨auZScaling f,cases,?_⟩
  rcases cases with h | h
  · left
    apply MulEquiv.ext
    intro x
    change f (Multiplicative.ofAdd x.toAdd) = Multiplicative.ofAdd x.toAdd
    have raw := auZScaling f x.toAdd
    rw [h,mul_one] at raw
    exact congrArg Multiplicative.ofAdd raw
  · right
    apply MulEquiv.ext
    intro x
    change f (Multiplicative.ofAdd x.toAdd) = Multiplicative.ofAdd (-x.toAdd)
    have raw := auZScaling f x.toAdd
    rw [h,mul_neg_one] at raw
    exact congrArg Multiplicative.ofAdd raw

private theorem auIntegerNegNotOne : automorphismsIntegerNeg ≠ 1 := by
  intro h
  have bad := congrArg (fun f : MulAut AuZ => (f auZOne).toAdd) h
  change (-1 : ℤ) = 1 at bad
  omega

private def auZSignValue (x : AuC 2) : MulAut AuZ :=
  if x = 1 then 1 else automorphismsIntegerNeg

private def auZSignHom : AuC 2 →* MulAut AuZ where
  toFun := auZSignValue
  map_one' := by simp [auZSignValue]
  map_mul' x y := by
    have choices : ∀ a : AuC 2, a = 1 ∨ a = auA 2 := by decide
    have ng : automorphismsIntegerNeg * automorphismsIntegerNeg = 1 :=
      MulEquiv.ext fun z => inv_inv z
    rcases choices x with rfl | rfl <;> rcases choices y with rfl | rfl
    · simp [auZSignValue]
    · simp [auZSignValue]
    · simp [auZSignValue]
    · rw [show auA 2*auA 2 = 1 by decide]
      simp [auZSignValue, show auA 2 ≠ 1 by decide,ng]

noncomputable def automorphismsIntegersC2 : AuC 2 ≃* MulAut AuZ := by
  have choices : ∀ a : AuC 2, a = 1 ∨ a = auA 2 := by decide
  have injective : Function.Injective auZSignHom := by
    intro x y he
    rcases choices x with rfl | rfl <;> rcases choices y with rfl | rfl
    · rfl
    · have impossible : (1 : MulAut AuZ) = automorphismsIntegerNeg := by
        simpa [auZSignHom,auZSignValue,show auA 2 ≠ 1 by decide] using he
      exact (auIntegerNegNotOne impossible.symm).elim
    · have impossible : automorphismsIntegerNeg = (1 : MulAut AuZ) := by
        simpa [auZSignHom,auZSignValue,show auA 2 ≠ 1 by decide] using he
      exact (auIntegerNegNotOne impossible).elim
    · rfl
  have surjective : Function.Surjective auZSignHom := by
    intro f
    rcases (automorphismsIntegersExactlySigns f).2.2 with rfl | rfl
    · exact ⟨1,map_one _⟩
    · exact ⟨auA 2,by simp [auZSignHom,auZSignValue,show auA 2 ≠ 1 by decide]⟩
  exact MulEquiv.ofBijective auZSignHom ⟨injective,surjective⟩

theorem automorphismsIntegersFixedPointFreeDifference :
    (∀ x : ℤ, (automorphismsIntegerNeg (Multiplicative.ofAdd x)).toAdd = x ↔ x = 0) ∧
    (Set.range (fun x : ℤ => -x + (automorphismsIntegerNeg (Multiplicative.ofAdd x)).toAdd)) =
      (AddSubgroup.zmultiples (2 : ℤ) : Set ℤ) ∧
    ¬ Function.Surjective (fun x : ℤ => -x + (automorphismsIntegerNeg (Multiplicative.ofAdd x)).toAdd) := by
  have form (x : ℤ) : -x + (automorphismsIntegerNeg (Multiplicative.ofAdd x)).toAdd = -2*x := by
    change -x + (-x) = -2*x
    ring
  refine ⟨fun x => by change -x = x ↔ x = 0; omega, ?_, ?_⟩
  · ext x
    simp only [Set.mem_range,form,SetLike.mem_coe,Int.mem_zmultiples_iff]
    constructor
    · rintro ⟨k,rfl⟩
      exact ⟨-k,by ring⟩
    · rintro ⟨k,rfl⟩
      exact ⟨-k,by ring⟩
  · intro surj
    obtain ⟨x, e⟩ := surj 1
    change -x + (automorphismsIntegerNeg (Multiplicative.ofAdd x)).toAdd = 1 at e
    rw [form] at e
    omega

end SmallCyclicAndIntegerAutomorphisms
section NamedCounterexamples

open Finset Subgroup

private def auRotateV4Value (x : AuV4) : AuV4 :=
  Multiplicative.ofAdd (x.toAdd.2, x.toAdd.1 + x.toAdd.2)

private def auRotateV4Back (x : AuV4) : AuV4 :=
  Multiplicative.ofAdd (x.toAdd.1 + x.toAdd.2, x.toAdd.1)

def automorphismsV4ThreeCycle : MulAut AuV4 where
  toFun := auRotateV4Value
  invFun := auRotateV4Back
  left_inv := (by decide : ∀ x : AuV4, auRotateV4Back (auRotateV4Value x) = x)
  right_inv := (by decide : ∀ x : AuV4, auRotateV4Value (auRotateV4Back x) = x)
  map_mul' := (by decide : ∀ x y, auRotateV4Value (x*y) = auRotateV4Value x * auRotateV4Value y)

private def auInvert {G : Type*} [CommGroup G] : MulAut G where
  toFun := Inv.inv
  invFun := Inv.inv
  left_inv := inv_inv
  right_inv := inv_inv
  map_mul' x y := (mul_inv_rev x y).trans (mul_comm _ _)

theorem automorphismsV4FixedPointFreeNamedExample :
    automorphismsV4ThreeCycle auVa = auVb ∧
    automorphismsV4ThreeCycle auVb = auVc ∧
    automorphismsV4ThreeCycle auVc = auVa ∧
    (∀ x : AuV4, automorphismsV4ThreeCycle x = x ↔ x = 1) ∧
    auVa⁻¹ * automorphismsV4ThreeCycle auVa = auVc ∧
    auVb⁻¹ * automorphismsV4ThreeCycle auVb = auVa ∧
    auVc⁻¹ * automorphismsV4ThreeCycle auVc = auVb ∧
    Function.Bijective (fun x : AuV4 => x⁻¹ * automorphismsV4ThreeCycle x) ∧
    automorphismsV4ThreeCycle ^ 3 = 1 ∧ automorphismsV4ThreeCycle ^ 2 ≠ 1 ∧
    automorphismsV4ThreeCycle ≠ auInvert := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,?_ ,?_ ,?_ ,?_⟩
  · have inject : Function.Injective (fun x : AuV4 => x⁻¹ * automorphismsV4ThreeCycle x) :=
      (by decide : ∀ x y : AuV4, x⁻¹ * automorphismsV4ThreeCycle x = y⁻¹ * automorphismsV4ThreeCycle y → x = y)
    exact Finite.injective_iff_bijective.mp inject
  · exact MulEquiv.ext ((by decide : ∀ x : AuV4, (automorphismsV4ThreeCycle ^ 3) x = x))
  · intro equality
    exact (by decide : auVc ≠ auVa) (congrArg (fun f : MulAut AuV4 => f auVa) equality)
  · intro equality
    exact (by decide : auVb ≠ auVa⁻¹) (congrArg (fun f : MulAut AuV4 => f auVa) equality)

theorem automorphismsC5InversionFixedPointFree :
    (∀ x : AuC 5, (auInvert : MulAut (AuC 5)) x = x ↔ x = 1) ∧
    (auInvert : MulAut (AuC 5)) ^ 2 = 1 :=
  ⟨(by decide : ∀ x : AuC 5, x⁻¹ = x ↔ x = 1), MulEquiv.ext (fun x => inv_inv x)⟩

theorem automorphismsC3InversionOuter :
    (auInvert : MulAut (AuC 3)) (auA 3) = (auA 3)^2 ∧
    (auInvert : MulAut (AuC 3)) ∉ innerAutomorphisms (AuC 3) := by
  refine ⟨by decide,?_⟩
  rintro ⟨g,e⟩
  have wrong := congrArg (fun f : MulAut (AuC 3) => f (auA 3)) e
  exact (by decide : ∀ g : AuC 3, g*(auA 3)*g⁻¹ ≠ (auA 3)⁻¹) g wrong

private def auV4SwapABValue (x : AuV4) : AuV4 := Multiplicative.ofAdd (x.toAdd.2,x.toAdd.1)
private def auV4SwapACValue (x : AuV4) : AuV4 := Multiplicative.ofAdd (x.toAdd.1,x.toAdd.1+x.toAdd.2)

def automorphismsV4SwapAB : MulAut AuV4 where
  toFun := auV4SwapABValue
  invFun := auV4SwapABValue
  left_inv := (by decide : ∀ x : AuV4, auV4SwapABValue (auV4SwapABValue x) = x)
  right_inv := (by decide : ∀ x : AuV4, auV4SwapABValue (auV4SwapABValue x) = x)
  map_mul' := (by decide : ∀ x y, auV4SwapABValue (x*y) = auV4SwapABValue x * auV4SwapABValue y)

def automorphismsV4SwapAC : MulAut AuV4 where
  toFun := auV4SwapACValue
  invFun := auV4SwapACValue
  left_inv := (by decide : ∀ x : AuV4, auV4SwapACValue (auV4SwapACValue x) = x)
  right_inv := (by decide : ∀ x : AuV4, auV4SwapACValue (auV4SwapACValue x) = x)
  map_mul' := (by decide : ∀ x y, auV4SwapACValue (x*y) = auV4SwapACValue x * auV4SwapACValue y)

theorem automorphismsV4NamedNoncommutingMaps :
    (automorphismsV4SwapAB * automorphismsV4SwapAC) auVa = auVc ∧
    (automorphismsV4SwapAC * automorphismsV4SwapAB) auVa = auVb ∧
    automorphismsV4SwapAB * automorphismsV4SwapAC ≠
      automorphismsV4SwapAC * automorphismsV4SwapAB := by
  refine ⟨by decide, by decide,?_⟩
  intro e
  exact (by decide : auVc ≠ auVb) (congrArg (fun f : MulAut AuV4 => f auVa) e)

theorem automorphismsV4PowerMapsOnlyTwo (k : ℕ) (x : AuV4) :
    x^k = if k % 2 = 0 then 1 else x := by
  rw [← Nat.mod_add_div k 2, pow_add, pow_mul, auV4Square, one_pow, mul_one]
  have r : k % 2 = 0 ∨ k % 2 = 1 := by omega
  rcases r with r | r <;> simp [r]

theorem automorphismsSameAutDifferentGroups :
    Nonempty (MulAut (AuC 3) ≃* MulAut (AuC 4)) ∧
    Nonempty (MulAut (AuC 3) ≃* MulAut (AuC 6)) ∧
    Nonempty (MulAut AuV4 ≃* MulAut AuS3) ∧
    ¬ Nonempty (AuV4 ≃* AuS3) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have table := automorphismsSmallCyclicCounts
  refine ⟨⟨mulEquivOfPrimeCardEq table.2.1 table.2.2.1⟩,
    ⟨mulEquivOfPrimeCardEq table.2.1 table.2.2.2.2⟩,
    ⟨automorphismsV4ByTable.trans automorphismsS3AllConjugations⟩,?_⟩
  rintro ⟨e⟩
  have size := Nat.card_congr e.toEquiv
  have four : Nat.card AuV4 = 4 := Nat.card_eq_fintype_card.trans (by decide)
  have six : Nat.card AuS3 = 6 := Nat.card_eq_fintype_card.trans (by decide)
  rw [four,six] at size
  omega

private def auV4ProductEquiv : (AuC 2 × AuC 2) ≃* AuV4 where
  toFun x := Multiplicative.ofAdd (x.1.toAdd,x.2.toAdd)
  invFun x := (Multiplicative.ofAdd x.toAdd.1,Multiplicative.ofAdd x.toAdd.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

private def auTransportAut {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    MulAut G ≃* MulAut H where
  toFun f := e.symm.trans (f.trans e)
  invFun f := e.trans (f.trans e.symm)
  left_inv f := MulEquiv.ext fun x => by simp
  right_inv f := MulEquiv.ext fun x => by simp
  map_mul' _ _ := MulEquiv.ext fun x => by simp

theorem automorphismsProductCounterexample :
    Nat.card (MulAut (AuC 2 × AuC 2)) = 6 ∧
    Nat.card (MulAut (AuC 2) × MulAut (AuC 2)) = 1 ∧
    ¬ Nonempty (MulAut (AuC 2 × AuC 2) ≃* (MulAut (AuC 2) × MulAut (AuC 2))) := by
  have six := (Nat.card_congr (auTransportAut auV4ProductEquiv).toEquiv).trans automorphismsV4TableAndOrders.2.2.2.1
  have one : Nat.card (MulAut (AuC 2) × MulAut (AuC 2)) = 1 := by
    rw [Nat.card_prod,automorphismsSmallCyclicCounts.1,one_mul]
  refine ⟨six,one,?_⟩
  rintro ⟨e⟩
  have bad := Nat.card_congr e.toEquiv
  rw [six,one] at bad
  omega

theorem automorphismsNontrivialCyclicAutAndOut :
    IsCyclic (MulAut (AuC 3)) ∧ IsCyclic (outerAutomorphisms AuD4) ∧
    Nat.card (MulAut (AuC 3)) = 2 ∧ Nat.card (outerAutomorphisms AuD4) = 2 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have a := automorphismsSmallCyclicCounts.2.1
  have b := automorphismsD4GroupOrders.2.2
  exact ⟨isCyclic_of_prime_card a,isCyclic_of_prime_card b,a,b⟩

end NamedCounterexamples
section ExtensionAndCentrelessWitnesses

open Finset Subgroup

private def auWSet : Finset AuD4 := {1,auR^2,auS,auR^2*auS}

private def auW : Subgroup AuD4 where
  carrier := auWSet
  one_mem' := by decide
  mul_mem' {x y} hx hy :=
    (by decide : ∀ x ∈ auWSet, ∀ y ∈ auWSet, x*y ∈ auWSet) x hx y hy
  inv_mem' {x} hx := (by decide : ∀ x ∈ auWSet, x⁻¹ ∈ auWSet) x hx

private def auWSwapValue (x : AuD4) : AuD4 :=
  if x = auR^2 then auS else if x = auS then auR^2 else x

private def auWSwapAt (x : auW) : auW :=
  ⟨auWSwapValue x.val,
    (by decide : ∀ x ∈ auWSet, auWSwapValue x ∈ auWSet) x.val x.property⟩

private def auWSwap : MulAut auW where
  toFun := auWSwapAt
  invFun := auWSwapAt
  left_inv x := Subtype.ext ((by decide : ∀ x ∈ auWSet, auWSwapValue (auWSwapValue x) = x) x.val x.property)
  right_inv x := Subtype.ext ((by decide : ∀ x ∈ auWSet, auWSwapValue (auWSwapValue x) = x) x.val x.property)
  map_mul' x y := Subtype.ext
    ((by decide : ∀ x ∈ auWSet, ∀ y ∈ auWSet, auWSwapValue (x*y) = auWSwapValue x * auWSwapValue y)
      x.val x.property y.val y.property)

private def auWHalfTurn : auW := ⟨auR^2, (by decide : auR^2 ∈ auWSet)⟩

theorem automorphismsD4SubgroupAutomorphismDoesNotExtend :
    (auWSwap auWHalfTurn).val = auS ∧
    (∀ f : MulAut AuD4, f (auR^2) = auR^2) ∧
    ¬ ∃ f : MulAut AuD4, ∀ x : auW, f x.val = (auWSwap x).val := by
  have preserve (f : MulAut AuD4) : f (auR^2) = auR^2 := by
    have hz : auR^2 ∈ center AuD4 := by
      change auR^2 ∈ (center AuD4 : Set AuD4)
      rw [automorphismsD4ConjugacyAndCentre.2.2.2.2.2]
      exact (by decide : auR^2 ∈ auD4Central)
    have mem : f (auR^2) ∈ (center AuD4).map f.toMonoidHom := ⟨auR^2,hz,rfl⟩
    rw [centrePreservedByAutomorphisms] at mem
    change f (auR^2) ∈ (center AuD4 : Set AuD4) at mem
    rw [automorphismsD4ConjugacyAndCentre.2.2.2.2.2] at mem
    have choices := (by decide : ∀ x : AuD4, x ∈ auD4Central → x = 1 ∨ x = auR^2) _ mem
    rcases choices with one | eq
    · exact ((by decide : auR^2 ≠ 1) (f.injective (one.trans (map_one f).symm))).elim
    · exact eq
  refine ⟨by decide,preserve,?_⟩
  rintro ⟨f,e⟩
  have bad : f (auR^2) = auS := e auWHalfTurn
  rw [preserve] at bad
  exact (by decide : auR^2 ≠ auS) bad

private abbrev AuD5 := DihedralGroup 5
private def auD5r : AuD5 := DihedralGroup.r 1
private def auD5s : AuD5 := DihedralGroup.sr 0

private def auD5Double : AuD5 → AuD5
  | .r i => .r (2*i)
  | .sr i => .sr (2*i)

private def auD5Halve : AuD5 → AuD5
  | .r i => .r (3*i)
  | .sr i => .sr (3*i)

def automorphismsD5NoninnerDouble : MulAut AuD5 where
  toFun := auD5Double
  invFun := auD5Halve
  left_inv := (by decide : ∀ x : AuD5, auD5Halve (auD5Double x) = x)
  right_inv := (by decide : ∀ x : AuD5, auD5Double (auD5Halve x) = x)
  map_mul' := (by decide : ∀ x y, auD5Double (x*y) = auD5Double x * auD5Double y)

theorem automorphismsD5CentrelessWithOuter :
    center AuD5 = ⊥ ∧ Nat.card (innerAutomorphisms AuD5) = 10 ∧
    automorphismsD5NoninnerDouble auD5r = auD5r^2 ∧
    automorphismsD5NoninnerDouble auD5s = auD5s ∧
    automorphismsD5NoninnerDouble ∉ innerAutomorphisms AuD5 := by
  have ctr : center AuD5 = ⊥ := by
    ext x
    rw [Subgroup.mem_center_iff,Subgroup.mem_bot]
    exact (by decide : ∀ x : AuD5, (∀ y : AuD5, y*x = x*y) ↔ x=1) x
  have size : Nat.card AuD5 = 10 := Nat.card_eq_fintype_card.trans (by decide)
  refine ⟨ctr,?_,by decide,by decide,?_⟩
  · rw [orderOfInnerFromCentre,ctr,Subgroup.card_bot,size,Nat.div_one]
  · rintro ⟨g,e⟩
    exact (by decide : ∀ g : AuD5, g*auD5r*g⁻¹ ≠ auD5r^2) g
      (congrArg (fun f : MulAut AuD5 => f auD5r) e)

theorem automorphismsIntegersGroupOrders :
    Nat.card (MulAut AuZ) = 2 ∧ Nat.card (innerAutomorphisms AuZ) = 1 ∧
    Nat.card (outerAutomorphisms AuZ) = 2 := by
  have a : Nat.card (MulAut AuZ) = 2 :=
    (Nat.card_congr automorphismsIntegersC2.toEquiv).symm.trans (Nat.card_zmod 2)
  have no : innerAutomorphisms AuZ = ⊥ := groupCommutesIffInnerTrivial.mp mul_comm
  exact ⟨a,by rw [no,Subgroup.card_bot],(Nat.card_congr (abelianOuterIso (G := AuZ) mul_comm).symm.toEquiv).trans a⟩

end ExtensionAndCentrelessWitnesses

end

section

open Subgroup
open Arche.Lessons.Homomorphisms.FirstIsomorphism
open Arche.Lessons.Homomorphisms.KernelsAndProjections

section ExerciseOne

private abbrev Q8 := QuaternionGroup 2
private def qMinusOne : Q8 := QuaternionGroup.a 2
private def qI : Q8 := QuaternionGroup.a 1
private def qJ : Q8 := QuaternionGroup.xa 0
private def qK : Q8 := qI*qJ

private theorem quaternionMinusOneCentral : qMinusOne ∈ center Q8 :=
  Subgroup.mem_center_iff.mpr (by decide)

private theorem quaternionNegativesHaveSameConjugation (g : Q8) :
    conjugationAutomorphism (qMinusOne*g) = conjugationAutomorphism g := by
  let c := conjugationHom Q8
  change c (qMinusOne*g) = c g
  have one : c qMinusOne = 1 := by
    change qMinusOne ∈ c.ker
    exact (conjugationKernel Q8).symm ▸ quaternionMinusOneCentral
  rw [map_mul,one,one_mul]

private theorem quaternionCyclicMultiplicationRules :
    qI⁻¹ = qMinusOne*qI ∧ qJ⁻¹ = qMinusOne*qJ ∧ qK⁻¹ = qMinusOne*qK ∧
    qI*qJ = qK ∧ qJ*qK = qI ∧ qK*qI = qJ ∧
    qJ*qI = qMinusOne*qK ∧ qK*qJ = qMinusOne*qI ∧ qI*qK = qMinusOne*qJ := by decide

private theorem quaternionConjugationTablePositive :
    conjugationAutomorphism qI qI = qI ∧
    conjugationAutomorphism qI qJ = qMinusOne*qJ ∧
    conjugationAutomorphism qI qK = qMinusOne*qK ∧
    conjugationAutomorphism qJ qI = qMinusOne*qI ∧
    conjugationAutomorphism qJ qJ = qJ ∧
    conjugationAutomorphism qJ qK = qMinusOne*qK ∧
    conjugationAutomorphism qK qI = qMinusOne*qI ∧
    conjugationAutomorphism qK qJ = qMinusOne*qJ ∧
    conjugationAutomorphism qK qK = qK := by
  have R := quaternionCyclicMultiplicationRules
  have hz : ∀ x : Q8, x*qMinusOne = qMinusOne*x := Subgroup.mem_center_iff.mp quaternionMinusOneCentral
  have zz : qMinusOne*qMinusOne = 1 := by decide
  have ij : qI*qJ*qI⁻¹ = qMinusOne*qJ := by rw [R.2.2.2.1,R.1,← mul_assoc,hz,mul_assoc,R.2.2.2.2.2.1]
  have flip (x : Q8) : qMinusOne*x*qMinusOne = x := by
    rw [mul_assoc,hz x,← mul_assoc,zz,one_mul]
  have ik : qI*qK*qI⁻¹ = qMinusOne*qK := by
    rw [R.2.2.2.2.2.2.2.2,R.1,← mul_assoc,flip,R.2.2.2.2.2.2.1]
  have diag (x : Q8) : conjugationAutomorphism x x = x :=
    show x*x*x⁻¹ = x from mul_inv_cancel_right _ _
  refine ⟨diag _,ij,ik,?_,diag _,?_,?_,?_,diag _⟩
  · exact (by decide : qJ*qI*qJ⁻¹ = qMinusOne*qI)
  · exact (by decide : qJ*qK*qJ⁻¹ = qMinusOne*qK)
  · exact (by decide : qK*qI*qK⁻¹ = qMinusOne*qI)
  · exact (by decide : qK*qJ*qK⁻¹ = qMinusOne*qJ)

theorem automorphismsExercise01QuaternionKernel :
    ∀ x : Q8, x ∈ (conjugationHom Q8).ker ↔ x = 1 ∨ x = qMinusOne := by
  rw [conjugationKernel]
  simp only [Subgroup.mem_center_iff]
  decide

private theorem quaternionCentreCardinality : Nat.card (center Q8) = 2 := by
  let f : center Q8 → ({1,qMinusOne} : Finset Q8) := fun x => ⟨x,by
    rw [Finset.mem_insert,Finset.mem_singleton]
    exact (automorphismsExercise01QuaternionKernel x).mp ((conjugationKernel Q8).symm ▸ x.property)⟩
  have onto : Function.Surjective f := by
    rintro ⟨x,hx⟩
    rw [Finset.mem_insert,Finset.mem_singleton] at hx
    refine ⟨⟨x,?_⟩,rfl⟩
    exact (conjugationKernel Q8) ▸ (automorphismsExercise01QuaternionKernel x).mpr hx
  rw [Nat.card_congr (Equiv.ofBijective f ⟨fun _ _ h => Subtype.ext (congrArg (fun u : ({1,qMinusOne} : Finset Q8) => u.val) h),onto⟩),
    Nat.card_eq_fintype_card,Fintype.card_coe]
  decide

theorem automorphismsExercise01QuaternionInnerSize :
    Nat.card (innerAutomorphisms Q8) = 4 := by
  rw [orderOfInnerFromCentre,quaternionCentreCardinality,Nat.card_eq_fintype_card]
  decide

theorem automorphismsExercise01QuaternionInnerOrders (f : innerAutomorphisms Q8) :
    (f = 1 ∧ orderOf f = 1) ∨ (f ≠ 1 ∧ orderOf f = 2) := by
  obtain ⟨x,hx⟩ := f.property
  have sq : f^2 = 1 := by
    apply Subtype.ext
    have central (g : Q8) : g^2 ∈ center Q8 := by
      exact Subgroup.mem_center_iff.mpr ((by decide : ∀ g h : Q8, h*(g^2) = g^2*h) g)
    change f.val^2 = 1
    rw [← hx,← map_pow]
    exact show x^2 ∈ (conjugationHom Q8).ker from (conjugationKernel Q8).symm ▸ central x
  by_cases h : f = 1
  · exact Or.inl ⟨h,by rw [h,orderOf_one]⟩
  · let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact Or.inr ⟨h,orderOf_eq_prime sq h⟩

end ExerciseOne

section ExerciseTwo

variable {G : Type*} [Group G]

theorem automorphismsExercise02AtLeastFour [Finite (innerAutomorphisms G)] (noncomm : ¬ ∀ x y : G, x*y = y*x) :
    4 ≤ Nat.card (innerAutomorphisms G) := by
  by_contra notEnough
  have pos : 0 < Nat.card (innerAutomorphisms G) := Nat.card_pos
  have nonsingle : Nat.card (innerAutomorphisms G) ≠ 1 := by
    intro one
    have sub : Subsingleton (innerAutomorphisms G) := (Finite.card_le_one_iff_subsingleton.mp one.le)
    apply noncomm
    apply groupCommutesIffInnerTrivial.mpr
    apply bot_unique
    intro f hf
    exact Subgroup.mem_bot.mpr (congrArg Subtype.val (sub.allEq ⟨f,hf⟩ 1))
  have prime : (Nat.card (innerAutomorphisms G)).Prime := by
    have cases : Nat.card (innerAutomorphisms G) = 2 ∨ Nat.card (innerAutomorphisms G) = 3 := by omega
    rcases cases with h|h
    · rw [h]; exact Nat.prime_two
    · rw [h]; exact Nat.prime_three
  let : Fact (Nat.card (innerAutomorphisms G)).Prime := ⟨prime⟩
  have cyc : IsCyclic (innerAutomorphisms G) := isCyclic_of_prime_card (show Nat.card (innerAutomorphisms G) = Nat.card (innerAutomorphisms G) from rfl)
  exact noncomm (groupCommutesIffInnerTrivial.mpr (cyclicInnerTrivialByPowerProducts cyc))

private abbrev AutS3 := Equiv.Perm (Fin 3)
private def autS3Swap : AutS3 := Equiv.swap 0 1

theorem automorphismsExercise02TranspositionFixed :
    conjugationAutomorphism autS3Swap autS3Swap = autS3Swap ∧
    conjugationAutomorphism autS3Swap (Equiv.swap 0 2) = (Equiv.swap 1 2 : AutS3) ∧
    (Equiv.swap 0 2 : AutS3) ≠ Equiv.swap 1 2 := by
  change autS3Swap*autS3Swap*autS3Swap⁻¹ = autS3Swap ∧
    autS3Swap*Equiv.swap 0 2*autS3Swap⁻¹ = (Equiv.swap 1 2 : AutS3) ∧ _
  decide

theorem automorphismsExercise02WhichConjugationsFixTransposition (g : AutS3) :
    conjugationAutomorphism g autS3Swap = autS3Swap ↔ g = 1 ∨ g = autS3Swap :=
  (by decide : ∀ g : AutS3, g*autS3Swap*g⁻¹ = autS3Swap ↔ g = 1 ∨ g = autS3Swap) g

end ExerciseTwo

section ExerciseThree

variable {G H : Type*} [Group G] [Group H]

-- x.grp.homs.automorphisms.03
def transportAutomorphisms (ψ : G ≃* H) : MulAut G ≃* MulAut H where
  toFun f := (ψ.symm.trans f).trans ψ
  invFun f := (ψ.trans f).trans ψ.symm
  left_inv f := by ext x; change ψ.symm (ψ (f (ψ.symm (ψ x)))) = f x; simp
  right_inv f := by ext x; change ψ (ψ.symm (f (ψ (ψ.symm x)))) = f x; simp
  map_mul' f g := by
    ext x
    change ψ (f (g (ψ.symm x))) = ψ (f (ψ.symm (ψ (g (ψ.symm x)))))
    rw [ψ.symm_apply_apply]

theorem transportedInnerConjugation (ψ : G ≃* H) (g : G) :
    transportAutomorphisms ψ (conjugationAutomorphism g) = conjugationAutomorphism (ψ g) := by
  ext x
  change ψ (g*ψ.symm x*g⁻¹) = ψ g*x*(ψ g)⁻¹
  rw [map_mul,map_mul,map_inv,ψ.apply_symm_apply]

theorem transportMapsInnerOntoInner (ψ : G ≃* H) :
    (innerAutomorphisms G).map (transportAutomorphisms ψ).toMonoidHom = innerAutomorphisms H := by
  ext f
  constructor
  · rintro ⟨_,⟨g,rfl⟩,rfl⟩
    exact ⟨ψ g,(transportedInnerConjugation ψ g).symm⟩
  · rintro ⟨h,rfl⟩
    obtain ⟨g,rfl⟩ := ψ.surjective h
    exact ⟨conjugationAutomorphism g,⟨g,rfl⟩,transportedInnerConjugation ψ g⟩

noncomputable def transportOuterByFirstIso (ψ : G ≃* H) : outerAutomorphisms G ≃* outerAutomorphisms H := by
  let t := transportAutomorphisms ψ
  let π := canonicalProjection (innerAutomorphisms H)
  let c := π.comp t.toMonoidHom
  have ker : c.ker = innerAutomorphisms G := by
    ext f
    change t f ∈ π.ker ↔ f ∈ innerAutomorphisms G
    rw [canonicalProjection_kernel,← transportMapsInnerOntoInner ψ]
    exact ⟨fun ⟨x,hx,e⟩ => t.injective e ▸ hx,fun hx => ⟨f,hx,rfl⟩⟩
  exact (QuotientGroup.quotientMulEquivOfEq ker.symm).trans
    (firstIsoOntoTarget c ((canonicalProjection_surjective _).comp t.surjective))

end ExerciseThree

end

section

section ExerciseFour

private abbrev C4C2 := ZMod 4 × ZMod 2
private def c4c2A : C4C2 := (1,0)
private def c4c2B : C4C2 := (0,1)
private def c4c2Double : C4C2 := (2,0)

private abbrev C4C2Choices := {u : C4C2 // Odd u.1.val} × {v : C4C2 // v.2 = 1 ∧ Even v.1.val}

private def c4c2Lift (n : ℕ) (u : C4C2) (period : (n : ℤ) • u = 0) : ZMod n →+ C4C2 :=
  ZMod.lift n ⟨zmultiplesHom C4C2 u,period⟩

private def c4c2Candidate (p : C4C2Choices) : C4C2 →+ C4C2 :=
  (c4c2Lift 4 p.1.val ((by decide : ∀ u : C4C2, (4 : ℤ) • u = 0) p.1.val)).coprod
    (c4c2Lift 2 p.2.val ((by decide : ∀ v : C4C2, v.2 = 1 ∧ Even v.1.val → (2 : ℤ) • v = 0)
      p.2.val p.2.property))

private theorem c4c2CandidateFormula (p : C4C2Choices) (x y : ℤ) :
    c4c2Candidate p ((x : ZMod 4),(y : ZMod 2)) = x • p.1.val + y • p.2.val := by
  simp only [c4c2Candidate,AddMonoidHom.coprod_apply,c4c2Lift,ZMod.lift_coe,zmultiplesHom_apply]

private theorem c4c2CandidateGeneratorImages (p : C4C2Choices) :
    c4c2Candidate p c4c2A = p.1.val ∧ c4c2Candidate p c4c2B = p.2.val := by
  exact ⟨by simpa [c4c2A] using c4c2CandidateFormula p 1 0,
    by simpa [c4c2B] using c4c2CandidateFormula p 0 1⟩

private theorem c4c2Word (x y : ℤ) :
    ((x : ZMod 4),(y : ZMod 2)) = x • c4c2A + y • c4c2B := by
  exact Prod.ext (by simp [c4c2A,c4c2B,zsmul_eq_mul]) (by simp [c4c2A,c4c2B,zsmul_eq_mul])

private theorem c4c2DeterminedByGenerators (f g : C4C2 →+ C4C2)
    (a : f c4c2A = g c4c2A) (b : f c4c2B = g c4c2B) : f = g := by
  apply AddMonoidHom.ext
  rintro ⟨x,y⟩
  obtain ⟨x,rfl⟩ := ZMod.intCast_surjective x
  obtain ⟨y,rfl⟩ := ZMod.intCast_surjective y
  rw [c4c2Word,map_add,map_add,map_zsmul,map_zsmul,map_zsmul,map_zsmul,a,b]

private theorem c4c2CandidateSurjective (p : C4C2Choices) :
    Function.Surjective (c4c2Candidate p) := by
  let f := c4c2Candidate p
  let points (u v : C4C2) : Fin 5 → C4C2 := ![0,u,2 • u,3 • u,v]
  have separates : ∀ u v : C4C2, Odd u.1.val →
      v.2 = 1 ∧ Even v.1.val → Function.Injective (points u v) := by decide
  have sources (i : Fin 5) : points p.1.val p.2.val i ∈ f.range := by
    have eA := (c4c2CandidateGeneratorImages p).1
    have eB := (c4c2CandidateGeneratorImages p).2
    have inRangeU : p.1.val ∈ f.range := ⟨c4c2A,eA⟩
    fin_cases i
    · exact f.range.zero_mem
    · exact inRangeU
    · exact f.range.nsmul_mem inRangeU 2
    · exact f.range.nsmul_mem inRangeU 3
    · exact ⟨c4c2B,eB⟩
  let embed : Fin 5 → f.range := fun i => ⟨_,sources i⟩
  have low : 5 ≤ Nat.card f.range := by
    simpa only [Nat.card_fin] using Nat.card_le_card_of_injective embed
      (fun a b e => separates _ _ p.1.property p.2.property (congrArg (fun z : f.range => z.val) e))
  have divides : Nat.card f.range ∣ Nat.card C4C2 := ⟨f.range.index,f.range.card_mul_index.symm⟩
  have eight : Nat.card C4C2 = 8 := by rw [Nat.card_eq_fintype_card]; decide
  rw [eight] at divides
  have all : Nat.card f.range = 8 := by
    have upper : Nat.card f.range ≤ 8 := Nat.le_of_dvd (by decide) divides
    have table : ∀ k : Fin 9, 5 ≤ k.val → k.val ∣ 8 → k.val = 8 := by decide
    exact table ⟨Nat.card f.range,by omega⟩ low divides
  have top : f.range = ⊤ := AddSubgroup.eq_top_of_card_eq f.range (all.trans eight.symm)
  exact AddMonoidHom.range_eq_top.mp top

private noncomputable def c4c2CandidateEquiv (p : C4C2Choices) : AddAut C4C2 :=
  AddEquiv.ofBijective (c4c2Candidate p) ⟨Finite.injective_iff_surjective.mpr
    (c4c2CandidateSurjective p),c4c2CandidateSurjective p⟩

private theorem c4c2OrdersFour (u : C4C2) : addOrderOf u = 4 ↔ Odd u.1.val := by
  have case : ∀ v : C4C2, (4 : ℕ) • v = 0 ∧ ((2 : ℕ) • v ≠ 0 ↔ Odd v.1.val) := by decide
  constructor
  · intro order
    apply (case u).2.mp
    intro e
    have h := addOrderOf_dvd_iff_nsmul_eq_zero.mpr e
    rw [order] at h
    omega
  · intro odd
    have dvd : addOrderOf u ∣ 4 := addOrderOf_dvd_iff_nsmul_eq_zero.mpr (case u).1
    by_contra ne
    have toTwo : addOrderOf u ∣ 2 := by
      have cases : addOrderOf u = 1 ∨ addOrderOf u = 2 := by
        have upper := Nat.le_of_dvd (by decide : 0 < 4) dvd
        interval_cases h : addOrderOf u <;> omega
      rcases cases with h|h
      · rw [h]; decide
      · rw [h]
    exact ((case u).2.mpr odd) (addOrderOf_dvd_iff_nsmul_eq_zero.mp toTwo)

private theorem c4c2ImageOfSecond (f : AddAut C4C2) :
    (f c4c2B).2 = 1 ∧ Even (f c4c2B).1.val := by
  have doubled : (2 : ℕ) • f c4c2B = 0 := by
    rw [← map_nsmul, show (2 : ℕ) • c4c2B = 0 by decide,map_zero]
  have nonzero : f c4c2B ≠ 0 := fun h => (by decide : c4c2B ≠ 0) (f.injective (h.trans f.map_zero.symm))
  have oddA : Odd (f c4c2A).1.val := (c4c2OrdersFour _).mp
    ((f.addOrderOf_eq c4c2A).trans ((c4c2OrdersFour c4c2A).mpr (by decide)))
  have twoA : (2 : ℕ) • f c4c2A = c4c2Double :=
    (by decide : ∀ u : C4C2, Odd u.1.val → (2 : ℕ) • u = c4c2Double) _ oddA
  have other : f c4c2B ≠ c4c2Double := by
    intro e
    rw [← twoA,← map_nsmul] at e
    exact (by decide : c4c2B ≠ (2 : ℕ) • c4c2A) (f.injective e)
  exact (by decide : ∀ v : C4C2, (2 : ℕ) • v = 0 → v ≠ 0 → v ≠ c4c2Double →
    v.2 = 1 ∧ Even v.1.val) _ doubled nonzero other

-- x.grp.homs.automorphisms.04
noncomputable def automorphismsExercise04ByGeneratorChoices : AddAut C4C2 ≃ C4C2Choices where
  toFun f := (⟨f c4c2A,(c4c2OrdersFour _).mp
    ((f.addOrderOf_eq c4c2A).trans ((c4c2OrdersFour c4c2A).mpr (by decide)))⟩,
    ⟨f c4c2B,c4c2ImageOfSecond f⟩)
  invFun := c4c2CandidateEquiv
  left_inv f := by
    have e := c4c2CandidateGeneratorImages
      (⟨f c4c2A,(c4c2OrdersFour _).mp
        ((f.addOrderOf_eq c4c2A).trans ((c4c2OrdersFour c4c2A).mpr (by decide)))⟩,
        ⟨f c4c2B,c4c2ImageOfSecond f⟩)
    have h := c4c2DeterminedByGenerators _ f.toAddMonoidHom e.1 e.2
    apply AddEquiv.ext
    intro x
    exact congrArg (fun f : C4C2 →+ C4C2 => f x) h
  right_inv p := Prod.ext (Subtype.ext (c4c2CandidateGeneratorImages p).1)
    (Subtype.ext (c4c2CandidateGeneratorImages p).2)

theorem automorphismsExercise04Count : Nat.card (AddAut C4C2) = 8 := by
  rw [Nat.card_congr automorphismsExercise04ByGeneratorChoices,Nat.card_eq_fintype_card]
  decide

private def c4c2Alpha : C4C2Choices := (⟨(1,1),by decide⟩,⟨(0,1),by decide⟩)
private def c4c2Beta : C4C2Choices := (⟨(1,0),by decide⟩,⟨(2,1),by decide⟩)
private def c4c2InvertFirst : C4C2Choices := (⟨(3,0),by decide⟩,⟨(0,1),by decide⟩)

theorem automorphismsExercise04Noncommuting :
    (c4c2CandidateEquiv c4c2Beta).trans (c4c2CandidateEquiv c4c2Alpha) ≠
      (c4c2CandidateEquiv c4c2Alpha).trans (c4c2CandidateEquiv c4c2Beta) := by
  intro eq
  have h := congrArg (fun f : AddAut C4C2 => f c4c2A) eq
  change c4c2Candidate c4c2Alpha (c4c2Candidate c4c2Beta c4c2A) =
    c4c2Candidate c4c2Beta (c4c2Candidate c4c2Alpha c4c2A) at h
  rw [(c4c2CandidateGeneratorImages _).1,(c4c2CandidateGeneratorImages _).1] at h
  change c4c2Candidate c4c2Alpha ((1 : ℤ), (0 : ℤ)) = c4c2Candidate c4c2Beta ((1 : ℤ),(1 : ℤ)) at h
  rw [c4c2CandidateFormula,c4c2CandidateFormula] at h
  exact (by decide : (1 : ℤ) • c4c2Alpha.1.val + (0 : ℤ) • c4c2Alpha.2.val ≠
    (1 : ℤ) • c4c2Beta.1.val + (1 : ℤ) • c4c2Beta.2.val) h

theorem automorphismsExercise04FixedByAll (x : C4C2) :
    (∀ f : AddAut C4C2, f x = x) ↔ x = 0 ∨ x = c4c2Double := by
  constructor
  · intro fix
    have first := fix (c4c2CandidateEquiv c4c2InvertFirst)
    have second := fix (c4c2CandidateEquiv c4c2Beta)
    have rep : ((((x.1.val : ℤ) : ZMod 4), ((x.2.val : ℤ) : ZMod 2)) : C4C2) = x := by
      apply Prod.ext
      · exact (Int.cast_natCast x.1.val).trans (ZMod.natCast_zmod_val x.1)
      · exact (Int.cast_natCast x.2.val).trans (ZMod.natCast_zmod_val x.2)
    change c4c2Candidate c4c2InvertFirst x = x at first
    change c4c2Candidate c4c2Beta x = x at second
    have eval (p : C4C2Choices) :
        c4c2Candidate p x = (x.1.val : ℤ) • p.1.val + (x.2.val : ℤ) • p.2.val :=
      (congrArg (c4c2Candidate p) rep.symm).trans (c4c2CandidateFormula p x.1.val x.2.val)
    rw [eval] at first second
    exact (by decide : ∀ x : C4C2,
      (x.1.val : ℤ) • c4c2InvertFirst.1.val + (x.2.val : ℤ) • c4c2InvertFirst.2.val = x →
      (x.1.val : ℤ) • c4c2Beta.1.val + (x.2.val : ℤ) • c4c2Beta.2.val = x →
      x = 0 ∨ x = c4c2Double) x first second
  · rintro (rfl|rfl) f
    · exact f.map_zero
    · have h : Odd (f c4c2A).1.val := (automorphismsExercise04ByGeneratorChoices f).1.property
      rw [← (show (2 : ℕ) • c4c2A = c4c2Double by decide),map_nsmul]
      exact (by decide : ∀ u : C4C2, Odd u.1.val → (2 : ℕ) • u = c4c2Double) _ h

end ExerciseFour

end

section

section ExerciseFive

open DihedralGroup Subgroup

private abbrev AutD5 := DihedralGroup 5
private def autD5r : AutD5 := r 1
private def autD5s : AutD5 := sr 0

private def autD5Scale (k : ZMod 5) : AutD5 →* AutD5 where
  toFun
  | r a => r (k*a)
  | sr a => sr (k*a)
  map_one' := by change r (k*0) = 1; rw [mul_zero,r_zero]
  map_mul' := by
    rintro (a|a) (b|b) <;> simp only [r_mul_r,r_mul_sr,sr_mul_r,sr_mul_sr,mul_add,mul_sub]

private def autD5Outer : MulAut AutD5 where
  toFun := autD5Scale 2
  invFun := autD5Scale 3
  left_inv := by
    rintro (a|a)
    · change r (3*(2*a)) = r a
      rw [← mul_assoc,show (3 : ZMod 5)*2 = 1 by decide,one_mul]
    · change sr (3*(2*a)) = sr a
      rw [← mul_assoc,show (3 : ZMod 5)*2 = 1 by decide,one_mul]
  right_inv := by
    rintro (a|a)
    · change r (2*(3*a)) = r a
      rw [← mul_assoc,show (2 : ZMod 5)*3 = 1 by decide,one_mul]
    · change sr (2*(3*a)) = sr a
      rw [← mul_assoc,show (2 : ZMod 5)*3 = 1 by decide,one_mul]
  map_mul' := (autD5Scale 2).map_mul

private theorem autD5ConjugatesOfRotation (g : AutD5) :
    g*autD5r*g⁻¹ = r 1 ∨ g*autD5r*g⁻¹ = r 4 := by
  rcases g with a|a
  · left
    change r a*r 1*(r a)⁻¹ = r 1
    rw [r_mul_r,inv_r,r_mul_r]
    congr 1
    ring
  · right
    change sr a*r 1*(sr a)⁻¹ = r 4
    rw [sr_mul_r,inv_sr,sr_mul_sr]
    calc
      r (a-(a+1)) = r (-1 : ZMod 5) := by congr 1; ring
      _ = r 4 := by decide

theorem automorphismsExercise05MovesRotationOutsideItsClass :
    autD5Outer autD5r = r 2 ∧ autD5Outer autD5s = autD5s ∧
    autD5Outer autD5r ∉ conjugacyClassSet autD5r := by
  refine ⟨rfl,rfl,?_⟩
  rintro ⟨g,e⟩
  change g*autD5r*g⁻¹ = r (2 : ZMod 5) at e
  have wrong : r (2 : ZMod 5) = r 1 ∨ r (2 : ZMod 5) = r 4 := e ▸ autD5ConjugatesOfRotation g
  exact (by decide : ¬ (r (2 : ZMod 5) = r 1 ∨ r (2 : ZMod 5) = r 4)) wrong

theorem automorphismsExercise05TrivialCentre : center AutD5 = ⊥ := by
  apply bot_unique
  intro g h
  have comm := Subgroup.mem_center_iff.mp h
  have both : ∀ g : AutD5, autD5r*g = g*autD5r → autD5s*g = g*autD5s → g = 1 := by decide
  exact Subgroup.mem_bot.mpr (both g (comm autD5r) (comm autD5s))

theorem automorphismsExercise05InnerCount : Nat.card (innerAutomorphisms AutD5) = 10 := by
  rw [orderOfInnerFromCentre,automorphismsExercise05TrivialCentre,Subgroup.card_bot,Nat.div_one,
    Nat.card_eq_fintype_card,DihedralGroup.card]

private theorem autD5ReflectionsHaveOrderTwo (g : AutD5) :
    orderOf g = 2 ↔ ∃ j : ZMod 5, g = sr j := by
  cases g with
  | r a =>
    constructor
    · intro two
      have square : r a * r a = 1 := by rw [← pow_two,← two,pow_orderOf_eq_one]
      have ident : r a = (1 : AutD5) :=
        (by decide : ∀ a : ZMod 5, r a*r a = 1 → r a = 1) a square
      rw [ident,orderOf_one] at two
      contradiction
    · rintro ⟨_,h⟩
      cases h
  | sr a =>
    constructor
    · intro _
      exact ⟨a,rfl⟩
    · intro _
      let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      apply orderOf_eq_prime
      · rw [pow_two,sr_mul_sr,sub_self,r_zero]
      · intro h
        rw [← r_zero] at h
        cases h

theorem automorphismsExercise05ReflectionImages (f : MulAut AutD5) :
    ∃ j : ZMod 5, f autD5s = sr j := by
  have h := (autD5ReflectionsHaveOrderTwo autD5s).mpr ⟨0,rfl⟩
  exact (autD5ReflectionsHaveOrderTwo (f autD5s)).mp ((f.orderOf_eq autD5s).trans h)

end ExerciseFive

end

section

section AutomorphismsExercises06And10

open Subgroup
open Arche.Lessons.Homomorphisms.FirstIsomorphism

private abbrev AutomorphismsExQ8 := QuaternionGroup 2
private def automorphismsExQ8Minus : AutomorphismsExQ8 := QuaternionGroup.a 2
private def automorphismsExQ8I : AutomorphismsExQ8 := QuaternionGroup.a 1
private def automorphismsExQ8J : AutomorphismsExQ8 := QuaternionGroup.xa 0
private def automorphismsExQ8K : AutomorphismsExQ8 := automorphismsExQ8I * automorphismsExQ8J

private def automorphismsEx06Rotate (x : AutomorphismsExQ8) : AutomorphismsExQ8 :=
  if x = 1 then 1
  else if x = automorphismsExQ8Minus then automorphismsExQ8Minus
  else if x = automorphismsExQ8I then automorphismsExQ8J
  else if x = automorphismsExQ8Minus * automorphismsExQ8I then automorphismsExQ8Minus * automorphismsExQ8J
  else if x = automorphismsExQ8J then automorphismsExQ8K
  else if x = automorphismsExQ8Minus * automorphismsExQ8J then automorphismsExQ8Minus * automorphismsExQ8K
  else if x = automorphismsExQ8K then automorphismsExQ8I
  else automorphismsExQ8Minus * automorphismsExQ8I

private def automorphismsEx06Signed (negative : Bool) (x : AutomorphismsExQ8) : AutomorphismsExQ8 :=
  if negative then automorphismsExQ8Minus * x else x

private def automorphismsEx06Basis (i : Fin 4) : AutomorphismsExQ8 :=
  ![1, automorphismsExQ8I, automorphismsExQ8J, automorphismsExQ8K] i

theorem automorphismsEx06PreservesQuaternionRules :
    automorphismsEx06Rotate 1 = 1 ∧
    automorphismsEx06Rotate automorphismsExQ8Minus = automorphismsExQ8Minus ∧
    automorphismsEx06Rotate automorphismsExQ8I = automorphismsExQ8J ∧
    automorphismsEx06Rotate automorphismsExQ8J = automorphismsExQ8K ∧
    automorphismsEx06Rotate automorphismsExQ8K = automorphismsExQ8I ∧
    (∀ x : AutomorphismsExQ8, automorphismsEx06Rotate (automorphismsExQ8Minus * x) =
      automorphismsExQ8Minus * automorphismsEx06Rotate x) ∧
    ∀ i j : Fin 4,
      automorphismsEx06Rotate (automorphismsEx06Basis i * automorphismsEx06Basis j) =
        automorphismsEx06Rotate (automorphismsEx06Basis i) *
          automorphismsEx06Rotate (automorphismsEx06Basis j) := by
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

private theorem automorphismsEx06RotateMul (x y : AutomorphismsExQ8) :
    automorphismsEx06Rotate (x * y) = automorphismsEx06Rotate x * automorphismsEx06Rotate y := by
  have represents : ∀ x : AutomorphismsExQ8, ∃ i : Fin 4, ∃ neg : Bool,
      automorphismsEx06Signed neg (automorphismsEx06Basis i) = x := by decide
  have signProduct : ∀ b c : Bool, ∀ x y : AutomorphismsExQ8,
      automorphismsEx06Signed b x * automorphismsEx06Signed c y =
        automorphismsEx06Signed (b != c) (x * y) := by decide
  have commuteSign (b : Bool) (x : AutomorphismsExQ8) :
      automorphismsEx06Rotate (automorphismsEx06Signed b x) =
        automorphismsEx06Signed b (automorphismsEx06Rotate x) := by
    cases b
    · rfl
    · exact automorphismsEx06PreservesQuaternionRules.2.2.2.2.2.1 x
  obtain ⟨i, b, rfl⟩ := represents x
  obtain ⟨j, c, rfl⟩ := represents y
  rw [signProduct, commuteSign, automorphismsEx06PreservesQuaternionRules.2.2.2.2.2.2,
    commuteSign, commuteSign, signProduct]

def automorphismsEx06QuaternionRotation : MulAut AutomorphismsExQ8 where
  toFun := automorphismsEx06Rotate
  invFun x := automorphismsEx06Rotate (automorphismsEx06Rotate x)
  left_inv := (by decide : ∀ x : AutomorphismsExQ8,
    automorphismsEx06Rotate (automorphismsEx06Rotate (automorphismsEx06Rotate x)) = x)
  right_inv := (by decide : ∀ x : AutomorphismsExQ8,
    automorphismsEx06Rotate (automorphismsEx06Rotate (automorphismsEx06Rotate x)) = x)
  map_mul' := automorphismsEx06RotateMul

theorem automorphismsEx06QuaternionOuterOrderThree :
    (¬ IsMulCommutative AutomorphismsExQ8) ∧ orderOf automorphismsEx06QuaternionRotation = 3 ∧
    automorphismsEx06QuaternionRotation ∉ innerAutomorphisms AutomorphismsExQ8 ∧
    orderOf (automorphismsEx06QuaternionRotation : outerAutomorphisms AutomorphismsExQ8) = 3 := by
  have cube : automorphismsEx06QuaternionRotation ^ 3 = 1 := by
    ext x
    change automorphismsEx06Rotate (automorphismsEx06Rotate (automorphismsEx06Rotate x)) = x
    exact (by decide : ∀ x : AutomorphismsExQ8,
      automorphismsEx06Rotate (automorphismsEx06Rotate (automorphismsEx06Rotate x)) = x) x
  have ni : automorphismsEx06QuaternionRotation ∉ innerAutomorphisms AutomorphismsExQ8 := by
    rintro ⟨g, eq⟩
    have result : g * automorphismsExQ8I * g⁻¹ = automorphismsExQ8J :=
      congrArg (fun f : MulAut AutomorphismsExQ8 => f automorphismsExQ8I) eq
    exact (by decide : ∀ g : AutomorphismsExQ8, g * automorphismsExQ8I * g⁻¹ ≠ automorphismsExQ8J) g result
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  refine ⟨?_, orderOf_eq_prime cube (fun e => ni (e.symm ▸ (innerAutomorphisms _).one_mem)),
    ni, ?_⟩
  · intro h
    exact (by decide : automorphismsExQ8I * automorphismsExQ8J ≠ automorphismsExQ8J * automorphismsExQ8I)
      (h.is_comm.comm _ _)
  · apply orderOf_eq_prime
    · change (QuotientGroup.mk' _) automorphismsEx06QuaternionRotation ^ 3 = 1
      rw [← map_pow, cube, map_one]
    · exact fun eq => ni ((QuotientGroup.eq_one_iff _).mp eq)

theorem automorphismsEx06ConjugacyClassOfI :
    conjugacyClassSet automorphismsExQ8I =
      {automorphismsExQ8I, automorphismsExQ8Minus * automorphismsExQ8I} := by
  ext x
  change (∃ g : AutomorphismsExQ8, g * automorphismsExQ8I * g⁻¹ = x) ↔
    x = automorphismsExQ8I ∨ x = automorphismsExQ8Minus * automorphismsExQ8I
  exact (by decide : ∀ x : AutomorphismsExQ8,
    (∃ g : AutomorphismsExQ8, g * automorphismsExQ8I * g⁻¹ = x) ↔
      x = automorphismsExQ8I ∨ x = automorphismsExQ8Minus * automorphismsExQ8I) x

private abbrev AutomorphismsExC3 := Multiplicative (ZMod 3)

theorem automorphismsEx06AlternativeProduct :
    let rho := MulEquiv.prodCongr automorphismsEx06QuaternionRotation (MulEquiv.refl AutomorphismsExC3)
    (¬ IsMulCommutative (AutomorphismsExQ8 × AutomorphismsExC3)) ∧ orderOf rho = 3 ∧
      rho ∉ innerAutomorphisms (AutomorphismsExQ8 × AutomorphismsExC3) := by
  dsimp only
  let rho := MulEquiv.prodCongr automorphismsEx06QuaternionRotation (MulEquiv.refl AutomorphismsExC3)
  have ni : rho ∉ innerAutomorphisms (AutomorphismsExQ8 × AutomorphismsExC3) := by
    rintro ⟨g, eq⟩
    have c := congrArg (fun f : MulAut (AutomorphismsExQ8 × AutomorphismsExC3) =>
      (f (automorphismsExQ8I, 1)).1) eq
    change g.1 * automorphismsExQ8I * g.1⁻¹ = automorphismsExQ8J at c
    exact (by decide : ∀ g : AutomorphismsExQ8, g * automorphismsExQ8I * g⁻¹ ≠ automorphismsExQ8J) g.1 c
  have cube : rho ^ 3 = 1 := by
    ext x
    · change (automorphismsEx06QuaternionRotation ^ 3) x.1 = x.1
      have h := pow_orderOf_eq_one automorphismsEx06QuaternionRotation
      rw [automorphismsEx06QuaternionOuterOrderThree.2.1] at h
      rw [h]
      rfl
    · rfl
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have notOne : rho ≠ 1 := by
    intro eq
    apply ni
    rw [eq]
    exact (innerAutomorphisms _).one_mem
  refine ⟨?_, orderOf_eq_prime cube notOne, ni⟩
  intro comm
  have eq := comm.is_comm.comm (automorphismsExQ8I, (1 : AutomorphismsExC3)) (automorphismsExQ8J, 1)
  exact (by decide : automorphismsExQ8I * automorphismsExQ8J ≠ automorphismsExQ8J * automorphismsExQ8I)
    (congrArg Prod.fst eq)

private abbrev AutomorphismsExD4 := DihedralGroup 4
private def automorphismsExD4R : AutomorphismsExD4 := DihedralGroup.r 1

private theorem automorphismsEx10CentreD4Carrier :
    (center AutomorphismsExD4 : Set AutomorphismsExD4) =
      (({1, automorphismsExD4R ^ 2} : Finset AutomorphismsExD4) : Set AutomorphismsExD4) := by
  exact Set.ext fun x => mem_center_iff.trans
    ((by decide : ∀ x : AutomorphismsExD4, (∀ y : AutomorphismsExD4, y * x = x * y) ↔
      x ∈ ({1, automorphismsExD4R ^ 2} : Finset AutomorphismsExD4)) x)

private theorem automorphismsEx10CentreQ8Carrier :
    (center AutomorphismsExQ8 : Set AutomorphismsExQ8) =
      (({1, automorphismsExQ8Minus} : Finset AutomorphismsExQ8) : Set AutomorphismsExQ8) := by
  exact Set.ext fun x => mem_center_iff.trans
    ((by decide : ∀ x : AutomorphismsExQ8, (∀ y : AutomorphismsExQ8, y * x = x * y) ↔
      x ∈ ({1, automorphismsExQ8Minus} : Finset AutomorphismsExQ8)) x)

private theorem automorphismsEx10KleinFromCentralSquares {G : Type*} [Group G] [Finite G]
    (sz : Nat.card (innerAutomorphisms G) = 4) (squares : ∀ x : G, x ^ 2 ∈ center G) :
    IsKleinFour (innerAutomorphisms G) := by
  refine ⟨sz, ?_⟩
  have square (f : innerAutomorphisms G) : f ^ 2 = 1 := by
    obtain ⟨x, eq⟩ := f.property
    apply Subtype.ext
    change f.val ^ 2 = 1
    rw [← eq, ← map_pow]
    change x ^ 2 ∈ (conjugationHom G).ker
    rw [conjugationKernel]
    exact squares x
  have nt : Nontrivial (innerAutomorphisms G) := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨f, ne⟩ := exists_ne (1 : innerAutomorphisms G)
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have order : orderOf f = 2 := orderOf_eq_prime (square f) ne
  exact Nat.dvd_antisymm (Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr square)
    (order ▸ Monoid.order_dvd_exponent f)

theorem automorphismsEx10D4InnerKlein : IsKleinFour (innerAutomorphisms AutomorphismsExD4) := by
  apply automorphismsEx10KleinFromCentralSquares
  · have c : Nat.card (center AutomorphismsExD4) = 2 := by
      change Nat.card (↑(center AutomorphismsExD4 : Set AutomorphismsExD4)) = 2
      rw [automorphismsEx10CentreD4Carrier]
      exact (Nat.card_eq_finsetCard ({1, automorphismsExD4R ^ 2} : Finset AutomorphismsExD4)).trans (by decide)
    rw [orderOfInnerFromCentre, DihedralGroup.nat_card, c]
  · intro x
    change x ^ 2 ∈ (center AutomorphismsExD4 : Set AutomorphismsExD4)
    rw [automorphismsEx10CentreD4Carrier]
    exact (by decide : ∀ x : AutomorphismsExD4, x ^ 2 ∈ ({1, automorphismsExD4R ^ 2} : Finset AutomorphismsExD4)) x

theorem automorphismsEx10Q8InnerKlein : IsKleinFour (innerAutomorphisms AutomorphismsExQ8) := by
  apply automorphismsEx10KleinFromCentralSquares
  · have c : Nat.card (center AutomorphismsExQ8) = 2 := by
      change Nat.card (↑(center AutomorphismsExQ8 : Set AutomorphismsExQ8)) = 2
      rw [automorphismsEx10CentreQ8Carrier]
      exact (Nat.card_eq_finsetCard ({1, automorphismsExQ8Minus} : Finset AutomorphismsExQ8)).trans (by decide)
    rw [orderOfInnerFromCentre, c, Nat.card_eq_fintype_card]
    decide
  · intro x
    change x ^ 2 ∈ (center AutomorphismsExQ8 : Set AutomorphismsExQ8)
    rw [automorphismsEx10CentreQ8Carrier]
    exact (by decide : ∀ x : AutomorphismsExQ8, x ^ 2 ∈ ({1, automorphismsExQ8Minus} : Finset AutomorphismsExQ8)) x

theorem automorphismsEx10NamedSameInnerDifferentGroups :
    Nonempty (innerAutomorphisms AutomorphismsExD4 ≃* innerAutomorphisms AutomorphismsExQ8) ∧
      ¬ Nonempty (AutomorphismsExD4 ≃* AutomorphismsExQ8) := by
  have : IsKleinFour (innerAutomorphisms AutomorphismsExD4) := automorphismsEx10D4InnerKlein
  have : IsKleinFour (innerAutomorphisms AutomorphismsExQ8) := automorphismsEx10Q8InnerKlein
  exact ⟨IsKleinFour.nonempty_mulEquiv, firstIsoEx06D4AndQ8DifferentInvolutionCounts.2.2⟩

theorem automorphismsEx10NoOrderTwoInner (G : Type*) [Group G] :
    Nat.card (innerAutomorphisms G) ≠ 2 := by
  intro two
  have : Finite (innerAutomorphisms G) := Nat.finite_of_card_ne_zero (by rw [two]; decide)
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have trivial := cyclicInnerTrivialThroughCentre (isCyclic_of_prime_card two)
  rw [trivial, Subgroup.card_bot] at two
  contradiction

theorem automorphismsEx06D4OuterOrderFromAutomorphismOrder
    (size : Nat.card (MulAut AutomorphismsExD4) = 8) :
    Nat.card (outerAutomorphisms AutomorphismsExD4) = 2 ∧
      ¬ ∃ x : outerAutomorphisms AutomorphismsExD4, orderOf x = 3 := by
  have h : IsKleinFour (innerAutomorphisms AutomorphismsExD4) := automorphismsEx10D4InnerKlein
  have : Finite (MulAut AutomorphismsExD4) := Nat.finite_of_card_ne_zero (by rw [size]; decide)
  have card : Nat.card (outerAutomorphisms AutomorphismsExD4) = 2 := by
    rw [← Subgroup.index_eq_card, Subgroup.index_eq_card_div, size, h.card_four]
  refine ⟨card, ?_⟩
  rintro ⟨x, hx⟩
  have dvd := _root_.orderOf_dvd_natCard x
  rw [hx, card] at dvd
  exact (by decide : ¬ (3 : ℕ) ∣ 2) dvd

end AutomorphismsExercises06And10
section AutomorphismsExercises07And09

open Subgroup

/-- Exercise 7 uses additivity first on integers and then on a rational numerator and denominator. -/
theorem automorphismsEx07PreservesIntegerMultiples (f : ℚ ≃+ ℚ) (n : ℤ) (x : ℚ) :
    f ((n : ℚ) * x) = (n : ℚ) * f x := by
  simpa only [zsmul_eq_mul] using map_zsmul f n x

theorem automorphismsEx07DeterminedByOne (f : ℚ ≃+ ℚ) (x : ℚ) : f x = f 1 * x := by
  let c := f 1
  let n := x.num
  let m := x.den
  have rep : (n : ℚ) / m = x := Rat.num_div_den x
  have mNe : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
  have atInteger : f (n : ℚ) = (n : ℚ) * c := by
    simpa only [mul_one] using automorphismsEx07PreservesIntegerMultiples f n 1
  have pair : (m : ℚ) * f ((n : ℚ) / m) = (n : ℚ) * c := by
    calc
      (m : ℚ) * f ((n : ℚ) / m) = f ((m : ℚ) * ((n : ℚ) / m)) := by
        simpa only [Int.cast_natCast] using (automorphismsEx07PreservesIntegerMultiples f (m : ℤ)
          ((n : ℚ) / m)).symm
      _ = f (n : ℚ) := by
        congr 1
        field_simp
      _ = (n : ℚ) * c := atInteger
  rw [← rep]
  change f ((n : ℚ) / m) = c * ((n : ℚ) / m)
  apply mul_left_cancel₀ mNe
  calc
    (m : ℚ) * f ((n : ℚ) / m) = (n : ℚ) * c := pair
    _ = (m : ℚ) * (c * ((n : ℚ) / m)) := by field_simp

private theorem automorphismsEx07MultiplierNonzero (f : ℚ ≃+ ℚ) : f 1 ≠ 0 := by
  intro zero
  have equal : f 1 = f 0 := zero.trans (map_zero f).symm
  exact one_ne_zero (f.injective equal)

private def automorphismsEx07Scalar (c : ℚˣ) : ℚ ≃+ ℚ where
  toFun x := c.val * x
  invFun x := c.inv * x
  left_inv x := by
    change c.inv * (c.val * x) = x
    rw [← mul_assoc, c.inv_val, one_mul]
  right_inv x := by
    change c.val * (c.inv * x) = x
    rw [← mul_assoc, c.val_inv, one_mul]
  map_add' x y := mul_add _ x y

noncomputable def automorphismsEx07Rationals :
    ℚˣ ≃* Multiplicative (ℚ ≃+ ℚ) := by
  let μ : ℚˣ →* Multiplicative (ℚ ≃+ ℚ) :=
    { toFun := fun c => Multiplicative.ofAdd (automorphismsEx07Scalar c)
      map_one' := AddEquiv.ext (fun x => one_mul x)
      map_mul' := fun c d => AddEquiv.ext (fun x => mul_assoc c.val d.val x) }
  refine MulEquiv.ofBijective μ ⟨?_, ?_⟩
  · intro c d h
    apply Units.ext
    have eq := congrArg (fun e : Multiplicative (ℚ ≃+ ℚ) => e.toAdd 1) h
    change c.val * 1 = d.val * 1 at eq
    simpa only [mul_one] using eq
  · intro f
    let c := Units.mk0 (f.toAdd 1) (automorphismsEx07MultiplierNonzero f.toAdd)
    refine ⟨c, AddEquiv.ext (fun x => ?_)⟩
    exact (automorphismsEx07DeterminedByOne f.toAdd x).symm

theorem automorphismsEx07NamedCounterexamples :
    let f := automorphismsEx07Scalar (Units.mk0 (2 : ℚ) (by norm_num))
    f 1 ≠ 1 ∧ f 1 ≠ -1 ∧ f ((1 : ℚ) / 1) ≠ f 1 / f 1 := by
  dsimp only [automorphismsEx07Scalar]
  change (2 : ℚ) * 1 ≠ 1 ∧ (2 : ℚ) * 1 ≠ -1 ∧ (2 : ℚ) * (1 / 1) ≠ (2 * 1) / (2 * 1)
  norm_num

theorem automorphismsEx07NoAdditiveGenerator (q : ℚ) : AddSubgroup.zmultiples q ≠ ⊤ := by
  intro top
  by_cases zero : q = 0
  · have one : (1 : ℚ) ∈ AddSubgroup.zmultiples q := top.symm ▸ AddSubgroup.mem_top 1
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp one
    rw [zero, smul_zero] at hn
    exact zero_ne_one hn
  · have half : q / 2 ∈ AddSubgroup.zmultiples q := top.symm ▸ AddSubgroup.mem_top _
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp half
    rw [zsmul_eq_mul] at hn
    have scaled : ((2 * n : ℤ) : ℚ) = 1 := by
      apply mul_right_cancel₀ zero
      push_cast
      calc
        (2 * (n : ℚ)) * q = 2 * ((n : ℚ) * q) := mul_assoc _ _ _
        _ = q := by rw [hn]; ring
        _ = 1 * q := (one_mul _).symm
    have impossible : 2 * n = 1 := by exact_mod_cast scaled
    omega

private theorem automorphismsEx09BasisSwap {M : Type*} [AddCommGroup M] [Finite M]
    (two : ∀ x : M, (2 : ℕ) • x = 0) (large : 2 < Nat.card M) :
    ∃ f : M ≃+ M, f ≠ AddEquiv.refl M := by
  classical
  let _ := AddCommGroup.zmodModule two
  have fieldFact : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let B := Module.finBasis (ZMod 2) M
  let n := Module.finrank (ZMod 2) M
  have card : Nat.card M = 2 ^ n := by
    calc
      Nat.card M = Nat.card (Fin n → ZMod 2) := Nat.card_congr B.equivFun.toEquiv
      _ = 2 ^ n := by rw [Nat.card_fun, Nat.card_fin, Nat.card_zmod]
  have n2 : 2 ≤ n := by
    by_contra! h
    have options : n = 0 ∨ n = 1 := by omega
    rcases options with zero | one
    · rw [card, zero, pow_zero] at large
      omega
    · rw [card, one, pow_one] at large
      omega
  let i : Fin n := ⟨0, Nat.zero_lt_of_lt (Nat.lt_of_lt_of_le Nat.one_lt_two n2)⟩
  let j : Fin n := ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two n2⟩
  let T := B.equiv B (Equiv.swap i j)
  refine ⟨T.toAddEquiv, ?_⟩
  intro same
  have atBasis : T (B i) = B i := congrArg (fun f : M ≃+ M => f (B i)) same
  rw [Module.Basis.equiv_apply, Equiv.swap_apply_left] at atBasis
  have ij := B.injective atBasis
  exact (by decide : (1 : ℕ) ≠ 0) (congrArg Fin.val ij)

theorem automorphismsEx09OnlyIdentityAtMostTwo {G : Type*} [Group G] [Finite G]
    (trivial : ∀ f : MulAut G, f = 1) : Nat.card G ≤ 2 := by
  have inner : innerAutomorphisms G = ⊥ := by
    apply bot_unique
    intro f _
    exact Subgroup.mem_bot.mpr (trivial f)
  have comm := groupCommutesIffInnerTrivial.mpr inner
  let _ : CommGroup G := { ‹Group G› with mul_comm := comm }
  have two : ∀ x : G, x ^ 2 = 1 := by
    intro x
    have eq : x⁻¹ = x := congrArg (fun f : MulAut G => f x) (trivial (inversionAutomorphism comm))
    calc
      x ^ 2 = x * x := pow_two x
      _ = x⁻¹ * x := congrArg (· * x) eq.symm
      _ = 1 := inv_mul_cancel _
  by_contra! large
  let M := Additive G
  have expt (x : M) : (2 : ℕ) • x = 0 := two x.toMul
  obtain ⟨f, ne⟩ := automorphismsEx09BasisSwap (M := M) expt large
  let g : MulAut G :=
    { toFun := fun x => (f (Additive.ofMul x)).toMul
      invFun := fun x => (f.symm (Additive.ofMul x)).toMul
      left_inv := fun x => f.symm_apply_apply (Additive.ofMul x)
      right_inv := fun x => f.apply_symm_apply (Additive.ofMul x)
      map_mul' := fun x y => map_add f (Additive.ofMul x) (Additive.ofMul y) }
  apply ne
  exact AddEquiv.ext fun x => congrArg (fun a : MulAut G => a x.toMul) (trivial g)

theorem automorphismsEx09AtMostTwoOnlyIdentity {G : Type*} [Group G] [Finite G]
    (small : Nat.card G ≤ 2) (f : MulAut G) : f = 1 := by
  classical
  let P := {x : G // x ≠ 1}
  have one : Nat.card {x : G // x = 1} = 1 := by
    have : Nonempty {x : G // x = 1} := ⟨⟨1, rfl⟩⟩
    have : Subsingleton {x : G // x = 1} := ⟨fun x y => Subtype.ext (x.property.trans y.property.symm)⟩
    exact Nat.card_unique
  have count := Nat.card_congr (Equiv.sumCompl (fun x : G => x = 1))
  rw [Nat.card_sum, one] at count
  have bound : Nat.card P ≤ 1 := by
    change 1 + Nat.card P = Nat.card G at count
    omega
  have sub : Subsingleton P := Finite.card_le_one_iff_subsingleton.mp bound
  apply MulEquiv.ext
  intro x
  by_cases h : x = 1
  · rw [h, map_one]
    rfl
  · have fh : f x ≠ 1 := fun e => h (f.injective (e.trans (map_one f).symm))
    exact congrArg (fun p : P => p.val) (sub.elim (⟨f x, fh⟩ : P) ⟨x, h⟩)

end AutomorphismsExercises07And09
section AutomorphismsExercise08And10Alternative

open Subgroup
open Arche.Lessons.Homomorphisms.FirstIsomorphism

theorem automorphismsEx08CyclicAutForcesAbelian {G : Type*} [Group G] [IsCyclic (MulAut G)] :
    ∀ x y : G, x * y = y * x := by
  have inherited : IsCyclic (innerAutomorphisms G) := inferInstance
  exact groupCommutesIffInnerTrivial.mpr (cyclicInnerTrivialThroughCentre inherited)

private abbrev AutomorphismsExV4 := Multiplicative (ZMod 2 × ZMod 2)
private def automorphismsExV4swapVal (x : AutomorphismsExV4) : AutomorphismsExV4 :=
  Multiplicative.ofAdd (x.toAdd.2, x.toAdd.1)

private def automorphismsExV4shearVal (x : AutomorphismsExV4) : AutomorphismsExV4 :=
  Multiplicative.ofAdd (x.toAdd.1, x.toAdd.1 + x.toAdd.2)

private def automorphismsExV4swap : MulAut AutomorphismsExV4 where
  toFun := automorphismsExV4swapVal
  invFun := automorphismsExV4swapVal
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  map_mul' := (by decide : ∀ a b : AutomorphismsExV4, automorphismsExV4swapVal (a * b) =
    automorphismsExV4swapVal a * automorphismsExV4swapVal b)

private def automorphismsExV4shear : MulAut AutomorphismsExV4 where
  toFun := automorphismsExV4shearVal
  invFun := automorphismsExV4shearVal
  left_inv := (by decide : ∀ a : AutomorphismsExV4,
    automorphismsExV4shearVal (automorphismsExV4shearVal a) = a)
  right_inv := (by decide : ∀ a : AutomorphismsExV4,
    automorphismsExV4shearVal (automorphismsExV4shearVal a) = a)
  map_mul' := (by decide : ∀ a b : AutomorphismsExV4, automorphismsExV4shearVal (a * b) =
    automorphismsExV4shearVal a * automorphismsExV4shearVal b)

theorem automorphismsEx08AbelianKleinCounterexample :
    (∀ x y : AutomorphismsExV4, x * y = y * x) ∧
      (¬ IsMulCommutative (MulAut AutomorphismsExV4)) ∧ ¬ IsCyclic (MulAut AutomorphismsExV4) := by
  have noncomm : ¬ IsMulCommutative (MulAut AutomorphismsExV4) := by
    intro h
    let a : AutomorphismsExV4 := Multiplicative.ofAdd (1, 0)
    have eq := congrArg (fun f : MulAut AutomorphismsExV4 => f a)
      (h.is_comm.comm automorphismsExV4swap automorphismsExV4shear)
    change automorphismsExV4swapVal (automorphismsExV4shearVal a) =
      automorphismsExV4shearVal (automorphismsExV4swapVal a) at eq
    exact (by decide : automorphismsExV4swapVal (automorphismsExV4shearVal a) ≠
      automorphismsExV4shearVal (automorphismsExV4swapVal a)) eq
  exact ⟨mul_comm, noncomm, fun h => noncomm IsCyclic.isMulCommutative⟩

private abbrev AutomorphismsExS3 := Equiv.Perm (Fin 3)

theorem automorphismsEx08CounterexampleViaS3 (e : MulAut AutomorphismsExV4 ≃* AutomorphismsExS3) :
    ¬ IsMulCommutative (MulAut AutomorphismsExV4) := by
  intro comm
  let a : AutomorphismsExS3 := Equiv.swap 0 1
  let b : AutomorphismsExS3 := Equiv.swap 0 2
  have eq := congrArg e (comm.is_comm.comm (e.symm a) (e.symm b))
  simp only [map_mul, MulEquiv.apply_symm_apply] at eq
  exact (by decide : a * b ≠ b * a) eq

theorem automorphismsEx08CommutingD4InnerNoncommutingD4 :
    IsMulCommutative (innerAutomorphisms AutomorphismsExD4) ∧
      ¬ IsMulCommutative AutomorphismsExD4 := by
  have : IsKleinFour (innerAutomorphisms AutomorphismsExD4) := automorphismsEx10D4InnerKlein
  refine ⟨IsKleinFour.isMulCommutative, ?_⟩
  intro comm
  exact (by decide : (DihedralGroup.r 1 : AutomorphismsExD4) * DihedralGroup.sr 0 ≠
    DihedralGroup.sr 0 * DihedralGroup.r 1) (comm.is_comm.comm _ _)

private abbrev AutomorphismsExC2 := Multiplicative (ZMod 2)

private theorem automorphismsEx10S3Centre : center AutomorphismsExS3 = ⊥ := by
  ext x
  rw [Subgroup.mem_center_iff, Subgroup.mem_bot]
  exact (by decide : ∀ x : AutomorphismsExS3, (∀ y : AutomorphismsExS3, y * x = x * y) ↔ x = 1) x

theorem automorphismsEx10S3AndItsProductHaveSameInner :
    Nonempty (innerAutomorphisms AutomorphismsExS3 ≃*
      innerAutomorphisms (AutomorphismsExS3 × AutomorphismsExC2)) ∧
    ¬ Nonempty (AutomorphismsExS3 ≃* (AutomorphismsExS3 × AutomorphismsExC2)) ∧
    Nat.card (innerAutomorphisms AutomorphismsExS3) = 6 := by
  let π := MonoidHom.fst AutomorphismsExS3 AutomorphismsExC2
  have ker : π.ker = center (AutomorphismsExS3 × AutomorphismsExC2) := by
    rw [Subgroup.center_prod, automorphismsEx10S3Centre, Subgroup.center_eq_top]
    ext x
    change x.1 = 1 ↔ x.1 ∈ (⊥ : Subgroup AutomorphismsExS3) ∧ x.2 ∈ (⊤ : Subgroup AutomorphismsExC2)
    simp
  have onto : Function.Surjective π := fun x => ⟨(x, 1), rfl⟩
  let source : innerAutomorphisms AutomorphismsExS3 ≃* AutomorphismsExS3 :=
    (innerIsoByFirstIso _).symm.trans
      ((QuotientGroup.quotientMulEquivOfEq automorphismsEx10S3Centre).trans QuotientGroup.quotientBot)
  let target : innerAutomorphisms (AutomorphismsExS3 × AutomorphismsExC2) ≃* AutomorphismsExS3 :=
    (innerIsoByFirstIso _).symm.trans
      ((QuotientGroup.quotientMulEquivOfEq ker.symm).trans (firstIsoOntoTarget π onto))
  have six : Nat.card AutomorphismsExS3 = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; decide
  refine ⟨⟨source.trans target.symm⟩, ?_, (Nat.card_congr source.toEquiv).trans six⟩
  rintro ⟨e⟩
  have equal := Nat.card_congr e.toEquiv
  rw [Nat.card_prod, six, show Nat.card AutomorphismsExC2 = 2 from Nat.card_zmod 2] at equal
  contradiction

end AutomorphismsExercise08And10Alternative

end

section

open Subgroup

section ExerciseThirteen

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

omit [DecidableEq G] in
private theorem subgroupMoreThanHalfIsWhole (H : Subgroup G)
    (large : Fintype.card G < 2 * Nat.card H) : H = ⊤ := by
  have tower := H.card_mul_index
  rw [Nat.card_eq_fintype_card (α := G)] at tower
  have pos : 0 < H.index := H.index_pos
  have one : H.index = 1 := by
    by_contra notOne
    have two : 2 ≤ H.index := by omega
    have lower := Nat.mul_le_mul_right (Nat.card H) two
    rw [mul_comm H.index] at lower
    omega
  exact Subgroup.index_eq_one.mp one

omit [DecidableEq G] in
private theorem filteredSubgroupCard (H : Subgroup G) [DecidablePred fun y : G => y ∈ H] :
    (Finset.univ.filter fun y : G => y ∈ H).card = Nat.card H := by
  let e : (Finset.univ.filter fun y : G => y ∈ H) ≃ H :=
    { toFun := fun x => ⟨x,(Finset.mem_filter.mp x.property).2⟩
      invFun := fun x => ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,x.property⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe]

private theorem commutesWhenProductAlsoInverted {K : Type*} [Group K] (f : MulAut K) (x y : K)
    (hx : f x = x⁻¹) (hy : f y = y⁻¹) (hxy : f (x*y) = (x*y)⁻¹) : x*y = y*x := by
  have hi : x⁻¹*y⁻¹ = y⁻¹*x⁻¹ := by
    calc
      x⁻¹*y⁻¹ = f x*f y := by rw [hx,hy]
      _ = f (x*y) := (f.map_mul x y).symm
      _ = y⁻¹*x⁻¹ := hxy.trans (mul_inv_rev x y)
  have e := congrArg (fun z : K => z⁻¹) hi
  simpa only [mul_inv_rev,inv_inv] using e.symm

-- x.grp.homs.automorphisms.13
theorem automorphismsExercise13InvertsMoreThanThreeQuarters (f : MulAut G)
    (large : 3 * Fintype.card G < 4 * (Finset.univ.filter fun x => f x = x⁻¹).card) :
    ∀ x y : G, x*y = y*x := by
  classical
  let S := Finset.univ.filter fun x => f x = x⁻¹
  have memS (x : G) : x ∈ S ↔ f x = x⁻¹ := by simp [S]
  have central (x : G) (hx : x ∈ S) : x ∈ center G := by
    let T := S.map (Equiv.mulLeft x⁻¹).toEmbedding
    let H := centralizer ({x} : Set G)
    have inside : S ∩ T ⊆ Finset.univ.filter fun y => y ∈ H := by
      intro y hy
      obtain ⟨hy, hT⟩ := Finset.mem_inter.mp hy
      obtain ⟨z,hz,e⟩ := Finset.mem_map.mp hT
      have same : x*y = z := by
        change x⁻¹*z = y at e
        rw [← e,mul_inv_cancel_left]
      have hxy : f (x*y) = (x*y)⁻¹ := by rw [same]; exact (memS z).mp hz
      have comm := commutesWhenProductAlsoInverted f x y ((memS x).mp hx) ((memS y).mp hy) hxy
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Subgroup.mem_centralizer_iff.mpr fun w hw => by
        rw [Set.mem_singleton_iff.mp hw]; exact comm⟩
    have c := Finset.card_union_add_card_inter S T
    have hT : T.card = S.card := Finset.card_map _
    have unionBound : (S ∪ T).card ≤ Fintype.card G := Finset.card_le_univ _
    have half : Fintype.card G < 2 * Nat.card H := by
      have bound := Finset.card_le_card inside
      rw [filteredSubgroupCard H] at bound
      change 3 * Fintype.card G < 4 * S.card at large
      omega
    rw [Subgroup.mem_center_iff]
    intro y
    have top := subgroupMoreThanHalfIsWhole H half
    have inH : y ∈ H := top.symm ▸ Subgroup.mem_top y
    exact (Subgroup.mem_centralizer_iff.mp inH x (Set.mem_singleton x)).symm
  have inside : S ⊆ Finset.univ.filter fun x => x ∈ center G :=
    fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _,central x hx⟩
  have bound := Finset.card_le_card inside
  rw [filteredSubgroupCard (center G)] at bound
  change 3 * Fintype.card G < 4 * S.card at large
  have top := subgroupMoreThanHalfIsWhole (center G) (by omega)
  intro x y
  exact Subgroup.mem_center_iff.mp (top.symm ▸ Subgroup.mem_top y) x

open DihedralGroup

theorem automorphismsExercise13SharpInDihedralFour :
    (Finset.univ.filter fun x : DihedralGroup 4 => (1 : MulAut (DihedralGroup 4)) x = x⁻¹).card = 6 ∧
    (r (1 : ZMod 4) : DihedralGroup 4)*sr 0 ≠ sr 0*r 1 := by
  change (Finset.univ.filter fun x : DihedralGroup 4 => x = x⁻¹).card = 6 ∧ _
  decide

end ExerciseThirteen

section ExerciseFifteen

variable {G : Type*} [Group G]

-- x.grp.homs.automorphisms.15(a)
theorem automorphismsExercise15Squaring [Finite G] :
    (∃ f : MulAut G, ∀ x, f x = x^2) ↔ ((∀ x y : G, x*y = y*x) ∧ Odd (Nat.card G)) := by
  constructor
  · rintro ⟨f,formula⟩
    have comm := squaringMultiplicativeIffCommutes.mp fun x y => by
      rw [← formula (x*y),map_mul,formula x,formula y]
    refine ⟨comm,?_⟩
    by_contra notOdd
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have d : 2 ∣ Nat.card G := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp notOdd)
    obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' 2 d
    have same : f x = f 1 := by rw [formula,← hx,pow_orderOf_eq_one,map_one]
    rw [f.injective same,orderOf_one] at hx
    contradiction
  · rintro ⟨comm,odd⟩
    let sq : G →* G :=
      { toFun := fun x => x^2
        map_one' := one_pow _
        map_mul' := squaringMultiplicativeIffCommutes.mpr comm }
    have triv : sq.ker = ⊥ := by
      apply bot_unique
      intro x hx
      have twice : orderOf x ∣ 2 := orderOf_dvd_iff_pow_eq_one.mpr hx
      have cases := (Nat.dvd_prime Nat.prime_two).mp twice
      rcases cases with one|two
      · exact Subgroup.mem_bot.mpr (orderOf_eq_one_iff.mp one)
      · have d : 2 ∣ Nat.card G := two ▸ orderOf_dvd_natCard x
        exact (Nat.not_even_iff_odd.mpr odd (even_iff_two_dvd.mpr d)).elim
    have inj := (MonoidHom.ker_eq_bot_iff sq).mp triv
    let := Fintype.ofFinite G
    exact ⟨MulEquiv.ofBijective sq ⟨inj,Finite.injective_iff_surjective.mp inj⟩,fun _ => rfl⟩

@[ext]
private structure AutoHeisenberg where
  a : ZMod 3
  b : ZMod 3
  c : ZMod 3

private def heisenbergMul (x y : AutoHeisenberg) : AutoHeisenberg :=
  ⟨x.a+y.a,x.b+y.b,x.c+y.c+x.a*y.b⟩

private instance : Group AutoHeisenberg where
  mul := heisenbergMul
  one := ⟨0,0,0⟩
  inv := fun x => ⟨-x.a,-x.b,-x.c+x.a*x.b⟩
  mul_assoc x y z := by
    change heisenbergMul (heisenbergMul x y) z = heisenbergMul x (heisenbergMul y z)
    apply AutoHeisenberg.ext <;> simp only [heisenbergMul] <;> ring
  one_mul x := by
    change heisenbergMul ⟨0,0,0⟩ x = x
    apply AutoHeisenberg.ext <;> simp only [heisenbergMul] <;> ring
  mul_one x := by
    change heisenbergMul x ⟨0,0,0⟩ = x
    apply AutoHeisenberg.ext <;> simp only [heisenbergMul] <;> ring
  inv_mul_cancel x := by
    change heisenbergMul ⟨-x.a,-x.b,-x.c+x.a*x.b⟩ x = ⟨0,0,0⟩
    apply AutoHeisenberg.ext <;> simp only [heisenbergMul] <;> ring

private theorem heisenbergCubing (x : AutoHeisenberg) : x^3 = 1 := by
  rw [pow_succ,pow_two]
  have three : (3 : ZMod 3) = 0 := by decide
  apply AutoHeisenberg.ext
  · change x.a+x.a+x.a = 0
    calc _ = 3*x.a := by ring
         _ = 0 := by rw [three,zero_mul]
  · change x.b+x.b+x.b = 0
    calc _ = 3*x.b := by ring
         _ = 0 := by rw [three,zero_mul]
  · change x.c+x.c+x.a*x.b+x.c+(x.a+x.a)*x.b = 0
    calc _ = 3*x.c+3*(x.a*x.b) := by ring
         _ = 0 := by rw [three,zero_mul,zero_mul,zero_add]

theorem automorphismsExercise15CubingWitness :
    (∃ f : AutoHeisenberg →* AutoHeisenberg, ∀ x, f x = x^3) ∧
    (⟨1,0,0⟩ : AutoHeisenberg)*⟨0,1,0⟩ ≠ (⟨0,1,0⟩ : AutoHeisenberg)*⟨1,0,0⟩ := by
  constructor
  · exact ⟨1,fun x => (heisenbergCubing x).symm⟩
  · intro h
    have impossible := congrArg AutoHeisenberg.c h
    exact (by decide : (1 : ZMod 3) ≠ 0) impossible

theorem automorphismsExercise15InversionInnerInAbelian (comm : ∀ x y : G, x*y = y*x) :
    inversionAutomorphism comm ∈ innerAutomorphisms G ↔ ∀ x : G, x^2 = 1 := by
  rw [groupCommutesIffInnerTrivial.mp comm,Subgroup.mem_bot]
  constructor
  · intro h x
    have e : x⁻¹ = x := congrArg (fun f : MulAut G => f x) h
    calc x^2 = x*x := pow_two x
         _ = x⁻¹*x := congrArg (· * x) e.symm
         _ = 1 := inv_mul_cancel x
  · intro h
    apply MulEquiv.ext
    intro x
    change x⁻¹ = x
    exact mul_eq_one_iff_inv_eq.mp (by simpa only [pow_two] using h x)

theorem automorphismsExercise15CyclicTwoWitness :
    inversionAutomorphism (G := Multiplicative (ZMod 2)) mul_comm ∈
      innerAutomorphisms (Multiplicative (ZMod 2)) := by
  apply (automorphismsExercise15InversionInnerInAbelian _).mpr
  decide

end ExerciseFifteen

end

section

section ExerciseFourteen

private abbrev SignedCyclic (n : ℕ) := Multiplicative (ZMod n)
private def signedCyclicGenerator (n : ℕ) : SignedCyclic n := Multiplicative.ofAdd 1

private theorem signedCyclicMapsDetermined (n : ℕ) (f g : MulAut (SignedCyclic n))
    (h : f (signedCyclicGenerator n) = g (signedCyclicGenerator n)) : f = g := by
  apply MulEquiv.ext
  intro x
  obtain ⟨z,hz⟩ := ZMod.intCast_surjective x.toAdd
  have rep : signedCyclicGenerator n ^ z = x := by
    apply Multiplicative.toAdd.injective
    change z • (1 : ZMod n) = x.toAdd
    simpa only [zsmul_eq_mul,mul_one] using hz
  rw [← rep,map_zpow,map_zpow,h]

private theorem signedCyclicImages (n : ℕ) [NeZero n]
    (only : ∀ a : ZMod n, n / n.gcd a.val = n → a = 1 ∨ a = -1) (f : MulAut (SignedCyclic n)) :
    f (signedCyclicGenerator n) = signedCyclicGenerator n ∨
      f (signedCyclicGenerator n) = (signedCyclicGenerator n)⁻¹ := by
  let a := (f (signedCyclicGenerator n)).toAdd
  have same : addOrderOf a = n := (f.orderOf_eq (signedCyclicGenerator n)).trans (ZMod.addOrderOf_one n)
  have size := ZMod.addOrderOf_coe a.val (NeZero.ne n)
  rw [ZMod.natCast_zmod_val] at size
  exact only a (size.symm.trans same)

private noncomputable def signedCyclicTwoAutomorphisms (n : ℕ) [NeZero n]
    (only : ∀ a : ZMod n, n / n.gcd a.val = n → a = 1 ∨ a = -1)
    (diff : (1 : ZMod n) ≠ -1) : Bool ≃ MulAut (SignedCyclic n) := by
  let inv : MulAut (SignedCyclic n) := inversionAutomorphism mul_comm
  let signs (b : Bool) : MulAut (SignedCyclic n) := if b then inv else 1
  apply Equiv.ofBijective signs
  constructor
  · intro a b eq
    cases a <;> cases b <;> try rfl
    · exact (diff (congrArg (fun f : MulAut (SignedCyclic n) => (f (signedCyclicGenerator n)).toAdd) eq)).elim
    · exact (diff (congrArg (fun f : MulAut (SignedCyclic n) => (f (signedCyclicGenerator n)).toAdd) eq.symm)).elim
  · intro f
    rcases signedCyclicImages n only f with h|h
    · exact ⟨false,signedCyclicMapsDetermined n 1 f h.symm⟩
    · exact ⟨true,signedCyclicMapsDetermined n inv f h.symm⟩

private theorem signedCyclicCounts :
    Nat.card (MulAut (SignedCyclic 2)) = 1 ∧ Nat.card (MulAut (SignedCyclic 3)) = 2 ∧
    Nat.card (MulAut (SignedCyclic 4)) = 2 ∧ Nat.card (MulAut (SignedCyclic 6)) = 2 := by
  have c2 : Subsingleton (MulAut (SignedCyclic 2)) := by
    constructor
    intro f g
    have fixes (h : MulAut (SignedCyclic 2)) : h (signedCyclicGenerator 2) = signedCyclicGenerator 2 := by
      rcases signedCyclicImages 2 (by decide) h with eq|eq
      · exact eq
      · exact eq.trans (by decide)
    exact signedCyclicMapsDetermined 2 f g ((fixes f).trans (fixes g).symm)
  have boolCard : Nat.card Bool = 2 := by rw [Nat.card_eq_fintype_card]; decide
  exact ⟨Nat.card_eq_one_iff_unique.mpr ⟨c2,⟨1⟩⟩,
    (Nat.card_congr (signedCyclicTwoAutomorphisms 3 (by decide) (by decide))).symm.trans boolCard,
    (Nat.card_congr (signedCyclicTwoAutomorphisms 4 (by decide) (by decide))).symm.trans boolCard,
    (Nat.card_congr (signedCyclicTwoAutomorphisms 6 (by decide) (by decide))).symm.trans boolCard⟩

private def autCyclicCRT : SignedCyclic 6 ≃* (SignedCyclic 2 × SignedCyclic 3) :=
  ((ZMod.chineseRemainder (m := 2) (n := 3) (by decide)).toAddEquiv.toMultiplicative).trans
    (MulEquiv.prodMultiplicative (ZMod 2) (ZMod 3))

theorem automorphismsExercise14ProductGenerator :
    autCyclicCRT (signedCyclicGenerator 6) = (signedCyclicGenerator 2,signedCyclicGenerator 3) ∧
    orderOf (signedCyclicGenerator 2,signedCyclicGenerator 3) = 6 := by
  have image : autCyclicCRT (signedCyclicGenerator 6) =
      (signedCyclicGenerator 2,signedCyclicGenerator 3) := by decide
  refine ⟨image,?_⟩
  rw [Prod.orderOf_mk]
  change (addOrderOf (1 : ZMod 2)).lcm (addOrderOf (1 : ZMod 3)) = 6
  rw [ZMod.addOrderOf_one,ZMod.addOrderOf_one]
  decide

theorem automorphismsExercise14ProductOfCoprimeSizes :
    Nat.card (MulAut (SignedCyclic 2 × SignedCyclic 3)) = 2 ∧
    Nat.card (MulAut (SignedCyclic 2 × SignedCyclic 3)) =
      Nat.card (MulAut (SignedCyclic 2)) * Nat.card (MulAut (SignedCyclic 3)) := by
  have count : Nat.card (MulAut (SignedCyclic 2 × SignedCyclic 3)) = 2 :=
    (Nat.card_congr (transportAutomorphisms autCyclicCRT).symm.toEquiv).trans signedCyclicCounts.2.2.2
  exact ⟨count,by rw [count,signedCyclicCounts.1,signedCyclicCounts.2.1,one_mul]⟩

theorem automorphismsExercise14SameFactors (kleinCount : Nat.card (MulAut (SignedCyclic 2 × SignedCyclic 2)) = 6) :
    Nat.card (MulAut (SignedCyclic 2 × SignedCyclic 2)) ≠
      Nat.card (MulAut (SignedCyclic 2)) * Nat.card (MulAut (SignedCyclic 2)) := by
  rw [kleinCount,signedCyclicCounts.1]
  decide

end ExerciseFourteen

end

section

section LinkedExercises

theorem automorphismsExercise02AtLeastFourIncludingInfinite {G : Type*} [Group G]
    (noncomm : ¬ ∀ x y : G, x*y = y*x) : Nonempty (Fin 4 ↪ innerAutomorphisms G) := by
  by_cases finite : Finite (innerAutomorphisms G)
  · let := finite
    let := Fintype.ofFinite (innerAutomorphisms G)
    have bound := automorphismsExercise02AtLeastFour noncomm
    rw [Nat.card_eq_fintype_card] at bound
    exact ⟨(Fin.castLEEmb bound).trans (Fintype.equivFin _).symm.toEmbedding⟩
  · let : Infinite (innerAutomorphisms G) := not_finite_iff_infinite.mp finite
    exact ⟨Fin.valEmbedding.trans (Infinite.natEmbedding (innerAutomorphisms G))⟩

theorem automorphismsExercise02ExactTranspositionStabilizer (f : MulAut AutomorphismsS3) :
    f automorphismsS3t12 = automorphismsS3t12 ↔ f = 1 ∨ f = conjugationAutomorphism automorphismsS3t12 := by
  obtain ⟨g,rfl⟩ := automorphismsS3AllConjugations.surjective f
  change conjugationAutomorphism g autS3Swap = autS3Swap ↔
    conjugationAutomorphism g = 1 ∨ conjugationAutomorphism g = conjugationAutomorphism autS3Swap
  rw [automorphismsExercise02WhichConjugationsFixTransposition]
  constructor
  · rintro (rfl|rfl)
    · exact Or.inl ((conjugationHom AutomorphismsS3).map_one)
    · exact Or.inr rfl
  · have inj : Function.Injective (conjugationHom AutomorphismsS3) :=
      automorphismsS3AllConjugations.injective
    rintro (isOne|eq)
    · exact Or.inl (inj (isOne.trans (conjugationHom AutomorphismsS3).map_one.symm))
    · exact Or.inr (inj eq)

theorem automorphismsExercise06DihedralOuterHasNoOrderThree :
    Nat.card (outerAutomorphisms (DihedralGroup 4)) = 2 ∧
    ¬ ∃ x : outerAutomorphisms (DihedralGroup 4), orderOf x = 3 :=
  automorphismsEx06D4OuterOrderFromAutomorphismOrder automorphismsD4GroupOrders.1

theorem automorphismsExercise08KleinByS3 :
    ¬ IsMulCommutative (MulAut AutomorphismsV4) :=
  automorphismsEx08CounterexampleViaS3 automorphismsV4ByTable

theorem automorphismsExercise14EqualCyclicFactors :
    Nat.card (MulAut (SignedCyclic 2 × SignedCyclic 2)) = 6 ∧
    Nat.card (MulAut (SignedCyclic 2 × SignedCyclic 2)) ≠
      Nat.card (MulAut (SignedCyclic 2)) * Nat.card (MulAut (SignedCyclic 2)) := by
  let transport := transportAutomorphisms (MulEquiv.prodMultiplicative (ZMod 2) (ZMod 2))
  have count : Nat.card (MulAut (SignedCyclic 2 × SignedCyclic 2)) = 6 :=
    (Nat.card_congr transport.symm.toEquiv).trans automorphismsV4TableAndOrders.2.2.2.1
  exact ⟨count,automorphismsExercise14SameFactors count⟩

end LinkedExercises

end

section

section AutomorphismsExercise11

open Subgroup
open Arche.Lessons.Homomorphisms.FirstIsomorphism

private abbrev AuEx11Q := QuaternionGroup 2
private def auEx11m : AuEx11Q := QuaternionGroup.a 2
private def auEx11i : AuEx11Q := QuaternionGroup.a 1
private def auEx11j : AuEx11Q := QuaternionGroup.xa 0
private def auEx11k : AuEx11Q := auEx11i * auEx11j
private def auEx11Good (x : AuEx11Q) : Prop := x ^ 2 = auEx11m

private instance (x : AuEx11Q) : Decidable (auEx11Good x) := inferInstanceAs (Decidable (x ^ 2 = auEx11m))

private def auEx11Compatible (x y : AuEx11Q) : Prop :=
  auEx11Good y ∧ y ≠ x ∧ y ≠ auEx11m * x

private instance (x y : AuEx11Q) : Decidable (auEx11Compatible x y) := by
  unfold auEx11Compatible
  infer_instance

private theorem auEx11GoodIffOrderFour (x : AuEx11Q) : auEx11Good x ↔ orderOf x = 4 := by
  constructor
  · intro hx
    change x ^ 2 = auEx11m at hx
    have fourth : x ^ 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, hx]; decide
    have dvd := orderOf_dvd_of_pow_eq_one fourth
    have not2 : ¬ orderOf x ∣ 2 := fun hd =>
      (by decide : auEx11m ≠ 1) (hx.symm.trans (orderOf_dvd_iff_pow_eq_one.mp hd))
    have options : ∀ i : Fin 5, i.val ∣ 4 → ¬ i.val ∣ 2 → i.val = 4 := by decide
    exact options ⟨orderOf x, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) dvd)⟩ dvd not2
  · intro order
    have nontrivialSquare : x ^ 2 ≠ 1 := by
      intro hx
      have dvd := orderOf_dvd_of_pow_eq_one hx
      rw [order] at dvd
      exact (by decide : ¬ (4 : ℕ) ∣ 2) dvd
    exact (by decide : ∀ a : AuEx11Q, a ^ 2 ≠ 1 → auEx11Good a) x nontrivialSquare

private theorem auEx11InvOfGood (x : AuEx11Q) (hx : auEx11Good x) : x⁻¹ = auEx11m * x :=
  (by decide : ∀ a : AuEx11Q, auEx11Good a → a⁻¹ = auEx11m * a) x hx

private theorem auEx11PreservesGood (f : MulAut AuEx11Q) (x : AuEx11Q) :
    auEx11Good (f x) ↔ auEx11Good x := by
  rw [auEx11GoodIffOrderFour, auEx11GoodIffOrderFour, MulEquiv.orderOf_eq]

private theorem auEx11FixesMinus (f : MulAut AuEx11Q) : f auEx11m = auEx11m := by
  have good := (auEx11PreservesGood f auEx11i).mpr (by decide)
  change f auEx11i ^ 2 = auEx11m at good
  rw [← map_pow, show auEx11i ^ 2 = auEx11m by decide] at good
  exact good

private def auEx11Signed (neg : Bool) (x : AuEx11Q) : AuEx11Q :=
  if neg then auEx11m * x else x

private def auEx11Basis (n : Fin 4) : AuEx11Q := ![1, auEx11i, auEx11j, auEx11k] n

private def auEx11BasisProduct (a b : Fin 4) : Bool × Fin 4 :=
  (![
    ![(false, 0), (false, 1), (false, 2), (false, 3)],
    ![(false, 1), (true, 0), (false, 3), (true, 2)],
    ![(false, 2), (true, 3), (true, 0), (false, 1)],
    ![(false, 3), (false, 2), (true, 1), (true, 0)] ] :
      Fin 4 → Fin 4 → Bool × Fin 4) a b

private theorem auEx11AllSigned : ∀ x : AuEx11Q,
    ∃ a : Fin 4, ∃ b : Bool, auEx11Signed b (auEx11Basis a) = x := by decide

private theorem auEx11MapSigns (f : MulAut AuEx11Q) (b : Bool) (x : AuEx11Q) :
    f (auEx11Signed b x) = auEx11Signed b (f x) := by
  cases b
  · rfl
  · change f (auEx11m * x) = auEx11m * f x
    rw [map_mul, auEx11FixesMinus]

private theorem auEx11DeterminedByIAndJ (f g : MulAut AuEx11Q)
    (hi : f auEx11i = g auEx11i) (hj : f auEx11j = g auEx11j) : f = g := by
  have hb (a : Fin 4) : f (auEx11Basis a) = g (auEx11Basis a) := by
    fin_cases a
    · exact (map_one f).trans (map_one g).symm
    · exact hi
    · exact hj
    · change f (auEx11i * auEx11j) = g (auEx11i * auEx11j)
      rw [map_mul, map_mul, hi, hj]
  ext x
  obtain ⟨a, b, rfl⟩ := auEx11AllSigned x
  rw [auEx11MapSigns, auEx11MapSigns, hb]

private theorem auEx11Allowed (f : MulAut AuEx11Q) :
    auEx11Good (f auEx11i) ∧ auEx11Compatible (f auEx11i) (f auEx11j) := by
  have gi := (auEx11PreservesGood f auEx11i).mpr (by decide)
  have gj := (auEx11PreservesGood f auEx11j).mpr (by decide)
  refine ⟨gi, gj, fun e => (by decide : auEx11j ≠ auEx11i) (f.injective e), ?_⟩
  intro eq
  have hx : f auEx11j = f auEx11i⁻¹ := by
    rw [map_inv, auEx11InvOfGood _ gi]
    exact eq
  exact (by decide : auEx11j ≠ auEx11i⁻¹) (f.injective hx)

private def auEx11ImageBasis (x y : AuEx11Q) (i : Fin 4) : AuEx11Q := ![1, x, y, x * y] i

private def auEx11Extension (x y q : AuEx11Q) : AuEx11Q :=
  if q = 1 then 1
  else if q = auEx11m then auEx11m
  else if q = auEx11i then x
  else if q = auEx11m * auEx11i then auEx11m * x
  else if q = auEx11j then y
  else if q = auEx11m * auEx11j then auEx11m * y
  else if q = auEx11k then x * y
  else auEx11m * (x * y)

private theorem auEx11ExtensionSignRule :
    ∀ x y : AuEx11Q, ∀ a : Fin 4, ∀ b : Bool,
      auEx11Extension x y (auEx11Signed b (auEx11Basis a)) =
        auEx11Signed b (auEx11ImageBasis x y a) := by decide

private theorem auEx11SignedProduct :
    ∀ x y : AuEx11Q, ∀ b c : Bool, auEx11Signed b x * auEx11Signed c y =
      auEx11Signed (b != c) (x * y) := by decide

/-- The order-four images of i and j give the six signed products in the same cyclic order. -/
theorem automorphismsEx11ImageMultiplication (x y : AuEx11Q)
    (gx : auEx11Good x) (gy : auEx11Compatible x y) :
    let z := x * y
    y * x = auEx11m * z ∧ x ^ 2 = auEx11m ∧ y ^ 2 = auEx11m ∧ z ^ 2 = auEx11m ∧
    y * z = x ∧ z * x = y ∧ z * y = auEx11m * x ∧ x * z = auEx11m * y := by
  dsimp only
  let z := x * y
  have anticomm := (by decide : ∀ x y : AuEx11Q, auEx11Good x → auEx11Compatible x y →
      y * x = auEx11m * (x * y)) x y gx gy
  have squareX : x * x = auEx11m := (pow_two x).symm.trans gx
  have squareY : y * y = auEx11m := (pow_two y).symm.trans gy.1
  have central : ∀ x : AuEx11Q, x * auEx11m = auEx11m * x := by decide
  have mm : auEx11m * auEx11m = 1 := by decide
  have sq : z ^ 2 = auEx11m := by
    calc
      z ^ 2 = x * (y * x) * y := by dsimp [z]; rw [pow_two]; group
      _ = x * (auEx11m * (x * y)) * y := by rw [anticomm]
      _ = (x * auEx11m) * x * (y * y) := by group
      _ = auEx11m * ((x * x) * (y * y)) := by rw [central x]; group
      _ = auEx11m := by rw [squareX, squareY, mm, mul_one]
  have yz : y * z = x := by
    calc
      y * z = (y * x) * y := (mul_assoc _ _ _).symm
      _ = (auEx11m * (x * y)) * y := by rw [anticomm]
      _ = auEx11m * (x * (y * y)) := by group
      _ = x := by rw [squareY, central x, ← mul_assoc, mm, one_mul]
  have zx : z * x = y := by
    calc
      z * x = x * (y * x) := mul_assoc _ _ _
      _ = x * (auEx11m * (x * y)) := by rw [anticomm]
      _ = auEx11m * ((x * x) * y) := by rw [← mul_assoc, central x]; group
      _ = y := by rw [squareX, ← mul_assoc, mm, one_mul]
  have zy : z * y = auEx11m * x := by
    change (x * y) * y = _
    rw [mul_assoc, squareY, central]
  have xz : x * z = auEx11m * y := by
    change x * (x * y) = _
    rw [← mul_assoc, squareX]
  exact ⟨anticomm, gx, gy.1, sq, yz, zx, zy, xz⟩

private theorem auEx11ImageTable (x y : AuEx11Q) (hx : auEx11Good x) (hy : auEx11Compatible x y)
    (i j : Fin 4) :
    auEx11ImageBasis x y i * auEx11ImageBasis x y j =
      auEx11Signed (auEx11BasisProduct i j).1 (auEx11ImageBasis x y (auEx11BasisProduct i j).2) := by
  obtain ⟨yx, xx, yy, zz, yz, zx, zy, xz⟩ := automorphismsEx11ImageMultiplication x y hx hy
  fin_cases i <;> fin_cases j
  · exact one_mul (1 : AuEx11Q)
  · exact one_mul x
  · exact one_mul y
  · exact one_mul (x * y)
  · exact mul_one x
  · exact (pow_two x).symm.trans xx
  · rfl
  · exact xz
  · exact mul_one y
  · exact yx
  · exact (pow_two y).symm.trans yy
  · exact yz
  · exact mul_one (x * y)
  · exact zx
  · exact zy
  · exact (pow_two (x * y)).symm.trans zz

private theorem auEx11ExtensionMul (x y : AuEx11Q) (hx : auEx11Good x) (hy : auEx11Compatible x y)
    (p q : AuEx11Q) :
    auEx11Extension x y (p * q) = auEx11Extension x y p * auEx11Extension x y q := by
  obtain ⟨i, b, rfl⟩ := auEx11AllSigned p
  obtain ⟨j, c, rfl⟩ := auEx11AllSigned q
  rw [auEx11SignedProduct, auEx11ExtensionSignRule, auEx11ExtensionSignRule, auEx11SignedProduct]
  have source : auEx11Basis i * auEx11Basis j =
      auEx11Signed (auEx11BasisProduct i j).1 (auEx11Basis (auEx11BasisProduct i j).2) :=
    (by decide : ∀ i j : Fin 4, auEx11Basis i * auEx11Basis j =
      auEx11Signed (auEx11BasisProduct i j).1 (auEx11Basis (auEx11BasisProduct i j).2)) i j
  have nested : ∀ b c : Bool, ∀ x : AuEx11Q, auEx11Signed b (auEx11Signed c x) =
      auEx11Signed (b != c) x := by decide
  rw [source, nested, auEx11ExtensionSignRule, auEx11ImageTable x y hx hy, nested]

set_option maxHeartbeats 1500000 in
private theorem auEx11ExtensionBijective (x y : AuEx11Q) (hx : auEx11Good x) (hy : auEx11Compatible x y) :
    Function.Bijective (auEx11Extension x y) := by
  have injective : ∀ x y : AuEx11Q, auEx11Good x → auEx11Compatible x y →
      ∀ p q : AuEx11Q, auEx11Extension x y p = auEx11Extension x y q → p = q := by decide
  have onto : ∀ x y : AuEx11Q, auEx11Good x → auEx11Compatible x y →
      ∀ q : AuEx11Q, ∃ p : AuEx11Q, auEx11Extension x y p = q := by decide
  exact ⟨fun p q => injective x y hx hy p q, onto x y hx hy⟩

private noncomputable def auEx11AutFromPair (x y : AuEx11Q) (hx : auEx11Good x) (hy : auEx11Compatible x y) :
    MulAut AuEx11Q :=
  let f : AuEx11Q →* AuEx11Q :=
    { toFun := auEx11Extension x y
      map_one' := rfl
      map_mul' := auEx11ExtensionMul x y hx hy }
  MulEquiv.ofBijective f (auEx11ExtensionBijective x y hx hy)

private def auEx11FirstSet : Finset AuEx11Q := Finset.univ.filter auEx11Good
private def auEx11SecondSet (x : AuEx11Q) : Finset AuEx11Q := Finset.univ.filter (auEx11Compatible x)
private abbrev AuEx11First := {x : AuEx11Q // auEx11Good x}
private abbrev AuEx11Second (x : AuEx11First) := {y : AuEx11Q // auEx11Compatible x.val y}

private def auEx11Choices (x : AuEx11First) : AuEx11Second x ≃ (auEx11SecondSet x.val : Type) where
  toFun y := ⟨y.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.property⟩⟩
  invFun y := ⟨y.val, (Finset.mem_filter.mp y.property).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable def auEx11EvaluationEquiv : MulAut AuEx11Q ≃ (Σ x : AuEx11First, AuEx11Second x) := by
  let evaluate : MulAut AuEx11Q → Σ x : AuEx11First, AuEx11Second x := fun f =>
    ⟨⟨f auEx11i, (auEx11Allowed f).1⟩, ⟨f auEx11j, (auEx11Allowed f).2⟩⟩
  refine Equiv.ofBijective evaluate ⟨?_, ?_⟩
  · intro f g same
    have i := congrArg (fun p : Σ x : AuEx11First, AuEx11Second x => p.1.val) same
    have j := congrArg (fun p : Σ x : AuEx11First, AuEx11Second x => p.2.val) same
    exact auEx11DeterminedByIAndJ f g i j
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    refine ⟨auEx11AutFromPair x y hx hy, ?_⟩
    rfl

theorem automorphismsEx11QuaternionAutOrder : Nat.card (MulAut AuEx11Q) = 24 := by
  rw [Nat.card_congr auEx11EvaluationEquiv, Nat.card_sigma]
  have second (x : AuEx11First) : Nat.card (AuEx11Second x) = 4 :=
    (Nat.card_congr (auEx11Choices x)).trans ((Nat.card_eq_finsetCard (auEx11SecondSet x.val)).trans
      ((by decide : ∀ x : AuEx11Q, auEx11Good x → (auEx11SecondSet x).card = 4) x.val x.property))
  simp_rw [second, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have first : Fintype.card AuEx11First = 6 := by decide
  rw [first]
  decide

private def auEx11Axis (i : Fin 3) : AuEx11Q := ![auEx11i, auEx11j, auEx11k] i

private def auEx11Label (x : AuEx11Q) : Fin 3 :=
  if x = auEx11i ∨ x = auEx11m * auEx11i then 0
  else if x = auEx11j ∨ x = auEx11m * auEx11j then 1
  else 2

private theorem auEx11OnAxis (i : Fin 3) : auEx11Label (auEx11Axis i) = i :=
  (by decide : ∀ i : Fin 3, auEx11Label (auEx11Axis i) = i) i

private theorem auEx11AxisGood (i : Fin 3) : auEx11Good (auEx11Axis i) :=
  (by decide : ∀ i : Fin 3, auEx11Good (auEx11Axis i)) i

private theorem auEx11AxisSigns (x : AuEx11Q) (good : auEx11Good x) :
    x = auEx11Axis (auEx11Label x) ∨ x = auEx11m * auEx11Axis (auEx11Label x) :=
  (by decide : ∀ x : AuEx11Q, auEx11Good x →
    x = auEx11Axis (auEx11Label x) ∨ x = auEx11m * auEx11Axis (auEx11Label x)) x good

private theorem auEx11LabelNeg (x : AuEx11Q) (good : auEx11Good x) :
    auEx11Label (auEx11m * x) = auEx11Label x :=
  (by decide : ∀ x : AuEx11Q, auEx11Good x → auEx11Label (auEx11m * x) = auEx11Label x) x good

private theorem auEx11CompareAfterMap (f : MulAut AuEx11Q) (x : AuEx11Q) (good : auEx11Good x) :
    auEx11Label (f x) = auEx11Label (f (auEx11Axis (auEx11Label x))) := by
  rcases auEx11AxisSigns x good with positive | negative
  · exact congrArg (fun y => auEx11Label (f y)) positive
  · conv_lhs => rw [negative, map_mul, auEx11FixesMinus]
    exact auEx11LabelNeg _ ((auEx11PreservesGood f _).mpr (auEx11AxisGood _))

private def auEx11PermuteAxes (f : MulAut AuEx11Q) : Equiv.Perm (Fin 3) where
  toFun i := auEx11Label (f (auEx11Axis i))
  invFun i := auEx11Label (f.symm (auEx11Axis i))
  left_inv i := by
    change auEx11Label (f.symm (auEx11Axis (auEx11Label (f (auEx11Axis i))))) = i
    rw [← auEx11CompareAfterMap f.symm _ ((auEx11PreservesGood f _).mpr (auEx11AxisGood i)),
      MulEquiv.symm_apply_apply, auEx11OnAxis]
  right_inv i := by
    change auEx11Label (f (auEx11Axis (auEx11Label (f.symm (auEx11Axis i))))) = i
    rw [← auEx11CompareAfterMap f _ ((auEx11PreservesGood f.symm _).mpr (auEx11AxisGood i)),
      MulEquiv.apply_symm_apply, auEx11OnAxis]

def automorphismsEx11ActionOnAxes : MulAut AuEx11Q →* Equiv.Perm (Fin 3) where
  toFun := auEx11PermuteAxes
  map_one' := Equiv.ext auEx11OnAxis
  map_mul' f g := Equiv.ext fun i =>
    auEx11CompareAfterMap f _ ((auEx11PreservesGood g _).mpr (auEx11AxisGood i))

theorem automorphismsEx11ActionOnCyclicSubgroups (f : MulAut AuEx11Q) (i : Fin 3) :
    (zpowers (auEx11Axis i)).map f.toMonoidHom =
      zpowers (auEx11Axis (automorphismsEx11ActionOnAxes f i)) := by
  rw [MonoidHom.map_zpowers]
  change zpowers (f (auEx11Axis i)) = zpowers (auEx11Axis (auEx11Label (f (auEx11Axis i))))
  rcases auEx11AxisSigns (f (auEx11Axis i)) ((auEx11PreservesGood f _).mpr (auEx11AxisGood i))
    with h | h
  · exact congrArg zpowers h
  · conv_lhs => rw [h, ← auEx11InvOfGood _ (auEx11AxisGood _), zpowers_inv]

private theorem auEx11KernelAxes (f : MulAut AuEx11Q) :
    f ∈ automorphismsEx11ActionOnAxes.ker ↔
      (f auEx11i = auEx11i ∨ f auEx11i = auEx11m * auEx11i) ∧
        (f auEx11j = auEx11j ∨ f auEx11j = auEx11m * auEx11j) := by
  have iTest : ∀ x : AuEx11Q, auEx11Good x → (auEx11Label x = 0 ↔
      x = auEx11i ∨ x = auEx11m * auEx11i) := by decide
  have jTest : ∀ x : AuEx11Q, auEx11Good x → (auEx11Label x = 1 ↔
      x = auEx11j ∨ x = auEx11m * auEx11j) := by decide
  have ig := (auEx11Allowed f).1
  have jg := (auEx11Allowed f).2.1
  constructor
  · intro h
    change automorphismsEx11ActionOnAxes f = 1 at h
    exact ⟨(iTest _ ig).mp (congrArg (fun p : Equiv.Perm (Fin 3) => p 0) h),
      (jTest _ jg).mp (congrArg (fun p : Equiv.Perm (Fin 3) => p 1) h)⟩
  · rintro ⟨i, j⟩
    change automorphismsEx11ActionOnAxes f = 1
    have fixes : ∀ p : Equiv.Perm (Fin 3), p 0 = 0 → p 1 = 1 → p = 1 := by decide
    exact fixes _ ((iTest _ ig).mpr i) ((jTest _ jg).mpr j)

private theorem auEx11SignedChoiceCompatible (b c : Bool) :
    auEx11Compatible (auEx11Signed b auEx11i) (auEx11Signed c auEx11j) :=
  (by decide : ∀ b c : Bool, auEx11Compatible (auEx11Signed b auEx11i) (auEx11Signed c auEx11j)) b c

private noncomputable def auEx11OneKernel (b c : Bool) : automorphismsEx11ActionOnAxes.ker := by
  have gi : auEx11Good (auEx11Signed b auEx11i) :=
    (by decide : ∀ b : Bool, auEx11Good (auEx11Signed b auEx11i)) b
  let f := auEx11AutFromPair _ _ gi (auEx11SignedChoiceCompatible b c)
  refine ⟨f, (auEx11KernelAxes f).mpr ⟨?_, ?_⟩⟩
  · change auEx11Signed b auEx11i = auEx11i ∨ auEx11Signed b auEx11i = auEx11m * auEx11i
    cases b
    · exact Or.inl rfl
    · exact Or.inr rfl
  · change auEx11Signed c auEx11j = auEx11j ∨ auEx11Signed c auEx11j = auEx11m * auEx11j
    cases c
    · exact Or.inl rfl
    · exact Or.inr rfl

theorem automorphismsEx11KernelOrder : Nat.card automorphismsEx11ActionOnAxes.ker = 4 := by
  let F : Bool × Bool → automorphismsEx11ActionOnAxes.ker := fun p => auEx11OneKernel p.1 p.2
  have inj : Function.Injective F := by
    rintro ⟨b, c⟩ ⟨d, e⟩ eq
    have i : auEx11Signed b auEx11i = auEx11Signed d auEx11i :=
      congrArg (fun f : automorphismsEx11ActionOnAxes.ker => f.val auEx11i) eq
    have j : auEx11Signed c auEx11j = auEx11Signed e auEx11j :=
      congrArg (fun f : automorphismsEx11ActionOnAxes.ker => f.val auEx11j) eq
    exact Prod.ext
      ((by decide : ∀ b d : Bool, auEx11Signed b auEx11i = auEx11Signed d auEx11i → b = d) b d i)
      ((by decide : ∀ c e : Bool, auEx11Signed c auEx11j = auEx11Signed e auEx11j → c = e) c e j)
  have onto : Function.Surjective F := by
    intro f
    obtain ⟨hi, hj⟩ := (auEx11KernelAxes f.val).mp f.property
    have signed {x y : AuEx11Q} (h : x = y ∨ x = auEx11m * y) : ∃ b : Bool, auEx11Signed b y = x := by
      rcases h with h | h
      · exact ⟨false, h.symm⟩
      · exact ⟨true, h.symm⟩
    obtain ⟨b, hb⟩ := signed hi
    obtain ⟨c, hc⟩ := signed hj
    exact ⟨(b, c), Subtype.ext (auEx11DeterminedByIAndJ _ _ hb hc)⟩
  rw [Nat.card_congr (Equiv.ofBijective F ⟨inj, onto⟩).symm, Nat.card_prod,
    Nat.card_eq_fintype_card (α := Bool)]
  decide

private theorem auEx11InnerOrder : Nat.card (innerAutomorphisms AuEx11Q) = 4 := by
  have ambient : Nat.card AuEx11Q = 8 := by rw [Nat.card_eq_fintype_card]; decide
  have centerCarrier : (center AuEx11Q : Set AuEx11Q) = (({1, auEx11m} : Finset AuEx11Q) : Set AuEx11Q) := by
    ext x
    exact mem_center_iff.trans ((by decide : ∀ x : AuEx11Q, (∀ y : AuEx11Q, y * x = x * y) ↔
      x ∈ ({1, auEx11m} : Finset AuEx11Q)) x)
  have c : Nat.card (center AuEx11Q) = 2 := by
    change Nat.card (↑(center AuEx11Q : Set AuEx11Q)) = 2
    rw [centerCarrier]
    exact (Nat.card_eq_finsetCard ({1, auEx11m} : Finset AuEx11Q)).trans (by decide)
  rw [orderOfInnerFromCentre, ambient, c]

theorem automorphismsEx11ActionKernelIsInner :
    automorphismsEx11ActionOnAxes.ker = innerAutomorphisms AuEx11Q := by
  apply (Subgroup.eq_of_le_of_card_ge ?_ ?_).symm
  · rintro _ ⟨g, rfl⟩
    exact (auEx11KernelAxes _).mpr ((by decide : ∀ g : AuEx11Q,
        (g * auEx11i * g⁻¹ = auEx11i ∨ g * auEx11i * g⁻¹ = auEx11m * auEx11i) ∧
        (g * auEx11j * g⁻¹ = auEx11j ∨ g * auEx11j * g⁻¹ = auEx11m * auEx11j)) g)
  · rw [automorphismsEx11KernelOrder, auEx11InnerOrder]

theorem automorphismsEx11QuaternionOutOrder : Nat.card (outerAutomorphisms AuEx11Q) = 6 := by
  have : Finite (MulAut AuEx11Q) := Nat.finite_of_card_ne_zero (automorphismsEx11QuaternionAutOrder ▸ by decide)
  rw [← Subgroup.index_eq_card, Subgroup.index_eq_card_div, automorphismsEx11QuaternionAutOrder, auEx11InnerOrder]

private theorem auEx11ActionOnto : Function.Surjective automorphismsEx11ActionOnAxes := by
  have rangeCard : Nat.card automorphismsEx11ActionOnAxes.range = 6 := by
    calc
      Nat.card automorphismsEx11ActionOnAxes.range =
        Nat.card (MulAut AuEx11Q ⧸ automorphismsEx11ActionOnAxes.ker) :=
          Nat.card_congr (firstIsoByChecking automorphismsEx11ActionOnAxes).symm.toEquiv
      _ = 6 := by rw [automorphismsEx11ActionKernelIsInner]; exact automorphismsEx11QuaternionOutOrder
  have symCard : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; decide
  exact MonoidHom.range_eq_top.mp
    ((Subgroup.card_eq_iff_eq_top _).mp (rangeCard.trans symCard.symm))

noncomputable def automorphismsEx11QuaternionOutIsS3 :
    outerAutomorphisms AuEx11Q ≃* Equiv.Perm (Fin 3) :=
  (QuotientGroup.quotientMulEquivOfEq automorphismsEx11ActionKernelIsInner.symm).trans
    (firstIsoOntoTarget automorphismsEx11ActionOnAxes auEx11ActionOnto)

theorem automorphismsEx11QuaternionOutIsS3_apply (f : MulAut AuEx11Q) (i : Fin 3) :
    automorphismsEx11QuaternionOutIsS3 (f : outerAutomorphisms AuEx11Q) i =
      auEx11Label (f (auEx11Axis i)) := rfl

end AutomorphismsExercise11

end

section

open DihedralGroup Subgroup

section DihedralClassification

variable {n : ℕ}

/-- The lesson uses r^a s, whereas the dihedral constructor `sr i` means s r^i. -/
private def au12Reflection (a : ZMod n) : DihedralGroup n := sr (-a)

private theorem au12Reflection_injective : Function.Injective (@au12Reflection n) := by
  intro a b h
  exact neg_injective (sr.inj h)

private theorem au12RightNormalForm (a : ZMod n) :
    r a * au12Reflection 0 = au12Reflection a := by
  simp [au12Reflection]

private theorem au12ReflectionMul (a b : ZMod n) :
    r a * r b = r (a+b) ∧ r a * au12Reflection b = au12Reflection (a+b) ∧
    au12Reflection a * r b = au12Reflection (a-b) ∧
    au12Reflection a * au12Reflection b = r (a-b) := by
  simp only [au12Reflection,r_mul_r,r_mul_sr,sr_mul_r,sr_mul_sr,sr.injEq,r.injEq]
  constructor
  · trivial
  · constructor
    · ring
    · constructor <;> ring

private def au12Hom (k : (ZMod n)ˣ) (j : ZMod n) : DihedralGroup n →* DihedralGroup n where
  toFun x := match x with
    | r a => r ((k : ZMod n)*a)
    | sr a => sr ((k : ZMod n)*a-j)
  map_one' := by change r ((k : ZMod n)*0) = r 0; rw [mul_zero]
  map_mul' := by
    rintro (a | a) (b | b) <;>
      simp only [r_mul_r,r_mul_sr,sr_mul_r,sr_mul_sr,r.injEq,sr.injEq] <;> ring

private theorem au12HomRotation (k : (ZMod n)ˣ) (j a : ZMod n) :
    au12Hom k j (r a) = r ((k : ZMod n)*a) := rfl

private theorem au12HomReflection (k : (ZMod n)ˣ) (j a : ZMod n) :
    au12Hom k j (au12Reflection a) = au12Reflection ((k : ZMod n)*a+j) := by
  change sr ((k : ZMod n)*(-a)-j) = sr (-((k : ZMod n)*a+j))
  congr 1
  ring

private theorem au12TrivialKernel (k : (ZMod n)ˣ) (j : ZMod n) :
    (au12Hom k j).ker = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  rintro (a | a) ha
  · change r ((k : ZMod n)*a) = r 0 at ha
    have zero := (Units.mul_right_eq_zero k).mp (r.inj ha)
    simp [zero]
  · change sr ((k : ZMod n)*a-j) = r 0 at ha
    cases ha

noncomputable def dihedralAffineAutomorphism [NeZero n] (k : (ZMod n)ˣ) (j : ZMod n) :
    MulAut (DihedralGroup n) := by
  have inj := (MonoidHom.ker_eq_bot_iff (au12Hom k j)).mp (au12TrivialKernel k j)
  exact MulEquiv.ofBijective (au12Hom k j)
    ⟨inj,Finite.surjective_of_injective inj⟩

theorem dihedralAffineAutomorphism_on_normal_forms [NeZero n]
    (k : (ZMod n)ˣ) (j a : ZMod n) :
    dihedralAffineAutomorphism k j (r a) = r ((k : ZMod n)*a) ∧
    dihedralAffineAutomorphism k j (r a * sr 0) = r ((k : ZMod n)*a+j) * sr 0 := by
  refine ⟨rfl,?_⟩
  change au12Hom k j (r a * sr 0) = r ((k : ZMod n)*a+j) * sr 0
  have zero : (sr 0 : DihedralGroup n) = au12Reflection 0 := by simp [au12Reflection]
  rw [zero,au12RightNormalForm,au12RightNormalForm,au12HomReflection]

private theorem au12ImageOfGenerator [NeZero n] (hn : 3 ≤ n) (f : MulAut (DihedralGroup n)) :
    ∃ k : (ZMod n)ˣ, f (r 1) = r (k : ZMod n) := by
  have order : orderOf (f (r 1)) = n :=
    (orderOf_injective f.toMonoidHom f.injective (r 1)).trans orderOf_r_one
  cases eq : f (r 1) with
  | r a =>
    have h : n / Nat.gcd n a.val = n := (orderOf_r a).symm.trans (eq ▸ order)
    have mul := Nat.div_mul_cancel (Nat.gcd_dvd_left n a.val)
    rw [h] at mul
    have gcd : Nat.gcd n a.val = 1 :=
      Nat.eq_of_mul_eq_mul_left (by omega : 0 < n) (mul.trans (Nat.mul_one n).symm)
    have cop : a.val.Coprime n := (Nat.coprime_iff_gcd_eq_one.mpr gcd).symm
    exact ⟨ZMod.unitOfCoprime a.val cop,by rw [ZMod.coe_unitOfCoprime,ZMod.natCast_zmod_val]⟩
  | sr a =>
    have two : orderOf (sr a : DihedralGroup n) = 2 := orderOf_sr a
    rw [← eq,order] at two
    omega

private theorem au12ImageOfRotation [NeZero n] (f : MulAut (DihedralGroup n)) (k : (ZMod n)ˣ)
    (hk : f (r 1) = r (k : ZMod n)) (a : ZMod n) : f (r a) = r ((k : ZMod n)*a) := by
  calc
    _ = f ((r 1 : DihedralGroup n)^a.val) := by rw [r_one_pow,ZMod.natCast_zmod_val]
    _ = (f (r 1))^a.val := map_pow f _ _
    _ = _ := by rw [hk,r_pow,ZMod.natCast_zmod_val]

theorem dihedralAffineAutomorphismClassifies [NeZero n] (hn : 3 ≤ n)
    (f : MulAut (DihedralGroup n)) : ∃ k : (ZMod n)ˣ, ∃ j : ZMod n, f = dihedralAffineAutomorphism k j := by
  obtain ⟨k,hk⟩ := au12ImageOfGenerator hn f
  have rotationsOnto (b : ZMod n) : ∃ a : ZMod n, f (r a) = r b := by
    refine ⟨(↑k⁻¹ : ZMod n)*b,?_⟩
    rw [au12ImageOfRotation f k hk,← mul_assoc,Units.mul_inv,one_mul]
  have reflects : ∃ j : ZMod n, f (sr 0) = au12Reflection j := by
    cases eq : f (sr 0) with
    | r b =>
      obtain ⟨a,ha⟩ := rotationsOnto b
      have impossible : (sr 0 : DihedralGroup n) = r a := f.injective (eq.trans ha.symm)
      cases impossible
    | sr b => exact ⟨-b,by simp [au12Reflection]⟩
  obtain ⟨j,hj⟩ := reflects
  refine ⟨k,j,?_⟩
  ext x
  cases x with
  | r a => exact au12ImageOfRotation f k hk a
  | sr a =>
    let b := -a
    have form : sr a = r b * au12Reflection 0 := by
      rw [au12RightNormalForm]
      simp [au12Reflection,b]
    rw [form,map_mul,au12ImageOfRotation f k hk]
    have zero : f (au12Reflection 0) = au12Reflection j := by simpa [au12Reflection] using hj
    rw [zero,(au12ReflectionMul _ _).2.1,au12RightNormalForm]
    exact (au12HomReflection k j b).symm

theorem dihedralAffineAutomorphismDistinct [NeZero n]
    (k l : (ZMod n)ˣ) (j m : ZMod n)
    (h : dihedralAffineAutomorphism k j = dihedralAffineAutomorphism l m) :
    k = l ∧ j = m := by
  have rEq : r ((k : ZMod n) * 1) = r ((l : ZMod n) * 1) :=
    congrArg (fun f : MulAut (DihedralGroup n) => f (r 1)) h
  have sEq := congrArg (fun f : MulAut (DihedralGroup n) => f (au12Reflection 0)) h
  change au12Hom k j (au12Reflection 0) = au12Hom l m (au12Reflection 0) at sEq
  rw [au12HomReflection,au12HomReflection,mul_zero,mul_zero,zero_add,zero_add] at sEq
  exact ⟨Units.ext (by simpa using r.inj rEq),au12Reflection_injective sEq⟩

noncomputable def dihedralAffineParameters [NeZero n] (hn : 3 ≤ n) :
    ((ZMod n)ˣ × ZMod n) ≃ MulAut (DihedralGroup n) := by
  apply Equiv.ofBijective (fun p => dihedralAffineAutomorphism p.1 p.2)
  constructor
  · rintro ⟨k,j⟩ ⟨l,m⟩ eq
    obtain ⟨h₁,h₂⟩ := dihedralAffineAutomorphismDistinct k l j m eq
    subst l
    subst m
    rfl
  · intro f
    obtain ⟨k,j,h⟩ := dihedralAffineAutomorphismClassifies hn f
    exact ⟨(k,j),h.symm⟩

theorem dihedralAutomorphismOrder (hn : 3 ≤ n) :
    Nat.card (MulAut (DihedralGroup n)) = n * n.totient := by
  let : NeZero n := ⟨by omega⟩
  rw [← Nat.card_congr (dihedralAffineParameters hn),Nat.card_prod,Nat.card_zmod,
    Nat.card_eq_fintype_card (α := (ZMod n)ˣ),ZMod.card_units_eq_totient,mul_comm]

end DihedralClassification

end

section

open DihedralGroup Subgroup

section AffineComposition

variable {n : ℕ} [NeZero n]

theorem dihedralAffineParameterBounds (hn : 3 ≤ n) (k : (ZMod n)ˣ) (j : ZMod n) :
    1 ≤ (k : ZMod n).val ∧ (k : ZMod n).val < n ∧
      (k : ZMod n).val.Coprime n ∧ j.val < n := by
  have cop : (k : ZMod n).val.Coprime n := by
    apply (ZMod.isUnit_iff_coprime _ _).mp
    rw [ZMod.natCast_zmod_val]
    exact k.isUnit
  have positive : (k : ZMod n).val ≠ 0 := by
    intro hz
    rw [hz,Nat.coprime_zero_left] at cop
    omega
  exact ⟨by omega,ZMod.val_lt _,cop,ZMod.val_lt _⟩

theorem dihedralAffineCompose (k l : (ZMod n)ˣ) (j m : ZMod n) :
    dihedralAffineAutomorphism k j * dihedralAffineAutomorphism l m =
      dihedralAffineAutomorphism (k*l) ((k : ZMod n)*m+j) := by
  ext x
  change au12Hom k j (au12Hom l m x) = au12Hom (k*l) ((k : ZMod n)*m+j) x
  cases x <;> simp only [au12Hom,MonoidHom.coe_mk,OneHom.coe_mk,Units.val_mul,r.injEq,sr.injEq] <;> ring

private theorem au12AffineIdentity : dihedralAffineAutomorphism (1 : (ZMod n)ˣ) 0 = 1 := by
  ext x
  change au12Hom 1 0 x = x
  cases x <;> simp [au12Hom]

private noncomputable def au12LinearPart (hn : 3 ≤ n) :
    MulAut (DihedralGroup n) →* (ZMod n)ˣ where
  toFun f := ((dihedralAffineParameters hn).symm f).1
  map_one' := by
    change ((dihedralAffineParameters hn).symm 1).1 = 1
    have eq : dihedralAffineParameters hn (1,0) = 1 := au12AffineIdentity
    rw [← eq,Equiv.symm_apply_apply]
  map_mul' f g := by
    obtain ⟨k,j,rfl⟩ := dihedralAffineAutomorphismClassifies hn f
    obtain ⟨l,m,rfl⟩ := dihedralAffineAutomorphismClassifies hn g
    simp only [dihedralAffineCompose]
    change ((dihedralAffineParameters hn).symm
      (dihedralAffineParameters hn (k*l,(k : ZMod n)*m+j))).1 =
      ((dihedralAffineParameters hn).symm (dihedralAffineParameters hn (k,j))).1 *
      ((dihedralAffineParameters hn).symm (dihedralAffineParameters hn (l,m))).1
    simp

noncomputable def dihedralAffineTranslations (hn : 3 ≤ n) : Subgroup (MulAut (DihedralGroup n)) :=
  (au12LinearPart hn).ker

theorem dihedralAffineTranslationsNormal (hn : 3 ≤ n) : (dihedralAffineTranslations hn).Normal :=
  MonoidHom.normal_ker _

theorem dihedralAffineTranslationsMembers (hn : 3 ≤ n) (f : MulAut (DihedralGroup n)) :
    f ∈ dihedralAffineTranslations hn ↔ ∃ j : ZMod n, f = dihedralAffineAutomorphism 1 j := by
  obtain ⟨k,j,rfl⟩ := dihedralAffineAutomorphismClassifies hn f
  change ((dihedralAffineParameters hn).symm (dihedralAffineParameters hn (k,j))).1 = 1 ↔ _
  rw [Equiv.symm_apply_apply]
  constructor
  · intro h
    change k = 1 at h
    subst k
    exact ⟨j,rfl⟩
  · rintro ⟨m,h⟩
    exact (dihedralAffineAutomorphismDistinct k 1 j m h).1

noncomputable def dihedralAffineTranslationCyclic (hn : 3 ≤ n) :
    Multiplicative (ZMod n) ≃* dihedralAffineTranslations hn := by
  let f : Multiplicative (ZMod n) →* dihedralAffineTranslations hn :=
    { toFun := fun j => ⟨dihedralAffineAutomorphism 1 j.toAdd,
        (dihedralAffineTranslationsMembers hn _).mpr ⟨j.toAdd,rfl⟩⟩
      map_one' := Subtype.ext au12AffineIdentity
      map_mul' := fun x y => Subtype.ext (by
        change dihedralAffineAutomorphism 1 (x.toAdd+y.toAdd) =
          dihedralAffineAutomorphism 1 x.toAdd * dihedralAffineAutomorphism 1 y.toAdd
        rw [dihedralAffineCompose,one_mul,Units.val_one,one_mul,add_comm]) }
  refine MulEquiv.ofBijective f ⟨?_,?_⟩
  · intro x y eq
    exact (dihedralAffineAutomorphismDistinct _ _ _ _
      (congrArg (fun z : dihedralAffineTranslations hn => z.val) eq)).2
  · rintro ⟨a,ha⟩
    obtain ⟨j,hj⟩ := (dihedralAffineTranslationsMembers hn a).mp ha
    exact ⟨Multiplicative.ofAdd j,Subtype.ext hj.symm⟩

end AffineComposition

end

section

open DihedralGroup Subgroup

section DihedralOrders

variable {n : ℕ}

theorem dihedralRotationCentralIff (n : ℕ) (a : ZMod n) :
    r a ∈ center (DihedralGroup n) ↔ -a = a := by
  rw [Subgroup.mem_center_iff]
  constructor
  · intro h
    simpa using (sr.inj (h (sr 0))).symm
  · intro h
    rintro (b | b)
    · rw [r_mul_r,r_mul_r,add_comm]
    · simp [sub_eq_add_neg,h,add_comm]

theorem dihedralReflectionNotCentral (hn : 3 ≤ n) (a : ZMod n) :
    sr a ∉ center (DihedralGroup n) := by
  intro hc
  have hh := Subgroup.mem_center_iff.mp hc (r 1)
  have he : a-1 = a+1 := sr.inj hh
  have one : (1 : ZMod n) + 1 = 0 := by
    have equiv := congrArg (fun x : ZMod n => x-a+1) he
    linear_combination -equiv
  have two : (↑(2 : ℕ) : ZMod n) = 0 := by
    rw [show (2 : ℕ) = 1+1 from rfl, Nat.cast_add,Nat.cast_one,one]
  have bound : n ≤ 2 := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 n).mp two)
  omega

theorem dihedralCentreOdd (hn : 3 ≤ n) (hodd : Odd n) :
    center (DihedralGroup n) = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  rintro (a | a) ha
  · rcases (ZMod.neg_eq_self_iff a).mp ((dihedralRotationCentralIff n a).mp ha) with z | z
    · simp [z]
    · obtain ⟨m,hm⟩ := hodd
      omega
  · exact (dihedralReflectionNotCentral hn a ha).elim

theorem dihedralCentreEven (hn : 3 ≤ n) (heven : Even n) :
    (center (DihedralGroup n) : Set (DihedralGroup n)) = {1,r (↑(n/2 : ℕ))} := by
  let : NeZero n := ⟨by omega⟩
  have half : n/2 < n := by omega
  have twoHalf : 2 * (n/2) = n := by
    obtain ⟨m, hm⟩ := heven
    omega
  ext x
  constructor
  · intro h
    cases x with
    | r a =>
      rcases (ZMod.neg_eq_self_iff a).mp ((dihedralRotationCentralIff n a).mp h) with ha | ha
      · simp [ha]
      · have val : a.val = n/2 := by omega
        have eq : a = (↑(n/2 : ℕ) : ZMod n) := by rw [← val,ZMod.natCast_zmod_val]
        simp [eq]
    | sr a => exact (dihedralReflectionNotCentral hn a h).elim
  · intro h
    rcases (Set.mem_insert_iff.mp h) with one | other
    · rw [one]
      exact Subgroup.one_mem _
    · have eq := Set.mem_singleton_iff.mp other
      rw [eq]
      change r (↑(n/2 : ℕ)) ∈ center (DihedralGroup n)
      rw [dihedralRotationCentralIff,ZMod.neg_eq_self_iff,ZMod.val_natCast_of_lt half]
      exact Or.inr twoHalf

private theorem au12EvenCentreCard (hn : 3 ≤ n) (heven : Even n) :
    Nat.card (center (DihedralGroup n)) = 2 := by
  let : NeZero n := ⟨by omega⟩
  have distinct : (1 : DihedralGroup n) ≠ r (↑(n/2 : ℕ)) := by
    intro eq
    have val := congrArg ZMod.val (r.inj eq)
    rw [ZMod.val_zero, ZMod.val_natCast_of_lt (by omega : n/2 < n)] at val
    omega
  change Nat.card (center (DihedralGroup n) : Set (DihedralGroup n)) = 2
  rw [dihedralCentreEven hn heven]
  exact Set.ncard_pair distinct

theorem dihedralInnerOrderOdd (hn : 3 ≤ n) (hodd : Odd n) :
    Nat.card (innerAutomorphisms (DihedralGroup n)) = 2*n := by
  let : NeZero n := ⟨by omega⟩
  rw [orderOfInnerFromCentre,dihedralCentreOdd hn hodd,Subgroup.card_bot,DihedralGroup.nat_card,Nat.div_one]

theorem dihedralInnerOrderEven (hn : 3 ≤ n) (heven : Even n) :
    Nat.card (innerAutomorphisms (DihedralGroup n)) = n := by
  let : NeZero n := ⟨by omega⟩
  rw [orderOfInnerFromCentre,au12EvenCentreCard hn heven,DihedralGroup.nat_card]
  omega

theorem dihedralOuterOrderOdd (hn : 3 ≤ n) (hodd : Odd n) :
    Nat.card (outerAutomorphisms (DihedralGroup n)) = n.totient/2 := by
  let : NeZero n := ⟨by omega⟩
  rw [← Subgroup.index_eq_card,Subgroup.index_eq_card_div,
    dihedralAutomorphismOrder hn,dihedralInnerOrderOdd hn hodd,mul_comm 2 n,
    Nat.mul_div_mul_left _ _ (by omega : 0 < n)]

theorem dihedralOuterOrderEven (hn : 3 ≤ n) (heven : Even n) :
    Nat.card (outerAutomorphisms (DihedralGroup n)) = n.totient := by
  let : NeZero n := ⟨by omega⟩
  rw [← Subgroup.index_eq_card,Subgroup.index_eq_card_div,
    dihedralAutomorphismOrder hn,dihedralInnerOrderEven hn heven,
    Nat.mul_div_cancel_left _ (by omega : 0 < n)]

theorem dihedralAutomorphismOrderTable :
    (Nat.card (MulAut (DihedralGroup 3)), Nat.card (outerAutomorphisms (DihedralGroup 3))) = (6,1) ∧
    (Nat.card (MulAut (DihedralGroup 4)), Nat.card (outerAutomorphisms (DihedralGroup 4))) = (8,2) ∧
    (Nat.card (MulAut (DihedralGroup 5)), Nat.card (outerAutomorphisms (DihedralGroup 5))) = (20,2) ∧
    (Nat.card (MulAut (DihedralGroup 6)), Nat.card (outerAutomorphisms (DihedralGroup 6))) = (12,2) ∧
    (Nat.card (MulAut (DihedralGroup 7)), Nat.card (outerAutomorphisms (DihedralGroup 7))) = (42,3) ∧
    (Nat.card (MulAut (DihedralGroup 8)), Nat.card (outerAutomorphisms (DihedralGroup 8))) = (32,4) := by
  rw [dihedralAutomorphismOrder (n:=3) (by decide),dihedralAutomorphismOrder (n:=4) (by decide),
    dihedralAutomorphismOrder (n:=5) (by decide),dihedralAutomorphismOrder (n:=6) (by decide),
    dihedralAutomorphismOrder (n:=7) (by decide),dihedralAutomorphismOrder (n:=8) (by decide),
    dihedralOuterOrderOdd (n:=3) (by decide) ⟨1,rfl⟩,dihedralOuterOrderEven (n:=4) (by decide) ⟨2,rfl⟩,
    dihedralOuterOrderOdd (n:=5) (by decide) ⟨2,rfl⟩,dihedralOuterOrderEven (n:=6) (by decide) ⟨3,rfl⟩,
    dihedralOuterOrderOdd (n:=7) (by decide) ⟨3,rfl⟩,dihedralOuterOrderEven (n:=8) (by decide) ⟨4,rfl⟩]
  decide

end DihedralOrders

end

section

open DihedralGroup Subgroup

section SmallDihedral

private abbrev Au12D2 := DihedralGroup 2
private def au12D2ToV4 : Au12D2 → AutomorphismsV4
  | r a => Multiplicative.ofAdd (a,0)
  | sr a => Multiplicative.ofAdd (a,1)
private def au12D2FromV4 (x : AutomorphismsV4) : Au12D2 :=
  if x.toAdd.2 = 0 then r x.toAdd.1 else sr x.toAdd.1

def dihedralTwoIsKleinFour : Au12D2 ≃* AutomorphismsV4 where
  toFun := au12D2ToV4
  invFun := au12D2FromV4
  left_inv := (by decide : ∀ x : Au12D2, au12D2FromV4 (au12D2ToV4 x) = x)
  right_inv := (by decide : ∀ x : AutomorphismsV4, au12D2ToV4 (au12D2FromV4 x) = x)
  map_mul' := (by decide : ∀ x y : Au12D2, au12D2ToV4 (x*y) = au12D2ToV4 x*au12D2ToV4 y)

private def au12D2SwapValue (x : Au12D2) : Au12D2 :=
  if x = r 1 then sr 0 else if x = sr 0 then r 1 else x

def dihedralTwoMovesRotation : MulAut Au12D2 where
  toFun := au12D2SwapValue
  invFun := au12D2SwapValue
  left_inv := (by decide : ∀ x : Au12D2, au12D2SwapValue (au12D2SwapValue x) = x)
  right_inv := (by decide : ∀ x : Au12D2, au12D2SwapValue (au12D2SwapValue x) = x)
  map_mul' := (by decide : ∀ x y : Au12D2, au12D2SwapValue (x*y) = au12D2SwapValue x*au12D2SwapValue y)

theorem dihedralTwoException :
    Nat.card Au12D2 = 4 ∧
    (∀ x : Au12D2, x ≠ 1 → orderOf x = 2) ∧
    Nat.card (MulAut Au12D2) = 6 ∧
    Nat.card (outerAutomorphisms Au12D2) = 6 ∧
    (∀ j : ZMod 2, dihedralTwoMovesRotation (r 1) ≠ r j) := by
  have twoOrders : ∀ x : Au12D2, x ≠ 1 → orderOf x = 2 := by
    intro x h
    have pow : x^2 = 1 := (pow_two x).trans ((by decide : ∀ y : Au12D2, y*y = 1) x)
    rcases (Nat.dvd_prime Nat.prime_two).mp (orderOf_dvd_iff_pow_eq_one.mpr pow) with e | e
    · exact (h (orderOf_eq_one_iff.mp e)).elim
    · exact e
  have aut : Nat.card (MulAut Au12D2) = 6 :=
    (Nat.card_congr (MulAut.congr dihedralTwoIsKleinFour).toEquiv).trans automorphismsV4TableAndOrders.2.2.2.1
  have commute : ∀ x y : Au12D2, x*y = y*x := by decide
  exact ⟨DihedralGroup.nat_card,twoOrders,aut,
    (Nat.card_congr (abelianOuterIso (G := Au12D2) commute).symm.toEquiv).trans aut,by decide⟩

end SmallDihedral

end

section

-- eg-out-small-groups, the quaternion and odd-dihedral rows.
theorem automorphismsQuaternionAndDihedralFiveTableRows :
    (Nat.card (MulAut (QuaternionGroup 2)) = 24 ∧
      Nat.card (innerAutomorphisms (QuaternionGroup 2)) = 4 ∧
      Nat.card (outerAutomorphisms (QuaternionGroup 2)) = 6) ∧
    (Nat.card (MulAut (DihedralGroup 5)) = 20 ∧
      Nat.card (innerAutomorphisms (DihedralGroup 5)) = 10 ∧
      Nat.card (outerAutomorphisms (DihedralGroup 5)) = 2) := by
  refine ⟨⟨automorphismsEx11QuaternionAutOrder,automorphismsExercise01QuaternionInnerSize,
    automorphismsEx11QuaternionOutOrder⟩, ?_⟩
  have ha := dihedralAutomorphismOrder (n := 5) (by decide)
  have ho := dihedralOuterOrderOdd (n := 5) (by decide) (by decide)
  exact ⟨ha.trans (by decide),automorphismsExercise05InnerCount,ho.trans (by decide)⟩

end

end Arche.Lessons.Homomorphisms.Automorphisms
