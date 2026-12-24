import Mathlib
import Arche.Lessons.Cosets.CentreAndCentralisers
import Arche.Lessons.Cosets.NormalSubgroups
import Arche.Lessons.Homomorphisms.AutOfCyclic
import Arche.Lessons.Homomorphisms.Automorphisms
import Arche.Lessons.Homomorphisms.CharacteristicSubgroups
import Arche.Lessons.Homomorphisms.SimpleGroups
import Arche.Lessons.Products.ComplementsAndSplitting
import Arche.Lessons.Products.InternalDirectProduct
import Arche.Lessons.Products.InternalSemidirectProducts
import Arche.Lessons.Products.ProductHomomorphisms
import Arche.Lessons.Products.SemidirectFamilies
import Arche.Lessons.Products.SemidirectProducts

open scoped Pointwise MatrixGroups

namespace Arche.Lessons.Products.Holomorph

section

section Translations

variable (G : Type*) [Group G]

def holLeftTranslation : G →* Equiv.Perm G where
  toFun := Equiv.mulLeft
  map_one' := by
    ext x
    change 1*x=x
    exact one_mul _
  map_mul' x y := by
    ext z
    change (x*y)*z=x*(y*z)
    exact mul_assoc _ _ _

def holRightTranslation : G →* Equiv.Perm G where
  toFun g := Equiv.mulRight g⁻¹
  map_one' := by
    ext x
    change x*1⁻¹=x
    rw [inv_one,mul_one]
  map_mul' x y := by
    ext z
    change z*(x*y)⁻¹=(z*y⁻¹)*x⁻¹
    rw [mul_inv_rev,mul_assoc]

@[simp] theorem holLeftTranslationApply (g x : G) : holLeftTranslation G g x=g*x := rfl
@[simp] theorem holRightTranslationApply (g x : G) : holRightTranslation G g x=x*g⁻¹ := rfl

theorem holLeftTranslationInjective : Function.Injective (holLeftTranslation G) := by
  intro g h eq
  have he := congrArg (fun p : Equiv.Perm G => p 1) eq
  simpa only [holLeftTranslationApply,mul_one] using he

theorem holRightTranslationInjective : Function.Injective (holRightTranslation G) := by
  intro g h eq
  have he := congrArg (fun p : Equiv.Perm G => p 1) eq
  simpa only [holRightTranslationApply,one_mul,inv_inj] using he

abbrev HolLeftTranslations := (holLeftTranslation G).range
abbrev HolRightTranslations := (holRightTranslation G).range

theorem holLeftRightCommute (g h : G) :
    Commute (holLeftTranslation G g) (holRightTranslation G h) := by
  show holLeftTranslation G g * holRightTranslation G h =
    holRightTranslation G h * holLeftTranslation G g
  ext x
  exact (mul_assoc g x h⁻¹).symm

/-- Proof A evaluates a commuting permutation at the image of the identity. -/
theorem holLeftCentraliserByValue :
    Subgroup.centralizer (HolLeftTranslations G : Set (Equiv.Perm G)) = HolRightTranslations G := by
  ext p
  constructor
  · intro hm
    refine ⟨(p 1)⁻¹,?_⟩
    ext x
    have commute := Subgroup.mem_centralizer_iff.mp hm (holLeftTranslation G x) ⟨x,rfl⟩
    have he := congrArg (fun q : Equiv.Perm G => q 1) commute
    simp only [Equiv.Perm.mul_apply,holLeftTranslationApply,mul_one] at he
    simpa only [holRightTranslationApply,inv_inv] using he
  · rintro ⟨h,rfl⟩
    apply Subgroup.mem_centralizer_iff.mpr
    rintro _ ⟨g,rfl⟩
    exact (holLeftRightCommute G g h).eq

theorem holRightCentraliserByValue :
    Subgroup.centralizer (HolRightTranslations G : Set (Equiv.Perm G)) = HolLeftTranslations G := by
  ext p
  constructor
  · intro hm
    refine ⟨p 1,?_⟩
    ext x
    have commute := Subgroup.mem_centralizer_iff.mp hm (holRightTranslation G x⁻¹) ⟨x⁻¹,rfl⟩
    have he := congrArg (fun q : Equiv.Perm G => q 1) commute
    simpa only [Equiv.Perm.mul_apply,holRightTranslationApply,holLeftTranslationApply,inv_inv,
      one_mul] using he
  · rintro ⟨g,rfl⟩
    apply Subgroup.mem_centralizer_iff.mpr
    rintro _ ⟨h,rfl⟩
    exact (holLeftRightCommute G g h).symm.eq

theorem holCentraliserOfTransitiveFixesEnough {X : Type*} (T : Subgroup (Equiv.Perm X))
    (p : X) (onto : ∀ x : X, ∃ t : T, t.val p=x) (q : Equiv.Perm X)
    (commute : q ∈ Subgroup.centralizer (T : Set (Equiv.Perm X))) (fixed : q p=p) : q=1 := by
  ext x
  obtain ⟨t,rfl⟩ := onto x
  have relation := Subgroup.mem_centralizer_iff.mp commute t.val t.property
  have eq := congrArg (fun f : Equiv.Perm X => f p) relation
  change q (t.val p)=t.val p
  simpa only [Equiv.Perm.mul_apply,fixed] using eq.symm

theorem holCentraliserEvaluationInjective {X : Type*} (T : Subgroup (Equiv.Perm X))
    (p : X) (onto : ∀ x : X, ∃ t : T, t.val p=x) :
    Function.Injective (fun q : Subgroup.centralizer (T : Set (Equiv.Perm X)) => q.val p) := by
  intro q q' eq
  have mem := (Subgroup.centralizer (T : Set (Equiv.Perm X))).mul_mem
    ((Subgroup.centralizer (T : Set (Equiv.Perm X))).inv_mem q'.property) q.property
  change q.val p=q'.val p at eq
  have f : (q'.val⁻¹*q.val) p=p := by
    rw [Equiv.Perm.mul_apply,eq]
    exact q'.val.symm_apply_apply p
  have he := holCentraliserOfTransitiveFixesEnough T p onto _ mem f
  exact Subtype.ext (inv_mul_eq_one.mp he).symm

/-- Proof B matches basepoint values, then uses transitivity and commutation. -/
theorem holLeftCentraliserByTransitivity :
    Subgroup.centralizer (HolLeftTranslations G : Set (Equiv.Perm G)) = HolRightTranslations G := by
  have transitive (x : G) : ∃ t : HolLeftTranslations G, t.val 1=x :=
    ⟨⟨holLeftTranslation G x,⟨x,rfl⟩⟩,mul_one _⟩
  have included : HolRightTranslations G ≤ Subgroup.centralizer (HolLeftTranslations G : Set (Equiv.Perm G)) := by
    rintro _ ⟨h,rfl⟩
    apply Subgroup.mem_centralizer_iff.mpr
    rintro _ ⟨g,rfl⟩
    exact (holLeftRightCommute G g h).eq
  apply le_antisymm _ included
  intro q hq
  let r := holRightTranslation G ((q 1)⁻¹)
  have hr : r ∈ HolRightTranslations G := ⟨_,rfl⟩
  have eq : r 1=q 1 := by rw [holRightTranslationApply,one_mul,inv_inv]
  have same := holCentraliserEvaluationInjective (HolLeftTranslations G) 1 transitive
    (a₁ := ⟨r,included hr⟩) (a₂ := ⟨q,hq⟩) eq
  have e : r=q := congrArg Subtype.val same
  rwa [← e]

theorem holRightCentraliserByTransitivity :
    Subgroup.centralizer (HolRightTranslations G : Set (Equiv.Perm G)) = HolLeftTranslations G := by
  have transitive (x : G) : ∃ t : HolRightTranslations G, t.val 1=x :=
    ⟨⟨holRightTranslation G x⁻¹,⟨x⁻¹,rfl⟩⟩,by rw [holRightTranslationApply,inv_inv,one_mul]⟩
  have included : HolLeftTranslations G ≤ Subgroup.centralizer (HolRightTranslations G : Set (Equiv.Perm G)) := by
    rintro _ ⟨g,rfl⟩
    apply Subgroup.mem_centralizer_iff.mpr
    rintro _ ⟨h,rfl⟩
    exact (holLeftRightCommute G g h).symm.eq
  apply le_antisymm _ included
  intro q hq
  let l := holLeftTranslation G (q 1)
  have hl : l ∈ HolLeftTranslations G := ⟨_,rfl⟩
  have eq : l 1=q 1 := mul_one _
  have same := holCentraliserEvaluationInjective (HolRightTranslations G) 1 transitive
    (a₁ := ⟨l,included hl⟩) (a₂ := ⟨q,hq⟩) eq
  have e : l=q := congrArg Subtype.val same
  rwa [← e]

theorem holLeftRightIntersection :
    HolLeftTranslations G ⊓ HolRightTranslations G = (Subgroup.center G).map (holLeftTranslation G) := by
  ext p
  constructor
  · rintro ⟨⟨g,rfl⟩,⟨h,eq⟩⟩
    have val := congrArg (fun p : Equiv.Perm G => p 1) eq
    simp only [holRightTranslationApply,holLeftTranslationApply,one_mul,mul_one] at val
    refine ⟨g,Subgroup.mem_center_iff.mpr (fun x => ?_),rfl⟩
    have eval := congrArg (fun p : Equiv.Perm G => p x) eq
    rwa [holRightTranslationApply,holLeftTranslationApply,val] at eval
  · rintro ⟨g,hg,rfl⟩
    refine ⟨⟨g,rfl⟩,⟨g⁻¹,?_⟩⟩
    ext x
    rw [holRightTranslationApply,inv_inv,holLeftTranslationApply]
    exact Subgroup.mem_center_iff.mp hg x

def holInnerPermutation : G →* Equiv.Perm G :=
  (MulAut.toPerm G).comp MulAut.conj

theorem holInnerAsLeftRight (g : G) :
    holInnerPermutation G g = holLeftTranslation G g * holRightTranslation G g := by
  ext x
  change g*x*g⁻¹=g*(x*g⁻¹)
  exact mul_assoc _ _ _

theorem holRightAsLeftInner (g : G) :
    holRightTranslation G g = holLeftTranslation G g⁻¹ * holInnerPermutation G g := by
  rw [holInnerAsLeftRight,map_inv,inv_mul_cancel_left]

theorem holLeftAsRightInner (g : G) :
    holLeftTranslation G g = holRightTranslation G g⁻¹ * holInnerPermutation G g := by
  ext x
  rw [holInnerAsLeftRight]
  simp only [Equiv.Perm.mul_apply,holRightTranslationApply,holLeftTranslationApply,inv_inv]
  group

end Translations

end

section

open Arche.Lessons.Products.SemidirectProducts

section Affine

variable (G : Type*) [Group G]

abbrev HolomorphGroup := G ⋊[MonoidHom.id (MulAut G)] MulAut G

abbrev HolAutomorphisms := (MulAut.toPerm G).range

theorem holAutConjugatesLeft (a : MulAut G) (g : G) :
    MulAut.toPerm G a * holLeftTranslation G g * (MulAut.toPerm G a)⁻¹ =
      holLeftTranslation G (a g) := by
  ext x
  change a (g * a.symm x) = a g * x
  rw [map_mul, a.apply_symm_apply]

theorem holAutConjugatesRight (a : MulAut G) (g : G) :
    MulAut.toPerm G a * holRightTranslation G g * (MulAut.toPerm G a)⁻¹ =
      holRightTranslation G (a g) := by
  ext x
  change a (a.symm x * g⁻¹) = x * (a g)⁻¹
  rw [map_mul, map_inv, a.apply_symm_apply]

def holAffineRepresentation : HolomorphGroup G →* Equiv.Perm G :=
  semidirectMapFromFactors _ (holLeftTranslation G) (MulAut.toPerm G)
    (fun a g => (holAutConjugatesLeft G a g).symm)

theorem holAffineApply (u : HolomorphGroup G) (x : G) :
    holAffineRepresentation G u x = u.left * u.right x := rfl

theorem holAffineAtIdentity (u : HolomorphGroup G) :
    holAffineRepresentation G u 1 = u.left := by
  rw [holAffineApply, map_one, mul_one]

theorem holAffineRepresentationInjective : Function.Injective (holAffineRepresentation G) := by
  rw [← MonoidHom.ker_eq_bot_iff]
  apply bot_unique
  intro u hu
  have trivial : holAffineRepresentation G u = 1 := hu
  have offset := congrArg (fun p : Equiv.Perm G => p 1) trivial
  rw [holAffineAtIdentity] at offset
  change u.left = 1 at offset
  refine Subgroup.mem_bot.mpr (SemidirectProduct.ext offset (MulEquiv.ext (fun x => ?_)))
  have value := congrArg (fun p : Equiv.Perm G => p x) trivial
  rw [holAffineApply, offset, one_mul] at value
  exact value

theorem holAffineTransitive (g h : G) :
    ∃ u : HolomorphGroup G, holAffineRepresentation G u g=h := by
  refine ⟨⟨h*g⁻¹,1⟩,?_⟩
  change h*g⁻¹*g=h
  rw [inv_mul_cancel_right]

theorem holAffineFixesIdentity (u : HolomorphGroup G) :
    holAffineRepresentation G u 1 = 1 ↔
      u ∈ (SemidirectProduct.inr : MulAut G →* HolomorphGroup G).range := by
  rw [holAffineAtIdentity, semidirectMemComplement]

theorem holAutNormalizesLeft (a : MulAut G) :
    MulAut.toPerm G a ∈ (Subgroup.normalizer (HolLeftTranslations G : Set (Equiv.Perm G))) := by
  apply Subgroup.mem_normalizer_iff.mpr
  intro p
  constructor
  · rintro ⟨g,rfl⟩
    rw [holAutConjugatesLeft]
    exact ⟨a g,rfl⟩
  · rintro ⟨g,hg⟩
    refine ⟨a.symm g,?_⟩
    rw [← holAutConjugatesLeft, hg]
    change (MulAut.toPerm G) a⁻¹ * ((MulAut.toPerm G) a * p * ((MulAut.toPerm G) a)⁻¹) *
      ((MulAut.toPerm G) a⁻¹)⁻¹ = p
    rw [map_inv]
    group

theorem holAffineImageInNormalizer :
    (holAffineRepresentation G).range ≤ (Subgroup.normalizer (HolLeftTranslations G : Set (Equiv.Perm G))) := by
  rintro _ ⟨u,rfl⟩
  exact (Subgroup.normalizer (HolLeftTranslations G : Set (Equiv.Perm G))).mul_mem
    (Subgroup.le_normalizer ⟨u.left,rfl⟩) (holAutNormalizesLeft G u.right)

/-- Proof A corrects the identity and then evaluates the conjugation relation twice. -/
theorem holAffineImageIsNormalizer :
    (holAffineRepresentation G).range = (Subgroup.normalizer (HolLeftTranslations G : Set (Equiv.Perm G))) := by
  apply le_antisymm (holAffineImageInNormalizer G)
  intro σ normalizes
  let l := holLeftTranslation G (σ 1)
  let τ := l⁻¹*σ
  have tauNorm : τ ∈ (Subgroup.normalizer (HolLeftTranslations G : Set (Equiv.Perm G))) :=
    (Subgroup.normalizer (HolLeftTranslations G : Set (Equiv.Perm G))).mul_mem
      ((Subgroup.normalizer (HolLeftTranslations G : Set (Equiv.Perm G))).inv_mem (Subgroup.le_normalizer ⟨σ 1,rfl⟩)) normalizes
  have tauFix : τ 1=1 := by
    change (l⁻¹*σ) 1=1
    rw [Equiv.Perm.mul_apply, ← map_inv, holLeftTranslationApply, inv_mul_cancel]
  have relation (g : G) : τ * holLeftTranslation G g = holLeftTranslation G (τ g) * τ := by
    obtain ⟨h,hh⟩ := (Subgroup.mem_normalizer_iff.mp tauNorm _).mp ⟨g,rfl⟩
    have split : τ * holLeftTranslation G g = holLeftTranslation G h * τ := by
      rw [hh]
      group
    have eq := congrArg (fun p : Equiv.Perm G => p 1) split
    simp only [Equiv.Perm.mul_apply, holLeftTranslationApply, tauFix, mul_one] at eq
    rwa [eq]
  let a : MulAut G := {
    toEquiv := τ
    map_mul' := fun g h => congrArg (fun p : Equiv.Perm G => p h) (relation g) }
  refine ⟨⟨σ 1,a⟩,?_⟩
  change l*(l⁻¹*σ)=σ
  exact mul_inv_cancel_left l σ

noncomputable def holomorphicNormalizerIso :
    HolomorphGroup G ≃* (Subgroup.normalizer (HolLeftTranslations G : Set (Equiv.Perm G))) :=
  (MonoidHom.ofInjective (holAffineRepresentationInjective G)).trans
    (MulEquiv.subgroupCongr (holAffineImageIsNormalizer G))

end Affine

end

section

section Normalizer

variable (G : Type*) [Group G]

abbrev HolLeftNormalizer := Subgroup.normalizer (HolLeftTranslations G : Set (Equiv.Perm G))
abbrev HolRightNormalizer := Subgroup.normalizer (HolRightTranslations G : Set (Equiv.Perm G))
abbrev HolLeftInNormalizer := (HolLeftTranslations G).subgroupOf (HolLeftNormalizer G)

def holLeftTranslationInNormalizer : G →* HolLeftNormalizer G :=
  (holLeftTranslation G).codRestrict _ (fun g => Subgroup.le_normalizer ⟨g,rfl⟩)

noncomputable def holLeftTranslationCoordinates : G ≃* HolLeftInNormalizer G :=
  MulEquiv.ofBijective ((holLeftTranslationInNormalizer G).codRestrict (HolLeftInNormalizer G)
      (fun g => show holLeftTranslation G g ∈ HolLeftTranslations G from ⟨g,rfl⟩))
    ⟨fun g h eq => holLeftTranslationInjective G
      (congrArg (fun x : HolLeftInNormalizer G => x.val.val) eq),fun ⟨⟨p,hp⟩,hp'⟩ => by
        obtain ⟨g,he⟩ := hp'
        exact ⟨g,Subtype.ext (Subtype.ext he)⟩⟩

private noncomputable def holTransportAut {A B : Type*} [Group A] [Group B] (e : A ≃* B) :
    MulAut B →* MulAut A where
  toFun b := (e.trans b).trans e.symm
  map_one' := MulEquiv.ext fun a => e.symm_apply_apply a
  map_mul' b c := MulEquiv.ext fun a => by
    change e.symm (b (c (e a)))=e.symm (b (e (e.symm (c (e a)))))
    rw [e.apply_symm_apply]

noncomputable def holConjugationOnTranslations : HolLeftNormalizer G →* MulAut G :=
  (holTransportAut (holLeftTranslationCoordinates G)).comp MulAut.conjNormal

theorem holConjugationOnTranslationsApply (σ : HolLeftNormalizer G) (g : G) :
    σ.val*holLeftTranslation G g*σ.val⁻¹ =
      holLeftTranslation G (holConjugationOnTranslations G σ g) := by
  let e := holLeftTranslationCoordinates G
  let t : HolLeftInNormalizer G := MulAut.conjNormal σ (e g)
  have he : e (e.symm t)=t := e.apply_symm_apply _
  exact (congrArg (fun x : HolLeftInNormalizer G => x.val.val) he).symm

theorem holConjugationActionKernel :
    (holConjugationOnTranslations G).ker = (HolRightTranslations G).subgroupOf (HolLeftNormalizer G) := by
  ext σ
  rw [← holLeftCentraliserByValue G]
  constructor
  · intro h
    change holConjugationOnTranslations G σ=1 at h
    change σ.val ∈ Subgroup.centralizer (HolLeftTranslations G : Set (Equiv.Perm G))
    apply Subgroup.mem_centralizer_iff.mpr
    rintro _ ⟨g,rfl⟩
    have he := holConjugationOnTranslationsApply G σ g
    rw [h] at he
    change σ.val * holLeftTranslation G g * σ.val⁻¹ = holLeftTranslation G g at he
    calc
      holLeftTranslation G g * σ.val = (σ.val * holLeftTranslation G g * σ.val⁻¹) * σ.val := by rw [he]
      _ = σ.val * holLeftTranslation G g := inv_mul_cancel_right _ _
  · intro h
    apply MulEquiv.ext
    intro g
    apply holLeftTranslationInjective G
    have comm := Subgroup.mem_centralizer_iff.mp h (holLeftTranslation G g) ⟨g,rfl⟩
    change holLeftTranslation G g * σ.val = σ.val * holLeftTranslation G g at comm
    rw [← holConjugationOnTranslationsApply, ← comm, mul_assoc, mul_inv_cancel, mul_one]
    rfl

/-- Proof B transports the conjugation action on the left regular subgroup back to G. -/
theorem holAffineImageIsNormalizerByConjugation :
    (holAffineRepresentation G).range = HolLeftNormalizer G := by
  apply le_antisymm (holAffineImageInNormalizer G)
  intro σ hσ
  let s : HolLeftNormalizer G := ⟨σ,hσ⟩
  let a := holConjugationOnTranslations G s
  let p := MulAut.toPerm G a
  have same (g : G) : σ*holLeftTranslation G g*σ⁻¹ = p*holLeftTranslation G g*p⁻¹ :=
    (holConjugationOnTranslationsApply G s g).trans (holAutConjugatesLeft G a g).symm
  have shifted : p⁻¹*σ ∈ Subgroup.centralizer (HolLeftTranslations G : Set (Equiv.Perm G)) := by
    apply Subgroup.mem_centralizer_iff.mpr
    rintro _ ⟨g,rfl⟩
    calc
      holLeftTranslation G g * (p⁻¹ * σ) =
          p⁻¹ * (p * holLeftTranslation G g * p⁻¹) * σ := by group
      _ = p⁻¹ * (σ * holLeftTranslation G g * σ⁻¹) * σ := by rw [same]
      _ = (p⁻¹ * σ) * holLeftTranslation G g := by group
  rw [holLeftCentraliserByValue G] at shifted
  obtain ⟨h,hh⟩ := shifted
  have σShift : σ = p * holRightTranslation G h := by rw [hh,mul_inv_cancel_left]
  refine ⟨⟨a h⁻¹,a * MulAut.conj h⟩,?_⟩
  change holLeftTranslation G (a h⁻¹) * MulAut.toPerm G (a * MulAut.conj h)=σ
  rw [σShift,holRightAsLeftInner G h,map_mul,← holAutConjugatesLeft G a h⁻¹]
  change (p * holLeftTranslation G h⁻¹ * p⁻¹) * (p * holInnerPermutation G h) =
    p * (holLeftTranslation G h⁻¹ * holInnerPermutation G h)
  group

end Normalizer

section Transport

variable {A B : Type*} [Group A] [Group B]

theorem holMapNormalizer (e : A ≃* B) (S : Subgroup A) :
    (Subgroup.normalizer (S : Set A)).map e.toMonoidHom = Subgroup.normalizer ((S.map e.toMonoidHom : Subgroup B) : Set B) := by
  ext x
  obtain ⟨y,rfl⟩ := e.surjective x
  rw [Subgroup.mem_map_equiv, e.symm_apply_apply, Subgroup.mem_normalizer_iff, Subgroup.mem_normalizer_iff]
  constructor
  · intro hy x
    obtain ⟨z,rfl⟩ := e.surjective x
    rw [← map_inv,← map_mul,← map_mul]
    simpa only [Subgroup.mem_map_equiv,e.symm_apply_apply] using hy z
  · intro hy z
    have he := hy (e z)
    rw [← map_inv,← map_mul,← map_mul] at he
    simpa only [Subgroup.mem_map_equiv,e.symm_apply_apply] using he

theorem holMapCentralizer (e : A ≃* B) (S : Subgroup A) :
    (Subgroup.centralizer (S : Set A)).map e.toMonoidHom = Subgroup.centralizer ((S.map e.toMonoidHom : Subgroup B) : Set B) := by
  ext x
  obtain ⟨y,rfl⟩ := e.surjective x
  rw [Subgroup.mem_map_equiv, e.symm_apply_apply, Subgroup.mem_centralizer_iff, Subgroup.mem_centralizer_iff]
  constructor
  · intro hy x hx
    obtain ⟨z,hz,he⟩ := Subgroup.mem_map.mp hx
    change e z=x at he
    subst x
    rw [← map_mul,← map_mul,hy z hz]
  · intro hy z hz
    exact e.injective (by simpa only [map_mul] using hy (e z) ⟨z,hz,rfl⟩)

end Transport

end

section

section RightNormalizer

variable (G : Type*) [Group G]

theorem holInversionCarriesLeftToRight (g : G) :
    MulAut.conj (Equiv.inv G) (holLeftTranslation G g)=holRightTranslation G g := by
  apply Equiv.ext
  intro x
  change (g*x⁻¹)⁻¹=x*g⁻¹
  rw [mul_inv_rev,inv_inv]

theorem holInversionCommutesWithAutomorphisms (a : MulAut G) :
    MulAut.conj (Equiv.inv G) (MulAut.toPerm G a)=MulAut.toPerm G a := by
  apply Equiv.ext
  intro x
  change (a x⁻¹)⁻¹=a x
  rw [map_inv,inv_inv]

theorem holInversionCarriesLeftSubgroupToRight :
    (HolLeftTranslations G).map (MulAut.conj (Equiv.inv G)).toMonoidHom = HolRightTranslations G := by
  ext q
  constructor
  · rintro ⟨_,⟨g,rfl⟩,rfl⟩
    exact ⟨g,(holInversionCarriesLeftToRight G g).symm⟩
  · rintro ⟨g,rfl⟩
    exact ⟨_,⟨g,rfl⟩,holInversionCarriesLeftToRight G g⟩

theorem holRightNormalizerMembership (q : Equiv.Perm G) :
    q ∈ HolRightNormalizer G ↔ ∃ (g : G) (a : MulAut G),
      holRightTranslation G g * MulAut.toPerm G a=q := by
  unfold HolRightNormalizer
  rw [← holInversionCarriesLeftSubgroupToRight G,← holMapNormalizer,
    ← holAffineImageIsNormalizer G]
  constructor
  · rintro ⟨_,⟨⟨g,a⟩,rfl⟩,he⟩
    refine ⟨g,a,?_⟩
    change MulAut.conj (Equiv.inv G) (holLeftTranslation G g * MulAut.toPerm G a)=q at he
    simpa only [map_mul,holInversionCarriesLeftToRight,holInversionCommutesWithAutomorphisms] using he
  · rintro ⟨g,a,rfl⟩
    refine ⟨holAffineRepresentation G ⟨g,a⟩,⟨_,rfl⟩,?_⟩
    change MulAut.conj (Equiv.inv G) (holLeftTranslation G g * MulAut.toPerm G a)=_
    rw [map_mul,holInversionCarriesLeftToRight,holInversionCommutesWithAutomorphisms]

theorem holNormalizerLeftEqRight : HolLeftNormalizer G=HolRightNormalizer G := by
  ext q
  constructor
  · intro h
    unfold HolLeftNormalizer at h
    rw [← holAffineImageIsNormalizer G] at h
    obtain ⟨⟨g,a⟩,rfl⟩ := h
    apply (holRightNormalizerMembership G _).mpr
    refine ⟨g⁻¹, MulAut.conj g * a,?_⟩
    rw [map_mul,← mul_assoc]
    change (holRightTranslation G g⁻¹ * holInnerPermutation G g) * MulAut.toPerm G a = _
    rw [← holLeftAsRightInner G g]
    rfl
  · intro h
    obtain ⟨g,a,rfl⟩ := (holRightNormalizerMembership G _).mp h
    unfold HolLeftNormalizer
    rw [← holAffineImageIsNormalizer G]
    refine ⟨⟨g⁻¹,MulAut.conj g*a⟩,?_⟩
    change holLeftTranslation G g⁻¹ * MulAut.toPerm G (MulAut.conj g*a)=_
    rw [map_mul,← mul_assoc]
    change (holLeftTranslation G g⁻¹ * holInnerPermutation G g) * MulAut.toPerm G a = _
    rw [← holRightAsLeftInner G g]

theorem holRightIntersectionWithAutomorphisms :
    HolRightTranslations G ⊓ HolAutomorphisms G=⊥ := by
  apply bot_unique
  rintro _ ⟨⟨g,rfl⟩,⟨a,he⟩⟩
  have hh := congrArg (fun p : Equiv.Perm G => p 1) he
  change a 1=1*g⁻¹ at hh
  rw [map_one,one_mul] at hh
  rw [← inv_inv g,← hh,inv_one,map_one]
  exact Subgroup.one_mem _

open Arche.Lessons.Products.InternalSemidirectProducts

abbrev HolAutInNormalizer := (HolAutomorphisms G).subgroupOf (HolLeftNormalizer G)
abbrev HolRightInNormalizer := (HolRightTranslations G).subgroupOf (HolLeftNormalizer G)

theorem holLeftNormalizerSemidirect :
    (HolLeftInNormalizer G).Normal ∧
      HolLeftInNormalizer G ⊓ HolAutInNormalizer G=⊥ ∧
      internalFactorises (HolLeftInNormalizer G) (HolAutInNormalizer G) := by
  refine ⟨inferInstance,?_,?_⟩
  · apply bot_unique
    rintro ⟨σ,_⟩ ⟨hleft,haut⟩
    obtain ⟨g,hg⟩ := hleft
    obtain ⟨a,ha⟩ := haut
    change holLeftTranslation G g=σ at hg
    change MulAut.toPerm G a=σ at ha
    have he := congrArg (fun p : Equiv.Perm G => p 1) (hg.trans ha.symm)
    change g*1=a 1 at he
    rw [mul_one,map_one] at he
    exact Subgroup.mem_bot.mpr (Subtype.ext (hg.symm.trans (by rw [he,map_one]; rfl)))
  · intro q
    have hq : q.val ∈ (holAffineRepresentation G).range := holAffineImageIsNormalizer G ▸ q.property
    obtain ⟨⟨g,a⟩,he⟩ := hq
    have lmem : holLeftTranslation G g ∈ HolLeftNormalizer G := Subgroup.le_normalizer ⟨g,rfl⟩
    have amem : MulAut.toPerm G a ∈ HolLeftNormalizer G := holAutNormalizesLeft G a
    exact ⟨⟨⟨_,lmem⟩,⟨g,rfl⟩⟩,⟨⟨_,amem⟩,⟨a,rfl⟩⟩,Subtype.ext he⟩

theorem holRightNormalizerSemidirect :
    (HolRightInNormalizer G).Normal ∧
      HolRightInNormalizer G ⊓ HolAutInNormalizer G=⊥ ∧
      internalFactorises (HolRightInNormalizer G) (HolAutInNormalizer G) := by
  refine ⟨?_,?_,?_⟩
  · unfold HolRightInNormalizer
    rw [holNormalizerLeftEqRight]
    infer_instance
  · apply bot_unique
    intro q hq
    have both : q.val ∈ HolRightTranslations G ⊓ HolAutomorphisms G := ⟨hq.1,hq.2⟩
    rw [holRightIntersectionWithAutomorphisms,Subgroup.mem_bot] at both
    exact Subgroup.mem_bot.mpr (Subtype.ext both)
  · intro q
    have hq : q.val ∈ HolRightNormalizer G := holNormalizerLeftEqRight G ▸ q.property
    obtain ⟨g,a,he⟩ := (holRightNormalizerMembership G q.val).mp hq
    have rmem : holRightTranslation G g ∈ HolLeftNormalizer G := by
      rw [holNormalizerLeftEqRight]
      exact Subgroup.le_normalizer ⟨g,rfl⟩
    have amem : MulAut.toPerm G a ∈ HolLeftNormalizer G := holAutNormalizesLeft G a
    exact ⟨⟨⟨_,rmem⟩,⟨g,rfl⟩⟩,⟨⟨_,amem⟩,⟨a,rfl⟩⟩,Subtype.ext he⟩

end RightNormalizer

end

section

open Arche.Lessons.Homomorphisms.Automorphisms
open Arche.Lessons.Products.SemidirectProducts

section Product

variable (G : Type*) [Group G]

def holTwoTranslations : G × G →* Equiv.Perm G where
  toFun p := holLeftTranslation G p.1 * holRightTranslation G p.2
  map_one' := by change holLeftTranslation G 1 * holRightTranslation G 1=1; simp
  map_mul' p q := by
    change holLeftTranslation G (p.1*q.1) * holRightTranslation G (p.2*q.2) =
      (holLeftTranslation G p.1 * holRightTranslation G p.2) *
        (holLeftTranslation G q.1 * holRightTranslation G q.2)
    calc
      _ = holLeftTranslation G p.1 * (holLeftTranslation G q.1 * holRightTranslation G p.2) *
          holRightTranslation G q.2 := by rw [map_mul,map_mul]; simp only [mul_assoc]
      _ = _ := by
        rw [(holLeftRightCommute G q.1 p.2).eq]
        simp only [mul_assoc]

theorem holTwoTranslationsApply (g h x : G) : holTwoTranslations G (g,h) x=g*x*h⁻¹ :=
  (mul_assoc g x h⁻¹).symm

def holDiagonalCentre : Subgroup (G × G) where
  carrier := {p | p.1=p.2 ∧ p.1 ∈ Subgroup.center G}
  one_mem' := ⟨rfl,(Subgroup.center G).one_mem⟩
  mul_mem' {_ _} hp hq :=
    ⟨congrArg₂ (· * ·) hp.1 hq.1,(Subgroup.center G).mul_mem hp.2 hq.2⟩
  inv_mem' {_} hp :=
    ⟨congrArg Inv.inv hp.1,(Subgroup.center G).inv_mem hp.2⟩

theorem holTwoTranslationsKernel : (holTwoTranslations G).ker = holDiagonalCentre G := by
  ext p
  obtain ⟨g,h⟩ := p
  constructor
  · intro hm
    have eq : holTwoTranslations G (g,h)=1 := hm
    have val := congrArg (fun σ : Equiv.Perm G => σ 1) eq
    rw [holTwoTranslationsApply, mul_one] at val
    have gh : g=h := mul_inv_eq_one.mp val
    refine ⟨gh, Subgroup.mem_center_iff.mpr (fun x => ?_)⟩
    have vx := congrArg (fun σ : Equiv.Perm G => σ x) eq
    rw [holTwoTranslationsApply, ← gh] at vx
    exact ((mul_inv_eq_iff_eq_mul).mp vx).symm
  · rintro ⟨he,hcentral⟩
    change g=h at he
    subst h
    change holTwoTranslations G (g,g)=1
    apply Equiv.ext
    intro x
    rw [holTwoTranslationsApply, ← Subgroup.mem_center_iff.mp hcentral x, mul_assoc,
      mul_inv_cancel, mul_one]
    rfl

instance holDiagonalCentreNormal : (holDiagonalCentre G).Normal :=
  holTwoTranslationsKernel G ▸ (inferInstance : (holTwoTranslations G).ker.Normal)

noncomputable def holTwoTranslationsImageIso :
    (G × G) ⧸ holDiagonalCentre G ≃* (holTwoTranslations G).range :=
  (QuotientGroup.quotientMulEquivOfEq (holTwoTranslationsKernel G).symm).trans
    (QuotientGroup.quotientKerEquivRange (holTwoTranslations G))

private def holCentreToDiagonal : Subgroup.center G ≃* holDiagonalCentre G where
  toFun g := ⟨(g,g),rfl,g.property⟩
  invFun p := ⟨p.val.1,p.property.2⟩
  left_inv _ := rfl
  right_inv p := Subtype.ext (Prod.ext rfl p.property.1)
  map_mul' _ _ := rfl

theorem holTwoTranslationsCard [Finite G] :
    Nat.card (holTwoTranslations G).range = Nat.card G ^ 2 / Nat.card (Subgroup.center G) := by
  have formula := (holDiagonalCentre G).index_mul_card
  have hz : Nat.card (holDiagonalCentre G)=Nat.card (Subgroup.center G) :=
    (Nat.card_congr (holCentreToDiagonal G).toEquiv).symm
  rw [← Nat.card_congr (holTwoTranslationsImageIso G).toEquiv]
  change (holDiagonalCentre G).index = _
  rw [pow_two, ← Nat.card_prod, ← formula, hz, Nat.mul_div_cancel _ Nat.card_pos]

theorem holTwoTranslationsLeftInner (g h : G) :
    holTwoTranslations G (g,h)=holAffineRepresentation G
      (⟨g*h⁻¹,MulAut.conj h⟩ : HolomorphGroup G) := by
  apply Equiv.ext
  intro x
  rw [holTwoTranslationsApply,holAffineApply]
  change g*x*h⁻¹=(g*h⁻¹)*(h*x*h⁻¹)
  group

theorem holTwoTranslationsRightInner (g h : G) :
    holTwoTranslations G (g,h)=holRightTranslation G (h*g⁻¹)*holInnerPermutation G g := by
  rw [holInnerAsLeftRight, ← mul_assoc, (holLeftRightCommute G g (h*g⁻¹)).symm.eq,
    mul_assoc, ← map_mul, inv_mul_cancel_right]
  rfl

def holProjectionToOuter : HolomorphGroup G →* outerAutomorphisms G :=
  (QuotientGroup.mk' (innerAutomorphisms G)).comp SemidirectProduct.rightHom

theorem holProjectionToOuterSurjective : Function.Surjective (holProjectionToOuter G) := by
  intro q
  obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective (innerAutomorphisms G) q
  exact ⟨⟨1,a⟩,rfl⟩

theorem holImageProjectionToOuterKernel :
    (holProjectionToOuter G).ker.map (holAffineRepresentation G) = (holTwoTranslations G).range := by
  ext σ
  constructor
  · rintro ⟨u,hu,rfl⟩
    have hh : u.right ∈ innerAutomorphisms G := (QuotientGroup.eq_one_iff _).mp hu
    obtain ⟨h,hh⟩ := hh
    refine ⟨(u.left*h,h),?_⟩
    rw [holTwoTranslationsLeftInner,mul_inv_cancel_right]
    have hc : MulAut.conj h=u.right := by
      rw [← hh]
      apply MulEquiv.ext
      intro x
      rfl
    exact congrArg (holAffineRepresentation G) (SemidirectProduct.ext rfl hc)
  · rintro ⟨⟨g,h⟩,rfl⟩
    refine ⟨⟨g*h⁻¹,MulAut.conj h⟩,?_,?_⟩
    · change QuotientGroup.mk (s := innerAutomorphisms G) (MulAut.conj h)=1
      exact (QuotientGroup.eq_one_iff (N := innerAutomorphisms G) (MulAut.conj h)).mpr ⟨h,MulEquiv.ext (fun _ => rfl)⟩
    · exact (holTwoTranslationsLeftInner G g h).symm

noncomputable def holQuotientByTranslations :
    (HolomorphGroup G ⧸ (holProjectionToOuter G).ker) ≃* outerAutomorphisms G :=
  QuotientGroup.quotientKerEquivOfSurjective (holProjectionToOuter G) (holProjectionToOuterSurjective G)

end Product

end

section

section CosetCentralizer

variable {G : Type*} [Group G] (H : Subgroup G)

local notation "Q" => G ⧸ H
local notation "A" => Subgroup.normalizer (H : Set G)

private def holCosetLeft : G →* Equiv.Perm Q := MulAction.toPermHom G Q

private def holCosetRightMap (g : A) : Q → Q :=
  Quotient.map' (fun x : G => x*g.val⁻¹) (fun x y eq => by
    apply QuotientGroup.leftRel_apply.mpr
    rw [mul_inv_rev,inv_inv]
    have h := (Subgroup.mem_normalizer_iff.mp g.property (x⁻¹*y)).mp
      (QuotientGroup.leftRel_apply.mp eq)
    convert h using 1
    group)

private def holCosetRightPerm (g : A) : Equiv.Perm Q where
  toFun := holCosetRightMap H g
  invFun := holCosetRightMap H g⁻¹
  left_inv q := Quotient.inductionOn' q fun x => by
    change (QuotientGroup.mk (x*g.val⁻¹*(g.val⁻¹)⁻¹) : Q)=QuotientGroup.mk x
    rw [inv_inv,inv_mul_cancel_right]
  right_inv q := Quotient.inductionOn' q fun x => by
    change (QuotientGroup.mk (x*(g.val⁻¹)⁻¹*g.val⁻¹) : Q)=QuotientGroup.mk x
    rw [inv_inv,mul_inv_cancel_right]

private def holCosetRight : A →* Equiv.Perm Q where
  toFun := holCosetRightPerm H
  map_one' := Equiv.ext fun q => Quotient.inductionOn' q fun x => by
    change (QuotientGroup.mk (x*(1 : G)⁻¹) : Q)=QuotientGroup.mk x
    rw [inv_one,mul_one]
  map_mul' g h := Equiv.ext fun q => Quotient.inductionOn' q fun x => by
    change (QuotientGroup.mk (x*(g.val*h.val)⁻¹) : Q)=QuotientGroup.mk (x*h.val⁻¹*g.val⁻¹)
    rw [mul_inv_rev,mul_assoc]

private theorem holCosetLeftApply (g x : G) :
    holCosetLeft H g (QuotientGroup.mk x) = QuotientGroup.mk (g*x) := rfl

private theorem holCosetRightApply (g : A) (x : G) :
    holCosetRight H g (QuotientGroup.mk x) = QuotientGroup.mk (x*g.val⁻¹) := rfl

private theorem holCosetLeftRightCommute (g : G) (k : A) :
    Commute (holCosetLeft H g) (holCosetRight H k) := by
  apply Equiv.ext
  intro q
  refine Quotient.inductionOn' q ?_
  intro x
  simp only [Equiv.Perm.mul_apply,holCosetLeftApply,holCosetRightApply,mul_assoc]

private theorem holCosetEqualStabiliserImpliesNormalizer (k : G)
    (stab : ∀ g : G, holCosetLeft H g (QuotientGroup.mk 1)=QuotientGroup.mk 1 ↔
      holCosetLeft H g (QuotientGroup.mk k)=QuotientGroup.mk k) : k∈A := by
  apply Subgroup.mem_normalizer_iff''.mpr
  intro g
  have he := stab g
  simp only [holCosetLeftApply,mul_one] at he
  have before : ((QuotientGroup.mk g : Q)=QuotientGroup.mk 1) ↔ g∈H := by
    rw [eq_comm,QuotientGroup.eq,inv_one,one_mul]
  have after : ((QuotientGroup.mk (g*k) : Q)=QuotientGroup.mk k) ↔ k⁻¹*g*k∈H := by
    rw [eq_comm,QuotientGroup.eq,mul_assoc]
  exact before.symm.trans (he.trans after)

private theorem holCosetRightImageIsCentralizer :
    (holCosetRight H).range =
      Subgroup.centralizer ((holCosetLeft H).range : Set (Equiv.Perm Q)) := by
  apply le_antisymm
  · rintro _ ⟨k,rfl⟩
    apply Subgroup.mem_centralizer_iff.mpr
    rintro _ ⟨g,rfl⟩
    exact (holCosetLeftRightCommute H g k).eq
  · intro q hq
    obtain ⟨k, hk⟩ := Quotient.exists_rep (q (QuotientGroup.mk 1))
    change (QuotientGroup.mk k : Q)=q (QuotientGroup.mk 1) at hk
    have same (g : G) : holCosetLeft H g (q (QuotientGroup.mk 1))=
        q (holCosetLeft H g (QuotientGroup.mk 1)) :=
      congrArg (fun p : Equiv.Perm Q => p (QuotientGroup.mk 1))
        (Subgroup.mem_centralizer_iff.mp hq (holCosetLeft H g) ⟨g,rfl⟩)
    have stab : ∀ g : G, holCosetLeft H g (QuotientGroup.mk 1)=QuotientGroup.mk 1 ↔
        holCosetLeft H g (QuotientGroup.mk k)=QuotientGroup.mk k := by
      intro g
      rw [hk,same,q.injective.eq_iff]
    let m : A := ⟨k,holCosetEqualStabiliserImpliesNormalizer H k stab⟩
    refine ⟨m⁻¹,?_⟩
    apply Equiv.ext
    intro x
    refine Quotient.inductionOn' x ?_
    intro g
    have hg := same g
    rw [holCosetLeftApply,mul_one,← hk,holCosetLeftApply] at hg
    rw [holCosetRightApply,Subgroup.coe_inv,inv_inv]
    exact hg

private theorem holCosetRightKernel :
    (holCosetRight H).ker=H.subgroupOf A := by
  ext k
  constructor
  · intro hk
    have he : holCosetRight H k=1 := hk
    have atBase := congrArg (fun q : Equiv.Perm Q => q (QuotientGroup.mk 1)) he
    change (QuotientGroup.mk (1*k.val⁻¹) : Q)=QuotientGroup.mk 1 at atBase
    rw [one_mul,eq_comm,QuotientGroup.eq,inv_one,one_mul,
      H.inv_mem_iff] at atBase
    exact atBase
  · intro hk
    apply Equiv.ext
    intro x
    refine Quotient.inductionOn' x ?_
    intro g
    rw [holCosetRightApply]
    change (QuotientGroup.mk (g*k.val⁻¹) : Q)=QuotientGroup.mk g
    rw [eq_comm,QuotientGroup.eq,inv_mul_cancel_left]
    exact H.inv_mem hk

noncomputable def holCosetCentralizerIso :
    (A ⧸ H.subgroupOf A) ≃*
      Subgroup.centralizer ((holCosetLeft H).range : Set (Equiv.Perm Q)) :=
  (QuotientGroup.quotientMulEquivOfEq (holCosetRightKernel H).symm).trans
    ((QuotientGroup.quotientKerEquivRange (holCosetRight H)).trans
      (MulEquiv.subgroupCongr (holCosetRightImageIsCentralizer H)))

end CosetCentralizer

end

section

open Arche.Lessons.Products.SemidirectProducts

section Centre

variable (G : Type*) [Group G]

def holFixedByAllAutomorphisms : Subgroup G where
  carrier := {g | ∀ a : MulAut G, a g=g}
  one_mem' := map_one
  mul_mem' {g h} hg hh a := by rw [map_mul,hg a,hh a]
  inv_mem' {g} hg a := by rw [map_inv,hg a]

theorem holFixedByAllAutomorphismsCentral :
    holFixedByAllAutomorphisms G ≤ Subgroup.center G := by
  intro g hg
  apply Subgroup.mem_center_iff.mpr
  intro x
  have he : x*g*x⁻¹=g := hg (MulAut.conj x)
  exact (mul_inv_eq_iff_eq_mul).mp he

/-- Proof A tests the three conditions for a central semidirect pair. -/
theorem holCentreByFactors (u : HolomorphGroup G) :
    u ∈ Subgroup.center (HolomorphGroup G) ↔
      u.left ∈ holFixedByAllAutomorphisms G ∧ u.right=1 := by
  rw [semidirectCentreByTestingFactors]
  unfold semidirectCentreConditions
  constructor
  · rintro ⟨_,hfixed,hact⟩
    refine ⟨hfixed,MulEquiv.ext (fun x => ?_)⟩
    have hc := Subgroup.mem_center_iff.mp
      (holFixedByAllAutomorphismsCentral G hfixed) x
    have ha : u.right x=u.left⁻¹*x*u.left := hact x
    change u.right x=x
    rw [ha,mul_assoc,hc,inv_mul_cancel_left]
  · rintro ⟨hfixed,ha⟩
    refine ⟨ha ▸ (Subgroup.center (MulAut G)).one_mem,hfixed,fun x => ?_⟩
    change u.right x=u.left⁻¹*x*u.left
    have hc := Subgroup.mem_center_iff.mp
      (holFixedByAllAutomorphismsCentral G hfixed) x
    rw [ha,mul_assoc,hc,inv_mul_cancel_left]
    rfl

private theorem holAffineLeft (g : G) :
    holAffineRepresentation G (⟨g,1⟩ : HolomorphGroup G)=holLeftTranslation G g := by
  ext x
  rfl

private theorem holAffineAut (a : MulAut G) :
    holAffineRepresentation G (⟨1,a⟩ : HolomorphGroup G)=MulAut.toPerm G a := by
  ext x
  rw [holAffineApply]
  exact one_mul _

/-- Proof B first locates the permutation in the right regular subgroup. -/
theorem holCentreByRegularCentraliser (u : HolomorphGroup G) :
    u ∈ Subgroup.center (HolomorphGroup G) ↔
      u.left ∈ holFixedByAllAutomorphisms G ∧ u.right=1 := by
  let θ := holAffineRepresentation G
  constructor
  · intro hu
    have central := Subgroup.mem_center_iff.mp hu
    have hc : θ u ∈ Subgroup.centralizer (HolLeftTranslations G : Set (Equiv.Perm G)) := by
      apply Subgroup.mem_centralizer_iff.mpr
      rintro _ ⟨x,rfl⟩
      have he := congrArg θ (central ⟨x,1⟩)
      simpa only [θ,map_mul,holAffineLeft] using he
    rw [holLeftCentraliserByValue G] at hc
    obtain ⟨h,hh⟩ := hc
    have hfixed : h ∈ holFixedByAllAutomorphisms G := by
      intro a
      apply holRightTranslationInjective G
      have he := congrArg θ (central ⟨1,a⟩)
      simp only [map_mul, θ, holAffineAut] at he
      rw [← holAutConjugatesRight,hh, he, mul_assoc, mul_inv_cancel, mul_one]
    have hcentre := holFixedByAllAutomorphismsCentral G hfixed
    have leftEq : holLeftTranslation G h⁻¹=holRightTranslation G h := by
      ext x
      rw [holLeftTranslationApply,holRightTranslationApply]
      exact (Subgroup.mem_center_iff.mp ((Subgroup.center G).inv_mem hcentre) x).symm
    have ee : (⟨h⁻¹,1⟩ : HolomorphGroup G)=u :=
      holAffineRepresentationInjective G ((holAffineLeft G h⁻¹).trans (leftEq.trans hh))
    refine ⟨?_,?_⟩
    · rw [← ee]
      exact (holFixedByAllAutomorphisms G).inv_mem hfixed
    · rw [← ee]
  · rintro ⟨hfixed,hRight⟩
    have hl : θ u=holLeftTranslation G u.left := by
      have he : u=(⟨u.left,1⟩ : HolomorphGroup G) := SemidirectProduct.ext rfl hRight
      change holAffineRepresentation G u=holLeftTranslation G u.left
      exact (congrArg (holAffineRepresentation G) he).trans (holAffineLeft G u.left)
    apply Subgroup.mem_center_iff.mpr
    intro v
    apply holAffineRepresentationInjective G
    have leftComm : holLeftTranslation G v.left * holLeftTranslation G u.left =
        holLeftTranslation G u.left * holLeftTranslation G v.left := by
      rw [← map_mul,← map_mul,
        Subgroup.mem_center_iff.mp (holFixedByAllAutomorphismsCentral G hfixed) v.left]
    have aComm : MulAut.toPerm G v.right * holLeftTranslation G u.left =
        holLeftTranslation G u.left * MulAut.toPerm G v.right := by
      apply (mul_inv_eq_iff_eq_mul).mp
      rw [holAutConjugatesLeft, hfixed v.right]
    rw [map_mul,map_mul]
    change θ v * θ u=θ u * θ v
    rw [hl]
    change (holLeftTranslation G v.left * MulAut.toPerm G v.right) * holLeftTranslation G u.left =
      holLeftTranslation G u.left * (holLeftTranslation G v.left * MulAut.toPerm G v.right)
    rw [mul_assoc, aComm, ← mul_assoc, leftComm, mul_assoc]

end Centre

end

section

section Characteristic

variable (G : Type*) [Group G]

abbrev holBaseInclusion : G →* HolomorphGroup G := SemidirectProduct.inl

theorem holExplicitConjugation (u : HolomorphGroup G) (g : G) :
    u * holBaseInclusion G g * u⁻¹ =
      holBaseInclusion G ((MulAut.conj u.left * u.right) g) := by
  apply SemidirectProduct.ext
  · change (u.left*u.right g) * (u.right*1) (u.right.symm u.left⁻¹) =
      u.left*u.right g*u.left⁻¹
    rw [mul_one,u.right.apply_symm_apply]
  · change u.right*1*u.right⁻¹=1
    rw [mul_one,mul_inv_cancel]

theorem holAutomorphismsBecomeInner (a : MulAut G) (g : G) :
    (⟨1,a⟩ : HolomorphGroup G) * holBaseInclusion G g * (⟨1,a⟩ : HolomorphGroup G)⁻¹ =
      holBaseInclusion G (a g) := by
  rw [holExplicitConjugation]
  change holBaseInclusion G ((MulAut.conj (1 : G)*a) g)=_
  rw [map_one,one_mul]

private theorem holBaseInclusionInjective : Function.Injective (holBaseInclusion G) :=
  fun _ _ he => congrArg SemidirectProduct.left he

theorem holImageCharacteristicIffNormal (K : Subgroup G) :
    (K.map (holBaseInclusion G)).Normal ↔ K.Characteristic := by
  constructor
  · intro normal
    rw [Subgroup.characteristic_iff_map_eq]
    intro a
    have incl (f : MulAut G) : K.map f.toMonoidHom ≤ K := by
      rintro _ ⟨k,hk,rfl⟩
      have hh := normal.conj_mem _ (show holBaseInclusion G k∈K.map (holBaseInclusion G) from ⟨k,hk,rfl⟩)
        (⟨1,f⟩ : HolomorphGroup G)
      rw [holAutomorphismsBecomeInner] at hh
      obtain ⟨l,hl,e⟩ := hh
      exact holBaseInclusionInjective G e ▸ hl
    apply le_antisymm (incl a)
    intro k hk
    exact ⟨a.symm k,incl a.symm ⟨k,hk,rfl⟩,a.apply_symm_apply k⟩
  · intro h
    have maps (a : MulAut G) : K.map a.toMonoidHom = K :=
      (Subgroup.characteristic_iff_map_eq.mp h) a
    let : K.Characteristic := h
    have normal : K.Normal := inferInstance
    constructor
    rintro _ ⟨k,hk,rfl⟩ u
    rw [holExplicitConjugation]
    have bIn : u.right k ∈ K := (maps u.right) ▸ (show u.right k∈K.map u.right.toMonoidHom from ⟨k,hk,rfl⟩)
    exact ⟨_,normal.conj_mem _ bIn u.left,rfl⟩

theorem holBaseConjugacyClassIsAutomorphismOrbit (g : G) :
    conjugatesOf (holBaseInclusion G g) = Set.range (fun a : MulAut G => holBaseInclusion G (a g)) := by
  ext h
  constructor
  · intro hm
    obtain ⟨u,he'⟩ := isConj_iff.mp hm
    rw [holExplicitConjugation] at he'
    exact ⟨MulAut.conj u.left*u.right,he'⟩
  · rintro ⟨a,rfl⟩
    exact isConj_iff.mpr ⟨⟨1,a⟩,holAutomorphismsBecomeInner G a g⟩

end Characteristic

end

section

open Arche.Lessons.Homomorphisms.Automorphisms
open Arche.Lessons.Products.InternalDirectProduct
open Arche.Lessons.Products.InternalSemidirectProducts
open Arche.Lessons.Products.SemidirectProducts

section Complete

variable (G : Type*) [Group G]

/-- Proof A maps a pair to its product of left and right translations. -/
noncomputable def holCompleteByTwoTranslations
    (centreless : Subgroup.center G=⊥) (allInner : Function.Surjective (MulAut.conj : G →* MulAut G)) :
    G × G ≃* HolomorphGroup G := by
  let ψ := holTwoTranslations G
  have lands : ∀ p : G × G, ψ p ∈ HolLeftNormalizer G := by
    rintro ⟨g,h⟩
    rw [holTwoTranslationsLeftInner]
    exact holAffineImageInNormalizer G ⟨_,rfl⟩
  let ψ' := ψ.codRestrict _ lands
  have inj : Function.Injective ψ' := by
    suffices Function.Injective ψ from fun x y e => this (congrArg Subtype.val e)
    rw [← MonoidHom.ker_eq_bot_iff, holTwoTranslationsKernel]
    apply bot_unique
    rintro ⟨g,h⟩ ⟨he,hz⟩
    change g=h at he
    change g ∈ Subgroup.center G at hz
    rw [centreless,Subgroup.mem_bot] at hz
    exact Subgroup.mem_bot.mpr (Prod.ext hz (he.symm.trans hz))
  have onto : Function.Surjective ψ' := by
    intro q
    obtain ⟨u,he⟩ := (holomorphicNormalizerIso G).surjective q
    obtain ⟨h,hh⟩ := allInner u.right
    refine ⟨(u.left*h,h),Subtype.ext ?_⟩
    change holTwoTranslations G (u.left*h,h)=q.val
    rw [holTwoTranslationsLeftInner, mul_inv_cancel_right]
    have hu : (⟨u.left,MulAut.conj h⟩ : HolomorphGroup G)=u := SemidirectProduct.ext rfl hh
    exact (congrArg (holAffineRepresentation G) hu).trans (congrArg Subtype.val he)
  exact (MulEquiv.ofBijective ψ' ⟨inj,onto⟩).trans (holomorphicNormalizerIso G).symm

theorem holCompleteByTwoTranslationsApply
    (centreless : Subgroup.center G=⊥) (allInner : Function.Surjective (MulAut.conj : G →* MulAut G))
    (g h : G) : holCompleteByTwoTranslations G centreless allInner (g,h) =
      (⟨g*h⁻¹,MulAut.conj h⟩ : HolomorphGroup G) := by
  apply holAffineRepresentationInjective G
  change ((holomorphicNormalizerIso G) ((holomorphicNormalizerIso G).symm
    ⟨holTwoTranslations G (g,h),_⟩)).val=_
  rw [MulEquiv.apply_symm_apply]
  exact holTwoTranslationsLeftInner G g h

end Complete

section CompleteNormalSubgroup

variable {H : Type*} [Group H] (M : Subgroup H) [M.Normal]

local notation "C" => Subgroup.centralizer (M : Set H)

omit [M.Normal] in
theorem holCompleteSubgroupInterCentralizer
    (centreless : Subgroup.center M=⊥) : M ⊓ C=⊥ := by
  apply bot_unique
  intro u hu
  let m : M := ⟨u,hu.1⟩
  have cen : m ∈ Subgroup.center M := Subgroup.mem_center_iff.mpr fun k =>
    Subtype.ext (Subgroup.mem_centralizer_iff.mp hu.2 k.val k.property)
  rw [centreless,Subgroup.mem_bot] at cen
  exact Subgroup.mem_bot.mpr (congrArg Subtype.val cen)

theorem holCompleteSubgroupCentralizerNormal : (C).Normal := by
  constructor
  intro w hw u
  apply Subgroup.mem_centralizer_iff.mpr
  intro m hm
  let v := u⁻¹*m*u
  have hv : v∈M := by
    change u⁻¹*m*u∈M
    simpa only [inv_inv] using (inferInstance : M.Normal).conj_mem m hm u⁻¹
  have comm := Subgroup.mem_centralizer_iff.mp hw v hv
  calc
    m * (u*w*u⁻¹) = u*(v*w)*u⁻¹ := by dsimp [v]; group
    _ = u*(w*v)*u⁻¹ := by rw [comm]
    _ = (u*w*u⁻¹)*m := by dsimp [v]; group

theorem holCompleteSubgroupFactors
    (allInner : Function.Surjective (MulAut.conj : M →* MulAut M)) :
    internalFactorises M C := by
  intro u
  obtain ⟨n,inner⟩ := allInner (MulAut.conjNormal u)
  have he (m : M) : n.val*m.val*n.val⁻¹=u*m.val*u⁻¹ :=
    congrArg (fun a : MulAut M => (a m).val) inner
  refine ⟨n,⟨n.val⁻¹*u,?_⟩,mul_inv_cancel_left n.val u⟩
  apply Subgroup.mem_centralizer_iff.mpr
  intro m hm
  calc
    m*(n.val⁻¹*u) = n.val⁻¹*(n.val*m*n.val⁻¹)*u := by group
    _ = n.val⁻¹*(u*m*u⁻¹)*u := by rw [he ⟨m,hm⟩]
    _ = (n.val⁻¹*u)*m := by group

/-- Proof B removes the inner automorphism induced on the complete normal subgroup. -/
noncomputable def holCompleteNormalSubgroupDirectFactor
    (centreless : Subgroup.center M=⊥)
    (allInner : Function.Surjective (MulAut.conj : M →* MulAut M)) : M × C ≃* H :=
  letI : (C).Normal := holCompleteSubgroupCentralizerNormal M
  internalIsoByMultiplication M C (holCompleteSubgroupInterCentralizer M centreless)
    ((Arche.Lessons.Products.InternalSemidirectProducts.internalFactorisesIffFullProduct M C).mp
      (holCompleteSubgroupFactors M allInner))

end CompleteNormalSubgroup

end

section

open Arche.Lessons.Products.SemidirectProducts
open Arche.Lessons.Products.InternalSemidirectProducts
open Arche.Lessons.Products.InternalDirectProduct
open Arche.Lessons.Homomorphisms.Automorphisms

section CompleteApplication

variable (G : Type*) [Group G]

private abbrev holCompleteBase (G : Type*) [Group G] := (holBaseInclusion G).range

local notation "M" => holCompleteBase G
local notation "C" => Subgroup.centralizer (M : Set (HolomorphGroup G))

private noncomputable def holCompleteBaseIso : G ≃* M :=
  MonoidHom.ofInjective (fun _ _ h => congrArg SemidirectProduct.left h)

private instance holCompleteBaseNormal : (M).Normal :=
  semidirectBaseNormal (MonoidHom.id (MulAut G))

private theorem holCompleteBaseCentre (centreless : Subgroup.center G=⊥) :
    Subgroup.center M=⊥ := by
  let e := holCompleteBaseIso G
  apply bot_unique
  intro m hm
  have HC : e.symm m∈Subgroup.center G := by
    apply Subgroup.mem_center_iff.mpr
    intro x
    apply e.injective
    rw [map_mul,map_mul,e.apply_symm_apply]
    exact Subgroup.mem_center_iff.mp hm (e x)
  rw [centreless,Subgroup.mem_bot] at HC
  exact Subgroup.mem_bot.mpr ((e.apply_symm_apply m).symm.trans
    ((congrArg e HC).trans e.map_one))

private theorem holCompleteBaseAllInner (allInner : Function.Surjective (MulAut.conj : G →* MulAut G)) :
    Function.Surjective (MulAut.conj : M →* MulAut M) := by
  let e := holCompleteBaseIso G
  intro σ
  obtain ⟨g,he⟩ := allInner ((e.trans σ).trans e.symm)
  refine ⟨e g,MulEquiv.ext (fun m => ?_)⟩
  have he' := congrArg (fun a : MulAut G => a (e.symm m)) he
  change g*e.symm m*g⁻¹=e.symm (σ (e (e.symm m))) at he'
  rw [e.apply_symm_apply] at he'
  have next := congrArg e he'
  rw [map_mul,map_mul,map_inv,e.apply_symm_apply,e.apply_symm_apply] at next
  exact next

/-- Apply the complete normal subgroup proof, then identify the second factor by its quotient. -/
noncomputable def holCompleteByNormalSubgroup
    (centreless : Subgroup.center G=⊥) (allInner : Function.Surjective (MulAut.conj : G →* MulAut G)) :
    HolomorphGroup G ≃* G × G := by
  letI : (C).Normal := holCompleteSubgroupCentralizerNormal M
  let e₁ := holCompleteBaseIso G
  have hcentre := holCompleteBaseCentre G centreless
  have hinner := holCompleteBaseAllInner G allInner
  let identified := holCompleteNormalSubgroupDirectFactor M hcentre hinner
  let e₂ := factorQuotientByProjection M C (holCompleteSubgroupInterCentralizer M hcentre)
    ((internalFactorisesIffFullProduct M C).mp (holCompleteSubgroupFactors M hinner))
  let q := semidirectQuotientByBase (MonoidHom.id (MulAut G))
  have top : innerAutomorphisms G=⊤ := by
    apply top_unique
    intro a _
    obtain ⟨g,he⟩ := allInner a
    exact ⟨g,(MulEquiv.ext (fun _ => rfl) : conjugationHom G g=MulAut.conj g).trans he⟩
  let a := (innerIsoOnCentrelessGroup centreless).trans
    ((MulEquiv.subgroupCongr top).trans Subgroup.topEquiv)
  exact identified.symm.trans (e₁.symm.prodCongr (e₂.symm.trans (q.trans a.symm)))

end CompleteApplication

end

section

section Regular

variable {X : Type*} (T : Subgroup (Equiv.Perm X)) (x₀ : X)
variable (regular : Function.Bijective (fun t : T => t.val x₀))

noncomputable def holRegularCoordinates : T ≃ X :=
  Equiv.ofBijective _ regular

noncomputable def holRegularPermTransport : Equiv.Perm X ≃* Equiv.Perm T :=
  (holRegularCoordinates T x₀ regular).symm.permCongrHom

theorem holRegularPermTransportApply (q : Equiv.Perm X) (t : T) :
    holRegularPermTransport T x₀ regular q t =
      (holRegularCoordinates T x₀ regular).symm (q (t.val x₀)) := rfl

theorem holRegularTransportIsLeftTranslation (t : T) :
    holRegularPermTransport T x₀ regular t.val = holLeftTranslation T t := by
  apply Equiv.ext
  intro s
  rw [holRegularPermTransportApply,holLeftTranslationApply]
  apply (holRegularCoordinates T x₀ regular).injective
  rw [Equiv.apply_symm_apply]
  rfl

theorem holRegularMapIsLeft :
    T.map (holRegularPermTransport T x₀ regular).toMonoidHom = HolLeftTranslations T := by
  ext q
  constructor
  · rintro ⟨g,hg,rfl⟩
    exact ⟨⟨g,hg⟩, (holRegularTransportIsLeftTranslation T x₀ regular ⟨g,hg⟩).symm⟩
  · rintro ⟨t,rfl⟩
    exact ⟨t.val,t.property,holRegularTransportIsLeftTranslation T x₀ regular t⟩

theorem holRegularMapNormalizer :
    (Subgroup.normalizer (T : Set (Equiv.Perm X))).map (holRegularPermTransport T x₀ regular).toMonoidHom =
      HolLeftNormalizer T := by
  rw [holMapNormalizer, holRegularMapIsLeft]

theorem holRegularMapCentralizer :
    (Subgroup.centralizer (T : Set (Equiv.Perm X))).map (holRegularPermTransport T x₀ regular).toMonoidHom =
      HolRightTranslations T := by
  rw [holMapCentralizer, holRegularMapIsLeft, holLeftCentraliserByValue]

/-- Relabel the points by their unique translating group elements, then use the affine isomorphism. -/
noncomputable def holRegularNormalizerIso :
    Subgroup.normalizer (T : Set (Equiv.Perm X)) ≃* HolomorphGroup T :=
  ((holRegularPermTransport T x₀ regular).subgroupMap _).trans
    ((MulEquiv.subgroupCongr (holRegularMapNormalizer T x₀ regular)).trans
      (holomorphicNormalizerIso T).symm)

noncomputable def holRegularCentralizerIso :
    Subgroup.centralizer (T : Set (Equiv.Perm X)) ≃* T :=
  ((holRegularPermTransport T x₀ regular).subgroupMap _).trans
    ((MulEquiv.subgroupCongr (holRegularMapCentralizer T x₀ regular)).trans
      (MonoidHom.ofInjective (holRightTranslationInjective T)).symm)

theorem holRegularTransportFixesIdentity (q : Equiv.Perm X) :
    holRegularPermTransport T x₀ regular q 1=1 ↔ q x₀=x₀ := by
  rw [holRegularPermTransportApply]
  let β := holRegularCoordinates T x₀ regular
  change β.symm (q x₀)=1 ↔ q x₀=x₀
  constructor
  · intro h
    exact (β.apply_symm_apply _).symm.trans (congrArg β h)
  · intro h
    rw [h]
    exact β.symm_apply_apply 1

theorem holomorphCard (G : Type*) [Group G] :
    Nat.card (HolomorphGroup G) = Nat.card G * Nat.card (MulAut G) := by
  rw [Nat.card_congr SemidirectProduct.equivProd,Nat.card_prod]

include x₀ regular in
theorem holRegularNormalizerCard :
    Nat.card (Subgroup.normalizer (T : Set (Equiv.Perm X))) =
      Nat.card X * Nat.card (MulAut T) := by
  rw [Nat.card_congr (holRegularNormalizerIso T x₀ regular).toEquiv, holomorphCard,
    Nat.card_congr (holRegularCoordinates T x₀ regular)]

include x₀ regular in
theorem holRegularNormalizerIndex [Finite X] :
    (Subgroup.normalizer (T : Set (Equiv.Perm X))).index =
      (Nat.card X).factorial / (Nat.card X * Nat.card (MulAut T)) := by
  rw [← holRegularNormalizerCard T x₀ regular, ← Nat.card_perm]
  rw [← (Subgroup.normalizer (T : Set (Equiv.Perm X))).index_mul_card,
    Nat.mul_div_cancel _ Nat.card_pos]

variable (U : Subgroup (Equiv.Perm X)) (regularU : Function.Bijective (fun t : U => t.val x₀))

noncomputable def holRegularRelabelByGroupIso (f : T ≃* U) : Equiv.Perm X :=
  ((holRegularCoordinates T x₀ regular).symm.trans f.toEquiv).trans
    (holRegularCoordinates U x₀ regularU)

theorem holRegularRelabelConjugates (f : T ≃* U) (t : T) :
    let γ := holRegularRelabelByGroupIso T x₀ regular U regularU f
    γ * t.val * γ⁻¹ = (f t).val := by
  ext x
  obtain ⟨s,rfl⟩ := (holRegularCoordinates U x₀ regularU).surjective x
  let β := holRegularCoordinates T x₀ regular
  let β' := holRegularCoordinates U x₀ regularU
  have he : ∀ t s : T, t.val (β s)=β (t*s) := fun _ _ => rfl
  change β' (f (β.symm (t.val (β (f.symm (β'.symm (β' s)))))))=(f t).val (β' s)
  rw [Equiv.symm_apply_apply,he,Equiv.symm_apply_apply,map_mul,MulEquiv.apply_symm_apply]
  rfl

theorem holRegularIsoGivesConjugate (f : T ≃* U) :
    T.map (MulAut.conj (holRegularRelabelByGroupIso T x₀ regular U regularU f)).toMonoidHom = U := by
  let γ := holRegularRelabelByGroupIso T x₀ regular U regularU f
  ext p
  constructor
  · rintro ⟨q,hq,rfl⟩
    have he := holRegularRelabelConjugates T x₀ regular U regularU f ⟨q,hq⟩
    change γ*q*γ⁻¹ ∈ U
    exact he ▸ (f ⟨q,hq⟩).property
  · intro hp
    obtain ⟨t,he⟩ := f.surjective ⟨p,hp⟩
    refine ⟨t.val,t.property,?_⟩
    exact (holRegularRelabelConjugates T x₀ regular U regularU f t).trans
      (congrArg Subtype.val he)

end Regular

end

section

section RegularCount

variable {X : Type*} (T : Subgroup (Equiv.Perm X)) (x₀ : X)
variable (regular : Function.Bijective (fun t : T => t.val x₀))

include regular in
/-- Moving the basepoint composes the original evaluation with a right translation in T. -/
theorem holRegularAtEveryPoint (x : X) : Function.Bijective (fun t : T => t.val x) := by
  obtain ⟨s,rfl⟩ := regular.surjective x
  exact regular.comp (Equiv.mulRight s).bijective

include regular in
private theorem holConjugateIsRegular (γ : Equiv.Perm X) :
    Function.Bijective (fun t : T.map (MulAut.conj γ).toMonoidHom => t.val x₀) := by
  let e : T ≃* T.map (MulAut.conj γ).toMonoidHom := (MulAut.conj γ).subgroupMap T
  have move := (γ.bijective.comp (holRegularAtEveryPoint T x₀ regular (γ.symm x₀))).comp
    e.symm.bijective
  suffices (fun (t : T.map (MulAut.conj γ).toMonoidHom) => t.val x₀) =
      (γ ∘ (fun (t : T) => t.val (γ.symm x₀))) ∘ e.symm by rw [this]; exact move
  funext t
  change t.val x₀ = (γ * (e.symm t).val * γ⁻¹) x₀
  exact congrArg (fun q : T.map (MulAut.conj γ).toMonoidHom => q.val x₀)
    (e.apply_symm_apply t).symm

include regular in
theorem holRegularConjugacyClassification (U : Subgroup (Equiv.Perm X)) :
    U ∈ Set.range (fun γ : Equiv.Perm X => T.map (MulAut.conj γ).toMonoidHom) ↔
      Function.Bijective (fun u : U => u.val x₀) ∧ Nonempty (T ≃* U) := by
  constructor
  · rintro ⟨γ,rfl⟩
    exact ⟨holConjugateIsRegular T x₀ regular γ,⟨(MulAut.conj γ).subgroupMap T⟩⟩
  · rintro ⟨regU,⟨f⟩⟩
    exact ⟨_,holRegularIsoGivesConjugate T x₀ regular U regU f⟩

open scoped Pointwise

include x₀ regular in
theorem holRegularConjugatesCount [Finite X] :
    (Set.range (fun γ : Equiv.Perm X => T.map (MulAut.conj γ).toMonoidHom)).ncard =
      (Nat.card X).factorial / (Nat.card X * Nat.card (MulAut T)) := by
  let G := Equiv.Perm X
  let : MulAction G (Subgroup G) := MulAction.compHom _ MulAut.conj
  have orbit : MulAction.orbit G T = Set.range (fun γ : G => T.map (MulAut.conj γ).toMonoidHom) := rfl
  have stab : MulAction.stabilizer G T = Subgroup.normalizer (T : Set G) := by
    ext x
    exact Subgroup.mem_normalizer_iff_map_conj_eq.symm
  rw [← orbit,← MulAction.index_stabilizer,stab,holRegularNormalizerIndex T x₀ regular]

end RegularCount

end

section

open Arche.Lessons.Homomorphisms.AutOfCyclic
open Arche.Lessons.Products.ProductHomomorphisms
open Arche.Lessons.Products.SemidirectProducts

section CyclicAndLinear

theorem holCyclicAutomorphismValue (n : ℕ) (a : MulAut (Multiplicative (ZMod n))) (x : ZMod n) :
    (a (Multiplicative.ofAdd x)).toAdd=(a (Multiplicative.ofAdd 1)).toAdd*x :=
  autOfCyclicOpeningAdditiveMapValue n a.toAdditive.toAddMonoidHom x

def holCyclicMultiplier (n : ℕ) (a : (ZMod n)ˣ) : MulAut (Multiplicative (ZMod n)) :=
  (show ZMod n ≃+ ZMod n from {
    toFun := fun x => (a : ZMod n)*x
    invFun := fun x => (a⁻¹ : (ZMod n)ˣ)*x
    left_inv := fun x => by
      change (↑a⁻¹ : ZMod n)*((a : ZMod n)*x)=x
      rw [← mul_assoc,Units.inv_mul,one_mul]
    right_inv := fun x => by
      change (a : ZMod n)*((↑a⁻¹ : ZMod n)*x)=x
      rw [← mul_assoc,Units.mul_inv,one_mul]
    map_add' := mul_add _ }).toMultiplicative

noncomputable def holCyclicMultipliersAreAutomorphisms (n : ℕ) :
    (ZMod n)ˣ ≃* MulAut (Multiplicative (ZMod n)) := by
  let m : (ZMod n)ˣ →* MulAut (Multiplicative (ZMod n)) :=
    { toFun := holCyclicMultiplier n
      map_one' := MulEquiv.ext (fun x => Multiplicative.toAdd.injective
        (show (1 : ZMod n)*x.toAdd=x.toAdd by rw [one_mul]))
      map_mul' := fun a b => MulEquiv.ext (fun x => Multiplicative.toAdd.injective
        (show ((a : ZMod n)*(b : ZMod n))*x.toAdd=(a : ZMod n)*((b : ZMod n)*x.toAdd) from
          mul_assoc _ _ _)) }
  refine MulEquiv.ofBijective m ⟨?_,?_⟩
  · intro a b he
    have hh := congrArg (fun f : MulAut (Multiplicative (ZMod n)) => (f (Multiplicative.ofAdd 1)).toAdd) he
    change (a : ZMod n)*1=(b : ZMod n)*1 at hh
    exact Units.ext (by simpa only [mul_one] using hh)
  · intro f
    let a := (f (Multiplicative.ofAdd 1)).toAdd
    let b := (f.symm (Multiplicative.ofAdd 1)).toAdd
    have ab : a*b=1 :=
      (holCyclicAutomorphismValue n f b).symm.trans
        (congrArg Multiplicative.toAdd (f.apply_symm_apply _))
    let u : (ZMod n)ˣ := ⟨a,b,ab,(mul_comm b a).trans ab⟩
    exact ⟨u,MulEquiv.ext (fun x => Multiplicative.toAdd.injective
      (show a*x.toAdd=(f x).toAdd from (holCyclicAutomorphismValue n f x.toAdd).symm))⟩

noncomputable def holCyclicAsAffinePairs (n : ℕ) :
    SemiNamedAffine (ZMod n) ≃* HolomorphGroup (Multiplicative (ZMod n)) :=
  SemidirectProduct.congr (MulEquiv.refl _) (holCyclicMultipliersAreAutomorphisms n)
    (fun a => MulEquiv.ext (fun x => Multiplicative.toAdd.injective
      (show (a : ZMod n)*x.toAdd=(a : ZMod n)*x.toAdd from rfl)))

theorem holCyclicAffineFormula (n : ℕ) (a : (ZMod n)ˣ) (b x : ZMod n) :
    (holAffineRepresentation (Multiplicative (ZMod n))
      (holCyclicAsAffinePairs n (semiNamedAffinePair (ZMod n) b a))
      (Multiplicative.ofAdd x)).toAdd=(a : ZMod n)*x+b := by
  change b+(a : ZMod n)*x=(a : ZMod n)*x+b
  exact add_comm _ _

theorem holCyclicOrder (n : ℕ) [NeZero n] :
    Nat.card (HolomorphGroup (Multiplicative (ZMod n))) = n * n.totient := by
  rw [holomorphCard,← Nat.card_congr (holCyclicMultipliersAreAutomorphisms n).toEquiv]
  rw [show Nat.card (Multiplicative (ZMod n))=Nat.card (ZMod n) from rfl,
    Nat.card_zmod, Nat.card_eq_fintype_card,ZMod.card_units_eq_totient]

theorem holElementaryAffineFormula (p n : ℕ) (a : MulAut (Multiplicative (Fin n → ZMod p)))
    (w v : Fin n → ZMod p) :
    (holAffineRepresentation (Multiplicative (Fin n → ZMod p))
      (⟨Multiplicative.ofAdd w,a⟩ : HolomorphGroup _) (Multiplicative.ofAdd v)).toAdd =
      (elementaryLinearAutomorphismIso p n a) v+w := by
  change w+(a (Multiplicative.ofAdd v)).toAdd=(a (Multiplicative.ofAdd v)).toAdd+w
  exact add_comm _ _

theorem holElementaryOrder (p n : ℕ) [Fact p.Prime] :
    Nat.card (HolomorphGroup (Multiplicative (Fin n → ZMod p))) =
      p^n * ∏ j : Fin n, (p^n-p^(j : ℕ)) := by
  rw [holomorphCard,elementaryAutomorphismCountByMatrices]
  change Nat.card (Fin n → ZMod p) * _ = _
  rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin]

end CyclicAndLinear

end

section

section NamedCyclicTables

open Arche.Lessons.Products.SemidirectProducts

private theorem holNamedUnitsCard (n : ℕ) [NeZero n] : Nat.card (ZMod n)ˣ = n.totient := by
  rw [Nat.card_eq_fintype_card,ZMod.card_units_eq_totient]

theorem holNamedCyclicAffineCard (n : ℕ) [NeZero n] : Nat.card (SemiNamedAffineMaps (ZMod n))= n*n.totient := by
  rw [Nat.card_congr (semiNamedAffineGroupByComposition (ZMod n)).symm.toEquiv,
    Nat.card_congr SemidirectProduct.equivProd,Nat.card_prod,holNamedUnitsCard]
  change Nat.card (ZMod n) * n.totient = _
  rw [Nat.card_zmod]

theorem holNamedSmallCyclicAffineCards :
    Nat.card (SemiNamedAffineMaps (ZMod 2))=2 ∧
    Nat.card (SemiNamedAffineMaps (ZMod 3))=6 ∧
    Nat.card (SemiNamedAffineMaps (ZMod 4))=8 ∧
    Nat.card (SemiNamedAffineMaps (ZMod 5))=20 ∧
    Nat.card (SemiNamedAffineMaps (ZMod 6))=12 ∧
    Nat.card (SemiNamedAffineMaps (ZMod 7))=42 ∧
    Nat.card (SemiNamedAffineMaps (ZMod 8))=32 := by
  simp only [holNamedCyclicAffineCard]
  decide

theorem holNamedSmallCyclicUnits :
    (Finset.univ.image (fun a : (ZMod 2)ˣ => (a : ZMod 2))) = {1} ∧
    (Finset.univ.image (fun a : (ZMod 3)ˣ => (a : ZMod 3))) = {1,2} ∧
    (Finset.univ.image (fun a : (ZMod 4)ˣ => (a : ZMod 4))) = {1,3} ∧
    (Finset.univ.image (fun a : (ZMod 5)ˣ => (a : ZMod 5))) = {1,2,3,4} ∧
    (Finset.univ.image (fun a : (ZMod 6)ˣ => (a : ZMod 6))) = {1,5} ∧
    (Finset.univ.image (fun a : (ZMod 7)ˣ => (a : ZMod 7))) = {1,2,3,4,5,6} ∧
    (Finset.univ.image (fun a : (ZMod 8)ˣ => (a : ZMod 8))) = {1,3,5,7} := by decide

private def holNamedMod8SignUnit (a : ZMod 8) (sq : a*a=1) : (ZMod 8)ˣ :=
  ⟨a,a,sq,sq⟩

private def holNamedMod8Signs : SemiNamedC 2 × SemiNamedC 2 →* (ZMod 8)ˣ where
  toFun p := (holNamedMod8SignUnit 3 (by decide))^p.1.toAdd.val *
    (holNamedMod8SignUnit 5 (by decide))^p.2.toAdd.val
  map_one' := by decide
  map_mul' := by
    exact (by decide : ∀ p q : SemiNamedC 2 × SemiNamedC 2,
      holNamedMod8SignUnit 3 (by decide)^(p*q).1.toAdd.val *
      holNamedMod8SignUnit 5 (by decide)^(p*q).2.toAdd.val =
        (holNamedMod8SignUnit 3 (by decide)^p.1.toAdd.val *
         holNamedMod8SignUnit 5 (by decide)^p.2.toAdd.val) *
        (holNamedMod8SignUnit 3 (by decide)^q.1.toAdd.val *
         holNamedMod8SignUnit 5 (by decide)^q.2.toAdd.val))

noncomputable def holNamedMod8UnitsKlein : SemiNamedC 2 × SemiNamedC 2 ≃* (ZMod 8)ˣ :=
  MulEquiv.ofBijective holNamedMod8Signs (Fintype.bijective_iff_injective_and_card _ |>.mpr
    ⟨by
      intro p q eq
      exact (by decide : ∀ p q : SemiNamedC 2 × SemiNamedC 2, holNamedMod8Signs p=holNamedMod8Signs q → p=q) p q eq,
      by decide⟩)

private theorem holNamedSignedToAffineInjective (R : Type*) [Ring R] (distinct : (1 : R)≠-1) :
    Function.Injective (semiNamedSignedToAffine R) :=
  fun _ _ h => semiNamedSignedToPerm_injective R distinct (congrArg (semiNamedToAffinePerm R) h)

noncomputable def holNamedDihedralBySignedMultipliers (n : ℕ) [NeZero n]
    (large : 3 ≤ n) (unitCount : Nat.card (ZMod n)ˣ=2) : DihedralGroup n ≃* SemiNamedAffineMaps (ZMod n) := by
  have distinct : (1 : ZMod n)≠-1 := by
    intro one
    have eq : ((2 : ℕ) : ZMod n)=0 := by
      calc
        ((2 : ℕ) : ZMod n) = 1+1 := by norm_num
        _ = 1 + (-1) := congrArg (1+·) one
        _ = 0 := add_neg_cancel 1
    have bound := Nat.le_of_dvd (by decide : (0 : ℕ)<2) ((ZMod.natCast_eq_zero_iff 2 n).mp eq)
    omega
  have inj := holNamedSignedToAffineInjective (ZMod n) distinct
  have card : Nat.card (SemiNamedDihedral (ZMod n))=Nat.card (SemiNamedAffine (ZMod n)) := by
    rw [Nat.card_congr SemidirectProduct.equivProd,Nat.card_congr
      (SemidirectProduct.equivProd (φ:=semiNamedScalarAction (ZMod n))),
      Nat.card_prod,Nat.card_prod,unitCount]
    congr 1
    exact Nat.card_eq_fintype_card.trans (by decide)
  have bij : Function.Bijective (semiNamedSignedToAffine (ZMod n)) :=
    (Nat.bijective_iff_injective_and_card _).mpr ⟨inj,card⟩
  exact (semiNamedMathlibDihedralIso n).symm.trans
    ((MulEquiv.ofBijective _ bij).trans (semiNamedAffineGroupByComposition (ZMod n)))

noncomputable def holNamedC3AffineDihedral : DihedralGroup 3 ≃* SemiNamedAffineMaps (ZMod 3) :=
  holNamedDihedralBySignedMultipliers 3 (by decide) (Nat.card_eq_fintype_card.trans (by decide))

noncomputable def holNamedC4AffineDihedral : DihedralGroup 4 ≃* SemiNamedAffineMaps (ZMod 4) :=
  holNamedDihedralBySignedMultipliers 4 (by decide) (Nat.card_eq_fintype_card.trans (by decide))

noncomputable def holNamedC6AffineDihedral : DihedralGroup 6 ≃* SemiNamedAffineMaps (ZMod 6) :=
  holNamedDihedralBySignedMultipliers 6 (by decide) (Nat.card_eq_fintype_card.trans (by decide))

theorem holNamedFiveAffineOpening (a c : (ZMod 5)ˣ) (b d x : ZMod 5) :
    (semiNamedAffinePerm (ZMod 5) b a * semiNamedAffinePerm (ZMod 5) d c) x =
      (a*c : (ZMod 5)ˣ).val*x+((a : ZMod 5)*d+b) ∧
    (semiNamedAffinePerm (ZMod 5) 0 a * semiNamedAffinePerm (ZMod 5) b 1 *
      (semiNamedAffinePerm (ZMod 5) 0 a)⁻¹) x=x+(a : ZMod 5)*b ∧
    (semiNamedAffinePerm (ZMod 5) b a 0=0 ↔ b=0) := by
  have mulA : (a : ZMod 5)*(↑a⁻¹ : ZMod 5)=1 := by rw [← Units.val_mul,mul_inv_cancel,Units.val_one]
  refine ⟨?_,?_,?_⟩
  · change (a : ZMod 5)*((c : ZMod 5)*x+d)+b=(a*c : (ZMod 5)ˣ).val*x+_
    rw [Units.val_mul]
    ring
  · change (a : ZMod 5)*(1 * ((↑a⁻¹ : ZMod 5)*(x-0))+b)+0 = _
    rw [sub_zero,one_mul,add_zero,mul_add,← mul_assoc,mulA,one_mul]
  · change (a : ZMod 5)*0+b=0 ↔ _
    simp

theorem holNamedFiveOpeningProper : Nat.card (SemiNamedAffineMaps (ZMod 5))=20 ∧
    Nat.card (Equiv.Perm (ZMod 5))=120 ∧ (semiNamedToAffinePerm (ZMod 5)).range≠⊤ := by
  have perm : Nat.card (Equiv.Perm (ZMod 5))=120 := by
    rw [Nat.card_eq_fintype_card,Fintype.card_perm,ZMod.card]
    rfl
  refine ⟨semiNamedFiveAffineCard,perm,?_⟩
  intro eq
  have aff := semiNamedFiveAffineCard
  change Nat.card (semiNamedToAffinePerm (ZMod 5)).range=20 at aff
  rw [eq,Subgroup.card_top,perm] at aff
  omega

end NamedCyclicTables

end

section

section NamedPermutationObstructions

open Equiv.Perm Subgroup

theorem holNamedFivePointsSwapObstruction {G : Type*} [Group G]
    (enough : Fin 5 ↪ G) :
    ∃ p : Equiv.Perm G, p 1=1 ∧ ∃ a b : G, p (a*b)≠p a*p b := by
  classical
  let points : Finset G := Finset.univ.image enough
  have five : points.card=5 := by rw [Finset.card_image_of_injective _ enough.injective]; decide
  have choose (avoid : Finset G) (small : avoid.card < 5) : ∃ a, a ∉ avoid := by
    obtain ⟨a,_,outside⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show avoid.card < points.card by rw [five]; exact small)
    exact ⟨a,outside⟩
  obtain ⟨a,ha⟩ := choose {1} (by simp)
  have aOne : a≠1 := by simpa using ha
  obtain ⟨b,hb⟩ := choose {1,a,a⁻¹} (Finset.card_le_three.trans_lt (by decide))
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hb
  have prodOne : a*b≠1 := fun h => hb.2.2 (mul_eq_one_iff_inv_eq.mp h).symm
  have prodA : a*b≠a := by simpa using hb.1
  have prodB : a*b≠b := by simpa using aOne
  obtain ⟨d,hd⟩ := choose {1,a,b,a*b} (Finset.card_le_four.trans_lt (by decide))
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hd
  refine ⟨Equiv.swap (a*b) d,Equiv.swap_apply_of_ne_of_ne (Ne.symm prodOne) (Ne.symm hd.1),
    a,b,?_⟩
  rw [Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne (Ne.symm prodA) (Ne.symm hd.2.1),
    Equiv.swap_apply_of_ne_of_ne (Ne.symm prodB) (Ne.symm hd.2.2.1)]
  exact hd.2.2.2

theorem holNamedC4SwapNotMultiplication :
    let p : Equiv.Perm (Multiplicative (ZMod 4)) := Equiv.swap (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 2)
    p 1=1 ∧
      p ((Multiplicative.ofAdd 1 : Multiplicative (ZMod 4)) ^ 2) ≠
        (p (Multiplicative.ofAdd 1))^2 := by decide

abbrev HolNamedS4 := Equiv.Perm (Fin 4)

private def holNamed12 : HolNamedS4 := Equiv.swap 0 1
private def holNamed34 : HolNamedS4 := Equiv.swap 2 3
private def holNamed1324 : HolNamedS4 := Equiv.swap 0 2 * Equiv.swap 2 1 * Equiv.swap 1 3
private def holNamedNonregularWords : Finset HolNamedS4 :=
  {1,holNamed12,holNamed34,holNamed12*holNamed34}

abbrev holNamedNonregularV4 : Subgroup HolNamedS4 where
  carrier := (holNamedNonregularWords : Set HolNamedS4)
  one_mem' := by decide
  mul_mem' := (by decide : ∀ a b : HolNamedS4, a∈holNamedNonregularWords →
    b∈holNamedNonregularWords → a*b∈holNamedNonregularWords) _ _
  inv_mem' := (by decide : ∀ a : HolNamedS4, a∈holNamedNonregularWords → a⁻¹∈holNamedNonregularWords) _

private def holNamedPermPreservesBlocks (p : HolNamedS4) : Prop :=
  (p 0).val/2=(p 1).val/2 ∧ (p 2).val/2=(p 3).val/2

private instance (p : HolNamedS4) : Decidable (holNamedPermPreservesBlocks p) :=
  inferInstanceAs (Decidable ((p 0).val/2=(p 1).val/2 ∧ (p 2).val/2=(p 3).val/2))

theorem holNamedNormalizerByBlocks (p : HolNamedS4) :
    p ∈ Subgroup.normalizer (holNamedNonregularV4 : Set HolNamedS4) ↔ holNamedPermPreservesBlocks p := by
  rw [Subgroup.mem_normalizer_iff]
  constructor
  · intro hn
    have swapInBlocks (i j : Fin 4) (distinct : i≠j) (mem : Equiv.swap i j ∈ holNamedNonregularWords) :
        i.val/2=j.val/2 := (by decide : ∀ i j : Fin 4, i≠j →
          Equiv.swap i j ∈ holNamedNonregularWords → i.val/2=j.val/2) i j distinct mem
    have h12 := (hn holNamed12).mp (by change holNamed12 ∈ holNamedNonregularWords; decide)
    have h34 := (hn holNamed34).mp (by change holNamed34 ∈ holNamedNonregularWords; decide)
    change p * Equiv.swap 0 1 * p⁻¹ ∈ holNamedNonregularWords at h12
    change p * Equiv.swap 2 3 * p⁻¹ ∈ holNamedNonregularWords at h34
    rw [Equiv.mul_swap_eq_swap_mul,mul_inv_cancel_right] at h12 h34
    exact ⟨swapInBlocks _ _ (p.injective.ne (by decide)) h12,
      swapInBlocks _ _ (p.injective.ne (by decide)) h34⟩
  · intro blocks h
    change h∈holNamedNonregularWords ↔ p*h*p⁻¹∈holNamedNonregularWords
    exact (by decide : ∀ p : HolNamedS4, holNamedPermPreservesBlocks p → ∀ h : HolNamedS4,
      h∈holNamedNonregularWords ↔ p*h*p⁻¹∈holNamedNonregularWords) p blocks h

theorem holNamedNormalizerByBlocksCard : Nat.card (Subgroup.normalizer (holNamedNonregularV4 : Set HolNamedS4) : Subgroup HolNamedS4)=8 := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight holNamedNormalizerByBlocks),Nat.card_eq_fintype_card]
  decide

private def holNamedBlockDihedralWords : Finset HolNamedS4 :=
  (Finset.univ : Finset (Fin 4 × Fin 2)).image (fun (i,j) => holNamed1324^i.val * holNamed12^j.val)

theorem holNamedNormalizerGeneratedByCycleAndSwap :
    Subgroup.normalizer (holNamedNonregularV4 : Set HolNamedS4) = closure ({holNamed1324,holNamed12} : Set HolNamedS4) := by
  apply le_antisymm ?_ ?_
  · intro p mem
    obtain ⟨⟨i,j⟩,_,rfl⟩ := Finset.mem_image.mp ((by decide : ∀ p : HolNamedS4,
      holNamedPermPreservesBlocks p → p ∈ holNamedBlockDihedralWords) p ((holNamedNormalizerByBlocks p).mp mem))
    exact mul_mem (pow_mem (subset_closure (by simp)) _) (pow_mem (subset_closure (by simp)) _)
  · apply (Subgroup.closure_le _).mpr
    intro p hp
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl <;> exact (holNamedNormalizerByBlocks _).mpr (by decide)

theorem holNamedNonregularOrbit :
    (Set.range fun t : holNamedNonregularV4 => (t : HolNamedS4) 0) = {0,1} ∧
      (holNamed34 : HolNamedS4)∈holNamedNonregularV4 ∧ holNamed34 0=0 ∧ holNamed34≠1 := by
  refine ⟨?_,by change holNamed34 ∈ holNamedNonregularWords; decide,by decide,by decide⟩
  ext j
  change (∃ t : holNamedNonregularV4, (t.val : HolNamedS4) 0=j) ↔ j=0 ∨ j=1
  constructor
  · rintro ⟨⟨t,tm⟩,rfl⟩
    exact (by decide : ∀ t : HolNamedS4, t∈holNamedNonregularWords → t 0=0 ∨ t 0=1) t tm
  · rintro (rfl|rfl)
    · exact ⟨1,rfl⟩
    · exact ⟨⟨holNamed12,by change holNamed12 ∈ holNamedNonregularWords; decide⟩,by decide⟩

end NamedPermutationObstructions

end

section

section NamedOpening

open Arche.Lessons.Products.SemidirectProducts
open Arche.Lessons.Homomorphisms.Automorphisms

theorem holNamedCard (G : Type*) [Group G] : Nat.card (HolomorphGroup G)=Nat.card G*Nat.card (MulAut G) := by
  rw [Nat.card_congr SemidirectProduct.equivProd,Nat.card_prod]

private theorem holNamedAffineRangeTopFromCount (G : Type*) [Group G] [Finite G]
    (card : Nat.card (HolomorphGroup G)=(Nat.card G).factorial) :
    (holAffineRepresentation G).range=⊤ := by
  classical
  apply Subgroup.eq_top_of_card_eq
  rw [Nat.card_congr (MonoidHom.ofInjective (holAffineRepresentationInjective G)).symm.toEquiv,card]
  let : Fintype G := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card (α:=Equiv.Perm G),Nat.card_eq_fintype_card (α:=G),Fintype.card_perm]

theorem holNamedV4AllPermutations :
    Nat.card (HolomorphGroup AutomorphismsV4)=24 ∧
    (holAffineRepresentation AutomorphismsV4).range=⊤ := by
  have v : Nat.card AutomorphismsV4=4 := IsKleinFour.card_four
  have hol : Nat.card (HolomorphGroup AutomorphismsV4)=24 := by
    rw [holNamedCard,v,automorphismsV4TableAndOrders.2.2.2.1]
  exact ⟨hol,holNamedAffineRangeTopFromCount _ (by rw [hol,v]; decide)⟩

noncomputable def holNamedV4AsS4 : HolomorphGroup AutomorphismsV4 ≃* Equiv.Perm (Fin 4) := by
  have bij : Function.Bijective (holAffineRepresentation AutomorphismsV4) :=
    ⟨holAffineRepresentationInjective _, MonoidHom.range_eq_top.mp holNamedV4AllPermutations.2⟩
  let e : AutomorphismsV4 ≃ Fin 4 := Fintype.equivOfCardEq (by decide)
  exact (MulEquiv.ofBijective _ bij).trans e.permCongrHom

private def holNamedV4AffineSample : HolomorphGroup AutomorphismsV4 :=
  ⟨automorphismsV4a,automorphismsV4ThreeCycle⟩

theorem holNamedV4AffineThreeCycle :
    (∀ x : ZMod 2 × ZMod 2, (holAffineRepresentation AutomorphismsV4 holNamedV4AffineSample
      (Multiplicative.ofAdd x)).toAdd=(x.2+1,x.1+x.2)) ∧
    holAffineRepresentation AutomorphismsV4 holNamedV4AffineSample 1=automorphismsV4a ∧
    holAffineRepresentation AutomorphismsV4 holNamedV4AffineSample automorphismsV4a=automorphismsV4c ∧
    holAffineRepresentation AutomorphismsV4 holNamedV4AffineSample automorphismsV4c=1 ∧
    holAffineRepresentation AutomorphismsV4 holNamedV4AffineSample automorphismsV4b=automorphismsV4b := by
  simp only [holAffineApply]
  exact ⟨(by decide : ∀ x : ZMod 2 × ZMod 2,
    (automorphismsV4a*automorphismsV4ThreeCycle (Multiplicative.ofAdd x)).toAdd =
      (x.2+1,x.1+x.2)),by decide,by decide,by decide,by decide⟩

private theorem holNamedFixingIdentityMustMultiply {G : Type*} [Group G]
    (full : (holAffineRepresentation G).range=⊤) (p : Equiv.Perm G) (fix : p 1=1) (a b : G) :
    p (a*b)=p a*p b := by
  obtain ⟨u,rfl⟩ := MonoidHom.range_eq_top.mp full p
  have zero := (holAffineAtIdentity G u).symm.trans fix
  simp [holAffineApply,zero,map_mul]

private theorem holNamedNoFivePoints {G : Type*} [Group G] (full : (holAffineRepresentation G).range=⊤)
    (emb : Fin 5 ↪ G) : False := by
  obtain ⟨p,hp,a,b,bad⟩ := holNamedFivePointsSwapObstruction emb
  exact bad (holNamedFixingIdentityMustMultiply full p hp a b)

private theorem holNamedC4IsObstruction {G : Type*} [Group G]
    (e : SemiNamedC 4 ≃* G) (full : (holAffineRepresentation G).range=⊤) : False := by
  let q : Equiv.Perm (SemiNamedC 4) := Equiv.swap (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 2)
  let p : Equiv.Perm G := e.toEquiv.permCongr q
  have fix : p 1=1 := by
    change e (q (e.symm 1)) = 1
    rw [map_one,holNamedC4SwapNotMultiplication.1,map_one]
  let u : SemiNamedC 4 := Multiplicative.ofAdd 1
  have mul := holNamedFixingIdentityMustMultiply full p fix (e u) (e u)
  have cancel (x : SemiNamedC 4) : p (e x)=e (q x) := congrArg (fun y => e (q y)) (e.symm_apply_apply x)
  have qmul : q (u*u)=q u*q u := e.injective (by
    calc
      e (q (u*u)) = p (e (u*u)) := (cancel _).symm
      _ = p (e u*e u) := congrArg p (map_mul e u u)
      _ = p (e u)*p (e u) := mul
      _ = e (q u*q u) := by rw [cancel,map_mul])
  exact holNamedC4SwapNotMultiplication.2 (by simpa only [pow_two] using qmul)

theorem holNamedFullSymmetricClassification {G : Type*} [Group G]
    (full : (holAffineRepresentation G).range=⊤) :
    Nat.card G=1 ∨ Nonempty (SemiNamedC 2 ≃* G) ∨ Nonempty (SemiNamedC 3 ≃* G) ∨
      Nonempty (AutomorphismsV4 ≃* G) := by
  classical
  have fin : Finite G := Finite.of_not_infinite (fun inf =>
    holNamedNoFivePoints full (Fin.valEmbedding.trans (Infinite.natEmbedding G)))
  let : Fintype G := Fintype.ofFinite G
  have bound : Nat.card G < 5 := by
    by_contra! h
    let e := (Fintype.equivFin G).symm.toEmbedding
    apply holNamedNoFivePoints full ((Fin.castLEEmb ?_).trans e)
    simpa only [Nat.card_eq_fintype_card] using h
  have positive : 0 < Nat.card G := Nat.card_pos
  interval_cases eq : Nat.card G
  · exact Or.inl rfl
  · let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact Or.inr (Or.inl ⟨mulEquivOfPrimeCardEq (Nat.card_eq_fintype_card.trans (by decide)) eq⟩)
  · let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    exact Or.inr (Or.inr (Or.inl ⟨mulEquivOfPrimeCardEq (Nat.card_eq_fintype_card.trans (by decide)) eq⟩))
  · by_cases cyclic : IsCyclic G
    · exact (holNamedC4IsObstruction (eq ▸ zmodCyclicMulEquiv cyclic) full).elim
    · have power (x : G) : x^2=1 := by
        have dvd : orderOf x ∣ 4 := eq ▸ orderOf_dvd_natCard x
        have lt : orderOf x ≠ 4 := fun ord =>
          cyclic (isCyclic_iff_exists_orderOf_eq_natCard.mpr ⟨x,ord.trans eq.symm⟩)
        exact orderOf_dvd_iff_pow_eq_one.mp
          ((by decide : ∀ k : Fin 5, k.val ∣ 4 → k.val≠4 → k.val ∣ 2)
            ⟨orderOf x,by have := Nat.le_of_dvd (by decide) dvd; omega⟩ dvd lt)
      have expDiv : Monoid.exponent G ∣ 2 := Monoid.exponent_dvd_of_forall_pow_eq_one power
      have expTwo : Monoid.exponent G=2 := by
        have notOne : Monoid.exponent G≠1 := by
          intro one
          have : Subsingleton G := ⟨fun a b => by
            have ha := Monoid.pow_exponent_eq_one a
            have hb := Monoid.pow_exponent_eq_one b
            rw [one,pow_one] at ha hb
            exact ha.trans hb.symm⟩
          exact (by decide : (1 : ℕ)≠4) (Nat.card_unique.symm.trans eq)
        exact (Nat.dvd_prime Nat.prime_two).mp expDiv |>.resolve_left notOne
      let : IsKleinFour G := ⟨eq,expTwo⟩
      exact Or.inr (Or.inr (Or.inr IsKleinFour.nonempty_mulEquiv))

theorem holNamedFullSymmetricSmallCyclic :
    (holAffineRepresentation (SemiNamedC 1)).range=⊤ ∧
    (holAffineRepresentation (SemiNamedC 2)).range=⊤ ∧
    (holAffineRepresentation (SemiNamedC 3)).range=⊤ := by
  have card1 : Nat.card (MulAut (SemiNamedC 1))=1 := Nat.card_unique
  have cardC (n : ℕ) [NeZero n] : Nat.card (SemiNamedC n)=n := Nat.card_zmod n
  refine ⟨holNamedAffineRangeTopFromCount _ ?_,holNamedAffineRangeTopFromCount _ ?_,
    holNamedAffineRangeTopFromCount _ ?_⟩
  · rw [holNamedCard,cardC,card1]; decide
  · rw [holNamedCard,cardC,automorphismsSmallCyclicCounts.1]; decide
  · rw [holNamedCard,cardC,automorphismsSmallCyclicCounts.2.1]; decide

end NamedOpening

end

section

section NamedDihedralAutomorphisms

open DihedralGroup
open Arche.Lessons.Products.SemidirectProducts

variable {n : ℕ}

def holNamedDihedralAutomorphism (a : (ZMod n)ˣ) (b : ZMod n) : MulAut (DihedralGroup n) where
  toFun
    | .r i => .r ((a : ZMod n)*i)
    | .sr i => .sr ((a : ZMod n)*i+b)
  invFun
    | .r i => .r ((↑a⁻¹ : ZMod n)*i)
    | .sr i => .sr ((↑a⁻¹ : ZMod n)*(i-b))
  left_inv x := by
    have unit : (↑a⁻¹ : ZMod n)*(a : ZMod n)=1 := by rw [← Units.val_mul,inv_mul_cancel,Units.val_one]
    cases x with
    | r _ => simp only [← mul_assoc,unit,one_mul]
    | sr _ => simp only [add_sub_cancel_right,← mul_assoc,unit,one_mul]
  right_inv x := by
    have unit : (a : ZMod n)*(↑a⁻¹ : ZMod n)=1 := by rw [← Units.val_mul,mul_inv_cancel,Units.val_one]
    cases x with
    | r _ => simp only [← mul_assoc,unit,one_mul]
    | sr _ => simp only [← mul_assoc,unit,one_mul,sub_add_cancel]
  map_mul' x y := by
    cases x <;> cases y <;> simp only [r_mul_r,r_mul_sr,sr_mul_r,sr_mul_sr,r.injEq,sr.injEq] <;> ring

@[simp] theorem holNamedDihedralAutomorphism_r (a : (ZMod n)ˣ) (b i : ZMod n) :
    holNamedDihedralAutomorphism a b (.r i)=.r ((a : ZMod n)*i) := rfl

@[simp] theorem holNamedDihedralAutomorphism_sr (a : (ZMod n)ˣ) (b i : ZMod n) :
    holNamedDihedralAutomorphism a b (.sr i)=.sr ((a : ZMod n)*i+b) := rfl

theorem holNamedDihedralAutomorphism_mul (a c : (ZMod n)ˣ) (b d : ZMod n) :
    holNamedDihedralAutomorphism a b * holNamedDihedralAutomorphism c d =
      holNamedDihedralAutomorphism (a*c) ((a : ZMod n)*d+b) := by
  apply MulEquiv.ext
  rintro (i|i) <;> simp only [MulAut.mul_apply,holNamedDihedralAutomorphism_r,
    holNamedDihedralAutomorphism_sr,Units.val_mul,r.injEq,sr.injEq] <;> ring

private theorem holNamedDihedralAutRotationWord [NeZero n] (f : MulAut (DihedralGroup n))
    {a : ZMod n} (image : f (.r 1)=.r a) (i : ZMod n) :
    f (.r i)=.r (a*i) := by
  calc
    f (.r i) = f ((.r 1 : DihedralGroup n)^i.val) := by rw [r_one_pow,ZMod.natCast_zmod_val]
    _ = .r (a*i) := by rw [map_pow,image,r_pow,ZMod.natCast_zmod_val]

theorem holNamedDihedralAutomorphismsExact [NeZero n] (large : 3 ≤ n) (f : MulAut (DihedralGroup n)) :
    ∃ a : (ZMod n)ˣ, ∃ b : ZMod n, f = holNamedDihedralAutomorphism a b := by
  have preserved := orderOf_injective f.toMonoidHom f.injective (.r 1 : DihedralGroup n)
  change orderOf (f (.r 1)) = orderOf (.r 1 : DihedralGroup n) at preserved
  rw [orderOf_r_one] at preserved
  cases rot : f (.r 1) with
  | sr i =>
      rw [rot,orderOf_sr] at preserved
      omega
  | r i =>
      rw [rot, orderOf_r] at preserved
      have pos : n≠0 := by omega
      have eq := Nat.div_mul_cancel (Nat.gcd_dvd_left n i.val)
      rw [preserved] at eq
      have gcd : n.gcd i.val=1 :=
        mul_left_cancel₀ pos (eq.trans (mul_one n).symm)
      have unit : IsUnit i := by
        rw [← ZMod.natCast_zmod_val i,ZMod.isUnit_iff_coprime,Nat.coprime_comm]
        exact gcd
      let a := unit.unit
      have aValue : (a : ZMod n)=i := unit.unit_spec
      have onR := holNamedDihedralAutRotationWord f rot
      cases reflImage : f (.sr 0) with
      | r j =>
          have unitMul : (a : ZMod n)*(↑a⁻¹ : ZMod n)=1 := by rw [← Units.val_mul,mul_inv_cancel,Units.val_one]
          have eq := onR ((↑a⁻¹ : ZMod n)*j)
          rw [← aValue, ← mul_assoc,unitMul,one_mul,← reflImage] at eq
          cases f.injective eq
      | sr b =>
          refine ⟨a,b,MulEquiv.ext (fun x => ?_)⟩
          cases x with
          | r k => rw [onR,holNamedDihedralAutomorphism_r,aValue]
          | sr k =>
              calc
                f (.sr k) = f (.sr 0 * .r k) := by rw [sr_mul_r,zero_add]
                _ = holNamedDihedralAutomorphism a b (.sr k) := by
                  rw [map_mul,reflImage,onR,sr_mul_r,holNamedDihedralAutomorphism_sr,aValue,add_comm]

def holNamedDihedralAutByParameters (n : ℕ) : SemiNamedAffine (ZMod n) →* MulAut (DihedralGroup n) where
  toFun g := holNamedDihedralAutomorphism g.right g.left.toAdd
  map_one' := MulEquiv.ext (by rintro (i|i) <;> simp)
  map_mul' := by
    rintro ⟨b,a⟩ ⟨d,c⟩
    change holNamedDihedralAutomorphism (⟨b,a⟩ * ⟨d,c⟩ : SemiNamedAffine (ZMod n)).right
      (⟨b,a⟩ * ⟨d,c⟩ : SemiNamedAffine (ZMod n)).left.toAdd =
        holNamedDihedralAutomorphism a b.toAdd * holNamedDihedralAutomorphism c d.toAdd
    change holNamedDihedralAutomorphism (a*c) (b.toAdd+(a : ZMod n)*d.toAdd) =
      holNamedDihedralAutomorphism a b.toAdd * holNamedDihedralAutomorphism c d.toAdd
    rw [add_comm b.toAdd,holNamedDihedralAutomorphism_mul]

theorem holNamedDihedralAutByParametersInjective (n : ℕ) :
    Function.Injective (holNamedDihedralAutByParameters n) := by
  rintro ⟨b,a⟩ ⟨d,c⟩ eq
  have atR := congrArg (fun f : MulAut (DihedralGroup n) => f (.r 1)) eq
  have atS := congrArg (fun f : MulAut (DihedralGroup n) => f (.sr 0)) eq
  change DihedralGroup.r ((a : ZMod n)*1)=DihedralGroup.r ((c : ZMod n)*1) at atR
  change DihedralGroup.sr ((a : ZMod n)*0+b.toAdd)=DihedralGroup.sr ((c : ZMod n)*0+d.toAdd) at atS
  simp only [mul_one,r.injEq] at atR
  simp only [mul_zero,zero_add,sr.injEq] at atS
  exact SemidirectProduct.ext (Multiplicative.toAdd.injective atS) (Units.ext atR)

noncomputable def holNamedDihedralAutIsAffine {n : ℕ} [NeZero n] (size : 3 ≤ n) :
    SemiNamedAffine (ZMod n) ≃* MulAut (DihedralGroup n) :=
  MulEquiv.ofBijective (holNamedDihedralAutByParameters n) ⟨holNamedDihedralAutByParametersInjective n,by
    intro f
    obtain ⟨a,b,rfl⟩ := holNamedDihedralAutomorphismsExact size f
    exact ⟨semiNamedAffinePair (ZMod n) b a,rfl⟩⟩

theorem holNamedDihedralAutomorphismsCard {n : ℕ} [NeZero n] (size : 3 ≤ n) :
    Nat.card (MulAut (DihedralGroup n))=n*n.totient :=
  (Nat.card_congr (holNamedDihedralAutIsAffine size).symm.toEquiv).trans
    ((Nat.card_congr (semiNamedAffineGroupByComposition (ZMod n)).toEquiv).trans (holNamedCyclicAffineCard n))

end NamedDihedralAutomorphisms

end

section

section NamedHolomorphGroups

open Subgroup Equiv.Perm
open Arche.Lessons.Products.SemidirectProducts
open Arche.Lessons.Homomorphisms.Automorphisms
open Arche.Lessons.Homomorphisms.CharacteristicSubgroups

private noncomputable def holNamedS3Aut : AutomorphismsS3 ≃* MulAut AutomorphismsS3 := automorphismsS3AllConjugations

private theorem holNamedS3AutApply (h x : AutomorphismsS3) :
    holNamedS3Aut h x = h*x*h⁻¹ := rfl

noncomputable def holNamedS3TwoSided : AutomorphismsS3 × AutomorphismsS3 ≃* HolomorphGroup AutomorphismsS3 where
  toFun p := ⟨p.1*p.2⁻¹,holNamedS3Aut p.2⟩
  invFun u := (u.left * holNamedS3Aut.symm u.right,holNamedS3Aut.symm u.right)
  left_inv p := by simp
  right_inv u := SemidirectProduct.ext (by simp) (holNamedS3Aut.apply_symm_apply _)
  map_mul' p q := by
    refine SemidirectProduct.ext ?_ (map_mul holNamedS3Aut p.2 q.2)
    change p.1*q.1*(p.2*q.2)⁻¹ =
      (p.1*p.2⁻¹) * holNamedS3Aut p.2 (q.1*q.2⁻¹)
    rw [holNamedS3AutApply]
    group

theorem holNamedS3TwoSided_apply (g h x : AutomorphismsS3) :
    holAffineRepresentation AutomorphismsS3 (holNamedS3TwoSided (g,h)) x=g*x*h⁻¹ := by
  rw [holAffineApply]
  change (g*h⁻¹)*holNamedS3Aut h x=_
  rw [holNamedS3AutApply]
  group

theorem holNamedS3OrderTable :
    (Finset.univ.filter fun p : AutomorphismsS3 × AutomorphismsS3 =>
      Nat.lcm p.1.cycleType.lcm p.2.cycleType.lcm=1).card=1 ∧
    (Finset.univ.filter fun p : AutomorphismsS3 × AutomorphismsS3 =>
      Nat.lcm p.1.cycleType.lcm p.2.cycleType.lcm=2).card=15 ∧
    (Finset.univ.filter fun p : AutomorphismsS3 × AutomorphismsS3 =>
      Nat.lcm p.1.cycleType.lcm p.2.cycleType.lcm=3).card=8 ∧
    (Finset.univ.filter fun p : AutomorphismsS3 × AutomorphismsS3 =>
      Nat.lcm p.1.cycleType.lcm p.2.cycleType.lcm=6).card=12 := by decide

private theorem holNamedS3CardByOrder (d : ℕ) :
    Nat.card {u : HolomorphGroup AutomorphismsS3 // orderOf u=d} =
      (Finset.univ.filter fun p : AutomorphismsS3 × AutomorphismsS3 =>
        p.1.cycleType.lcm.lcm p.2.cycleType.lcm=d).card := by
  rw [← Nat.card_eq_finsetCard]
  apply Nat.card_congr
  apply holNamedS3TwoSided.symm.toEquiv.subtypeEquiv
  intro u
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  rw [← holNamedS3TwoSided.symm.orderOf_eq u,Prod.orderOf]
  simp only [lcm_cycleType]
  rfl

theorem holNamedS3HolomorphSpectrum :
    Nat.card {u : HolomorphGroup AutomorphismsS3 // orderOf u=1}=1 ∧
    Nat.card {u : HolomorphGroup AutomorphismsS3 // orderOf u=2}=15 ∧
    Nat.card {u : HolomorphGroup AutomorphismsS3 // orderOf u=3}=8 ∧
    Nat.card {u : HolomorphGroup AutomorphismsS3 // orderOf u=6}=12 := by
  simp only [holNamedS3CardByOrder]
  exact holNamedS3OrderTable

theorem holNamedNonabelianHolomorphCards :
    Nat.card (HolomorphGroup AutomorphismsS3)=36 ∧
    Nat.card (HolomorphGroup (DihedralGroup 4))=64 ∧
    Nat.card (HolomorphGroup (QuaternionGroup 2))=192 ∧
    Nat.card (HolomorphGroup (DihedralGroup 6))=144 ∧
    Nat.card (HolomorphGroup (alternatingGroup (Fin 4)))=288 := by
  have a4 : Nat.card (alternatingGroup (Fin 4))=12 := by
    rw [Nat.card_eq_fintype_card,card_alternatingGroup,Fintype.card_fin]; decide
  have s3 : Nat.card AutomorphismsS3=6 := Nat.card_eq_fintype_card.trans (by decide)
  refine ⟨?_,?_,?_,?_,?_⟩ <;> rw [holNamedCard]
  · rw [s3,automorphismsS3GroupOrders.1]
  · rw [DihedralGroup.nat_card,automorphismsD4GroupOrders.1]
  · rw [automorphismsEx11QuaternionAutOrder,Nat.card_eq_fintype_card,QuaternionGroup.card]
  · rw [DihedralGroup.nat_card,holNamedDihedralAutomorphismsCard (by decide : 3≤6)]
    decide
  · rw [a4,characteristicA4AutomorphismsByOrdersAndConjugation]

theorem holNamedDihedralHolomorphCard {n : ℕ} [NeZero n] (size : 3 ≤ n) :
    Nat.card (HolomorphGroup (DihedralGroup n))=2*n*(n*n.totient) := by
  rw [holNamedCard,DihedralGroup.nat_card,holNamedDihedralAutomorphismsCard size]

private def holNamedCentreIsFixed (G : Type*) [Group G] :
    center (HolomorphGroup G) ≃ holFixedByAllAutomorphisms G where
  toFun p := ⟨p.val.left,((holCentreByFactors G p.val).mp p.property).1⟩
  invFun p := ⟨⟨p.val,1⟩,(holCentreByFactors G _).mpr ⟨p.property,rfl⟩⟩
  left_inv p := Subtype.ext (SemidirectProduct.ext rfl ((holCentreByFactors G p.val).mp p.property).2.symm)
  right_inv _ := rfl

theorem holNamedD4FixedByAll (g : DihedralGroup 4) :
    g ∈ holFixedByAllAutomorphisms (DihedralGroup 4) ↔ g=1 ∨ g=DihedralGroup.r 2 := by
  constructor
  · intro h
    have hc := holFixedByAllAutomorphismsCentral (DihedralGroup 4) h
    exact (by decide : ∀ g : DihedralGroup 4,
      (∀ a : DihedralGroup 4, a*g=g*a) → g=1 ∨ g=DihedralGroup.r 2) g (mem_center_iff.mp hc)
  · rintro (rfl|rfl)
    · exact (holFixedByAllAutomorphisms (DihedralGroup 4)).one_mem
    · change ∀ f : MulAut (DihedralGroup 4), f (DihedralGroup.r 2)=DihedralGroup.r 2
      intro f
      obtain ⟨a,b,rfl⟩ := holNamedDihedralAutomorphismsExact (by decide : 3≤4) f
      rw [holNamedDihedralAutomorphism_r]
      exact (by decide : ∀ a : (ZMod 4)ˣ, DihedralGroup.r (↑a*2)=DihedralGroup.r (2 : ZMod 4)) a

theorem holNamedD4HolomorphCentreCard : Nat.card (center (HolomorphGroup (DihedralGroup 4)))=2 := by
  rw [Nat.card_congr (holNamedCentreIsFixed _),Nat.card_congr (Equiv.subtypeEquivRight holNamedD4FixedByAll),
    Nat.card_eq_fintype_card]
  decide

theorem holNamedD4HolomorphNotSquare : ¬ Nonempty (HolomorphGroup (DihedralGroup 4) ≃* DihedralGroup 4 × DihedralGroup 4) := by
  rintro ⟨e⟩
  have d4 : Nat.card (center (DihedralGroup 4))=2 := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight (fun g : DihedralGroup 4 => mem_center_iff.trans
      ((by decide : ∀ g : DihedralGroup 4, (∀ a : DihedralGroup 4, a*g=g*a) ↔
        g=1 ∨ g=DihedralGroup.r 2) g))),Nat.card_eq_fintype_card]
    decide
  have eq := Nat.card_congr (Subgroup.centerCongr e).toEquiv
  rw [holNamedD4HolomorphCentreCard,Subgroup.center_prod,
    Nat.card_congr (Subgroup.prodEquiv _ _).toEquiv,Nat.card_prod,d4] at eq
  omega

theorem holNamedS3LeftAndRightNotEqual :
    Subgroup.centralizer (HolLeftTranslations AutomorphismsS3 : Set (Equiv.Perm AutomorphismsS3)) =
      HolRightTranslations AutomorphismsS3 ∧
    HolLeftTranslations AutomorphismsS3 ⊓ HolRightTranslations AutomorphismsS3=⊥ ∧
    holLeftTranslation AutomorphismsS3 automorphismsS3t12 * holLeftTranslation AutomorphismsS3 automorphismsS3cycle ≠
      holLeftTranslation AutomorphismsS3 automorphismsS3cycle * holLeftTranslation AutomorphismsS3 automorphismsS3t12 := by
  refine ⟨holLeftCentraliserByValue _,?_,?_⟩
  · rw [holLeftRightIntersection,automorphismsS3CentreTrivial,Subgroup.map_bot]
  · rw [← map_mul,← map_mul]
    exact (holLeftTranslationInjective _).ne (by decide)

end NamedHolomorphGroups

end

section

section NamedNormaliserFiveCycle

open Subgroup Equiv.Perm
open Arche.Lessons.Products.SemidirectProducts
open Arche.Lessons.Products.SemidirectFamilies

private def holNamedFiveCycle : Equiv.Perm (ZMod 5) := familyEx19Step 5
private def holNamedFiveMultiplier : (ZMod 5)ˣ := ⟨2,3,by decide,by decide⟩

private def holNamedFiveFourCycle : Equiv.Perm (ZMod 5) :=
  semiNamedAffinePerm (ZMod 5) 0 holNamedFiveMultiplier

theorem holNamedFiveConjugationAndCycles :
    holNamedFiveCycle 0=1 ∧ holNamedFiveCycle 1=2 ∧ holNamedFiveCycle 2=3 ∧
    holNamedFiveCycle 3=4 ∧ holNamedFiveCycle 4=0 ∧ holNamedFiveFourCycle 1=2 ∧ holNamedFiveFourCycle 2=4 ∧ holNamedFiveFourCycle 4=3 ∧
    holNamedFiveFourCycle 3=1 ∧ holNamedFiveFourCycle 0=0 ∧
    holNamedFiveFourCycle*holNamedFiveCycle*holNamedFiveFourCycle⁻¹=holNamedFiveCycle^2 := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,?_⟩
  ext x
  rw [pow_two]
  change (2 : ZMod 5)*((1 : ZMod 5)*(3*(x-0))+1)+0=1*(1*x+1)+1
  simp only [sub_zero,add_zero]
  exact (by decide : ∀ x : ZMod 5, 2*(1*(3*x)+1)=1*(1*x+1)+1) x

private def holNamedFiveWords : Finset (Equiv.Perm (ZMod 5)) :=
  (Finset.univ : Finset (Fin 5 × Fin 4)).image
    (fun p => holNamedFiveCycle ^ p.1.val * holNamedFiveFourCycle ^ p.2.val)

theorem holNamedFiveNormaliserGenerated :
    Subgroup.normalizer (zpowers holNamedFiveCycle : Set (Equiv.Perm (ZMod 5))) =
      Subgroup.closure ({holNamedFiveCycle,holNamedFiveFourCycle} : Set (Equiv.Perm (ZMod 5))) := by
  change Subgroup.normalizer (exercise19Translations 5 : Set (Equiv.Perm (ZMod 5))) = _
  rw [exercise19NormalizerByRecurrence]
  apply le_antisymm ?_ ?_
  · rintro p ⟨⟨b,a⟩,rfl⟩
    have words : ∀ (b : ZMod 5) (a : (ZMod 5)ˣ),
        semiNamedAffinePerm (ZMod 5) b a ∈ holNamedFiveWords := by decide
    obtain ⟨⟨i,j⟩,_,eq⟩ := Finset.mem_image.mp (words b.toAdd a)
    change holNamedFiveCycle ^ i.val * holNamedFiveFourCycle ^ j.val =
      semiNamedToAffinePerm (ZMod 5) ⟨b,a⟩ at eq
    rw [← eq]
    exact mul_mem (pow_mem (subset_closure (by simp)) _) (pow_mem (subset_closure (by simp)) _)
  · apply (Subgroup.closure_le _).mpr
    intro p hp
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl
    · exact ⟨semiNamedAffinePair (ZMod 5) 1 1,rfl⟩
    · exact ⟨semiNamedAffinePair (ZMod 5) 0 holNamedFiveMultiplier,rfl⟩

theorem holNamedFiveNormaliserAndIndex :
    Nat.card (Subgroup.normalizer (zpowers holNamedFiveCycle : Set (Equiv.Perm (ZMod 5))))=20 ∧
    (Subgroup.normalizer (zpowers holNamedFiveCycle : Set (Equiv.Perm (ZMod 5)))).index=6 := by
  have count : Nat.card (Subgroup.normalizer (zpowers holNamedFiveCycle : Set (Equiv.Perm (ZMod 5))))=20 :=
    exercise19NormalizerOrder 5
  have ambient : Nat.card (Equiv.Perm (ZMod 5))=120 := holNamedFiveOpeningProper.2.1
  have eq := (Subgroup.normalizer (zpowers holNamedFiveCycle : Set (Equiv.Perm (ZMod 5)))).index_mul_card
  rw [count,ambient] at eq
  exact ⟨count,by omega⟩

private def holNamedFiveSylow : Sylow 5 (Equiv.Perm (ZMod 5)) := by
  let T := zpowers holNamedFiveCycle
  have count : Nat.card T=5^1 := (exercise19TranslationsHavePrimeOrder 5).1
  apply (IsPGroup.of_card count).toSylow
  have count' := T.index_mul_card
  rw [count,holNamedFiveOpeningProper.2.1] at count'
  have idx : T.index=24 := by omega
  rw [idx]
  decide

private theorem holNamedFiveSylowSubgroup :
    (holNamedFiveSylow : Subgroup (Equiv.Perm (ZMod 5)))=zpowers holNamedFiveCycle := rfl

theorem holNamedFiveConjugateSubgroupCount : Nat.card (Sylow 5 (Equiv.Perm (ZMod 5)))=6 := by
  have eq := Sylow.card_eq_card_quotient_normalizer holNamedFiveSylow
  change Nat.card (Sylow 5 (Equiv.Perm (ZMod 5))) =
    (Subgroup.normalizer ((holNamedFiveSylow : Subgroup (Equiv.Perm (ZMod 5))) :
      Set (Equiv.Perm (ZMod 5)))).index at eq
  rw [holNamedFiveSylowSubgroup] at eq
  exact eq.trans holNamedFiveNormaliserAndIndex.2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem holNamedFiveCycleCount :
    (Finset.univ.filter (fun p : Equiv.Perm (Fin 5) => p^5=1 ∧ p≠1)).card=24 := by decide

end NamedNormaliserFiveCycle

end

section

section NamedDicyclicWitness

open QuaternionGroup

abbrev HolNamedDic3 := QuaternionGroup 3

private def holNamedDic3Aut (u : (ZMod 6)ˣ) (b : ZMod 6) : MulAut HolNamedDic3 where
  toFun
    | .a i => .a ((u : ZMod 6)*i)
    | .xa i => .xa ((u : ZMod 6)*i+b)
  invFun
    | .a i => .a ((↑u⁻¹ : ZMod 6)*i)
    | .xa i => .xa ((↑u⁻¹ : ZMod 6)*(i-b))
  left_inv x := by
    have unit : (↑u⁻¹ : ZMod 6)*(u : ZMod 6)=1 := by rw [← Units.val_mul,inv_mul_cancel,Units.val_one]
    cases x with
    | a _ => simp only [← mul_assoc,unit,one_mul]
    | xa _ => simp only [add_sub_cancel_right,← mul_assoc,unit,one_mul]
  right_inv x := by
    have unit : (u : ZMod 6)*(↑u⁻¹ : ZMod 6)=1 := by rw [← Units.val_mul,mul_inv_cancel,Units.val_one]
    cases x with
    | a _ => simp only [← mul_assoc,unit,one_mul]
    | xa _ => simp only [← mul_assoc,unit,one_mul,sub_add_cancel]
  map_mul' x y := by
    cases x <;> cases y <;> simp only [a_mul_a,a_mul_xa,xa_mul_a,xa_mul_xa,a.injEq,xa.injEq]
    · ring
    · ring
    · ring
    · have half := (by decide : ∀ u : (ZMod 6)ˣ, (u : ZMod 6)*3=3) u
      change (u : ZMod 6)*(3+_ - _) = 3+_ - _
      rw [mul_sub,mul_add,half]
      ring

private theorem holNamedDic3AutInjective :
    Function.Injective (fun p : (ZMod 6)ˣ × ZMod 6 => holNamedDic3Aut p.1 p.2) := by
  intro p q eq
  have rot := congrArg (fun f : MulAut HolNamedDic3 => f (.a 1)) eq
  have reflImage := congrArg (fun f : MulAut HolNamedDic3 => f (.xa 0)) eq
  change QuaternionGroup.a ((p.1 : ZMod 6)*1)=QuaternionGroup.a ((q.1 : ZMod 6)*1) at rot
  change QuaternionGroup.xa ((p.1 : ZMod 6)*0+p.2)=QuaternionGroup.xa ((q.1 : ZMod 6)*0+q.2) at reflImage
  simp only [mul_one,a.injEq] at rot
  simp only [mul_zero,zero_add,xa.injEq] at reflImage
  exact Prod.ext (Units.ext rot) reflImage

private theorem holNamedDic3AutSurjective :
    Function.Surjective (fun p : (ZMod 6)ˣ × ZMod 6 => holNamedDic3Aut p.1 p.2) := by
  intro f
  have six : orderOf (f (.a 1))=6 := by
    rw [MulEquiv.orderOf_eq,orderOf_a_one]
  have four : orderOf (f (.xa 0))=4 := by rw [MulEquiv.orderOf_eq,orderOf_xa]
  obtain ⟨u,hr⟩ : ∃ u : (ZMod 6)ˣ, f (.a 1)=.a (u : ZMod 6) := by
    cases h : f (.a 1) with
    | a i =>
      have order := six
      rw [h,orderOf_a] at order
      have count : ∀ i : ZMod 6, 6 / (6).gcd i.val=6 → ∃ u : (ZMod 6)ˣ, (u : ZMod 6)=i := by decide
      obtain ⟨u,rfl⟩ := count i order
      exact ⟨u,rfl⟩
    | xa i =>
      rw [h,orderOf_xa] at six
      contradiction
  obtain ⟨b,hs⟩ : ∃ b : ZMod 6, f (.xa 0)=.xa b := by
    cases h : f (.xa 0) with
    | a i =>
      rw [h,orderOf_a] at four
      exact ((by decide : ∀ i : ZMod 6, 6 / (6).gcd i.val ≠ 4) i four).elim
    | xa i => exact ⟨i,rfl⟩
  have images (i : ZMod 6) : f (.a i)=.a ((u : ZMod 6)*i) := by
    have hw : (QuaternionGroup.a i : HolNamedDic3) = (QuaternionGroup.a 1)^i.val := by
      rw [a_one_pow,ZMod.natCast_zmod_val]
    have form : ∀ (u : (ZMod 6)ˣ) (i : ZMod 6), (QuaternionGroup.a (u : ZMod 6) : HolNamedDic3)^i.val =
        QuaternionGroup.a ((u : ZMod 6)*i) := by decide
    rw [hw,map_pow,hr,form]
  refine ⟨(u,b),MulEquiv.ext (fun x => ?_)⟩
  cases x with
  | a i => exact (images i).symm
  | xa i =>
      calc
        holNamedDic3Aut u b (.xa i) = .xa ((u : ZMod 6)*i+b) := rfl
        _ = f (.xa 0 * .a i) := by rw [map_mul,hs,images,xa_mul_a,add_comm]
        _ = f (.xa i) := by rw [xa_mul_a,zero_add]

theorem holNamedDic3AutomorphismsCard : Nat.card (MulAut HolNamedDic3)=12 :=
  (Nat.card_congr (Equiv.ofBijective _ ⟨holNamedDic3AutInjective,holNamedDic3AutSurjective⟩).symm).trans
    (Nat.card_eq_fintype_card.trans (by decide))

theorem holNamedD6Dic3Nonisomorphic : ¬ Nonempty (DihedralGroup 6 ≃* HolNamedDic3) := by
  rintro ⟨e⟩
  have x : orderOf (e.symm (QuaternionGroup.xa 0))=4 := (e.symm.orderOf_eq _).trans (orderOf_xa _)
  cases eq : e.symm (QuaternionGroup.xa 0) with
  | r i =>
    rw [eq,DihedralGroup.orderOf_r] at x
    exact (by decide : ∀ i : ZMod 6, 6 / Nat.gcd 6 i.val ≠ 4) i x
  | sr i =>
    rw [eq,DihedralGroup.orderOf_sr] at x
    contradiction

end NamedDicyclicWitness

end

section

section NamedIntegerAndFiniteWitnesses

open Subgroup
open Arche.Lessons.Products.SemidirectProducts
open Arche.Lessons.Products.InternalDirectProduct
open Arche.Lessons.Homomorphisms.Automorphisms
open Arche.Lessons.Cosets.CentreAndCentralisers

private theorem holNamedIntegerNegativeSign :
    semiNamedReflection ℤ (Multiplicative.ofAdd 1)=automorphismsIntegerNeg := by
  apply MulEquiv.ext
  intro x
  apply Multiplicative.toAdd.injective
  change (-1 : ℤ)^(1 : ZMod 2).val*x.toAdd = -x.toAdd
  rw [show (1 : ZMod 2).val=1 by decide,pow_one,neg_one_mul]

private theorem holNamedIntegerReflectionBijective : Function.Bijective (semiNamedReflection ℤ) := by
  let j : SemiNamedC 2 := Multiplicative.ofAdd 1
  have signs : ∀ s : SemiNamedC 2, s=1 ∨ s=j := by decide
  have distinct : (1 : MulAut (Multiplicative ℤ))≠automorphismsIntegerNeg := by
    intro eq
    have check := congrArg (fun f : MulAut (Multiplicative ℤ) => (f (Multiplicative.ofAdd 1)).toAdd) eq
    change (1 : ℤ)=-1 at check
    omega
  have neg : semiNamedReflection ℤ j=automorphismsIntegerNeg := holNamedIntegerNegativeSign
  constructor
  · intro a b eq
    rcases signs a with rfl|rfl <;> rcases signs b with rfl|rfl
    · rfl
    · rw [map_one] at eq
      exact (distinct (eq.trans neg)).elim
    · rw [map_one] at eq
      exact (distinct (eq.symm.trans neg)).elim
    · rfl
  · intro f
    rcases (automorphismsIntegersExactlySigns f).2.2 with rfl|rfl
    · exact ⟨1,map_one _⟩
    · exact ⟨j,holNamedIntegerNegativeSign⟩

noncomputable def holNamedIntegerHolomorphIsInfiniteDihedral :
    SemiNamedDihedral ℤ ≃* HolomorphGroup (Multiplicative ℤ) :=
  SemidirectProduct.congr (MulEquiv.refl _)
    (MulEquiv.ofBijective (semiNamedReflection ℤ) holNamedIntegerReflectionBijective) (fun _ => rfl)

theorem holNamedIntegerNormalizerIsSigned (p : Equiv.Perm (Multiplicative ℤ))
    (h : p ∈ Subgroup.normalizer (HolLeftTranslations (Multiplicative ℤ) : Set (Equiv.Perm (Multiplicative ℤ)))) :
    ∃ b : ℤ, (∀ x : ℤ, (p (Multiplicative.ofAdd x)).toAdd=x+b) ∨
      ∀ x : ℤ, (p (Multiplicative.ofAdd x)).toAdd=-x+b := by
  rw [← holAffineImageIsNormalizer] at h
  obtain ⟨⟨b,f⟩,rfl⟩ := h
  refine ⟨b.toAdd,?_⟩
  rcases (automorphismsIntegersExactlySigns f).2.2 with rfl|rfl
  · exact Or.inl (fun x => by change b.toAdd+x=x+b.toAdd; exact add_comm _ _)
  · exact Or.inr (fun x => by change b.toAdd+-x=-x+b.toAdd; exact add_comm _ _)

theorem holNamedIntegerHolomorphCentre : center (HolomorphGroup (Multiplicative ℤ))=⊥ := by
  apply le_antisymm ?_ bot_le
  intro u h
  obtain ⟨fixed,ha⟩ := (holCentreByFactors _ _).mp h
  have neg := (automorphismsIntegersFixedPointFreeDifference.1 u.left.toAdd).mp
    (congrArg Multiplicative.toAdd (fixed automorphismsIntegerNeg))
  exact Subgroup.mem_bot.mpr (SemidirectProduct.ext (Multiplicative.toAdd.injective neg) ha)

private def holNamedTransport {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    HolomorphGroup G ≃* HolomorphGroup H :=
  SemidirectProduct.congr e (MulAut.congr e) (fun _ => MulEquiv.ext (fun x => by simp))

private def holNamedV4Product : SemiNamedC 2 × SemiNamedC 2 ≃* AutomorphismsV4 where
  toFun p := Multiplicative.ofAdd (p.1.toAdd,p.2.toAdd)
  invFun v := (Multiplicative.ofAdd v.toAdd.1,Multiplicative.ofAdd v.toAdd.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

theorem holNamedC2Card : Nat.card (HolomorphGroup (SemiNamedC 2))=2 := by
  rw [holNamedCard,automorphismsSmallCyclicCounts.1,mul_one,Nat.card_eq_fintype_card]
  decide

theorem holNamedFirstProductCounterexample :
    Nat.card (HolomorphGroup (SemiNamedC 2 × SemiNamedC 2))=24 ∧
    Nat.card (HolomorphGroup (SemiNamedC 2) × HolomorphGroup (SemiNamedC 2))=4 := by
  rw [Nat.card_congr (holNamedTransport holNamedV4Product).toEquiv,
    holNamedV4AllPermutations.1,Nat.card_prod,holNamedC2Card]
  decide

theorem holNamedSecondProductCounterexample :
    Nat.card (HolomorphGroup (AutomorphismsS3 × SemiNamedC 2))=144 ∧
    Nat.card (HolomorphGroup AutomorphismsS3 × HolomorphGroup (SemiNamedC 2))=72 := by
  let e : (AutomorphismsS3 × SemiNamedC 2) ≃* DihedralGroup 6 :=
    MulEquiv.prodComm.trans internalHexagonSplitsByNamedFactors.symm
  rw [Nat.card_congr (holNamedTransport e).toEquiv,holNamedNonabelianHolomorphCards.2.2.2.1,
    Nat.card_prod,holNamedNonabelianHolomorphCards.1,holNamedC2Card]
  decide

theorem holNamedC2OnlyInner :
    innerAutomorphisms (SemiNamedC 2)=⊤ ∧ ¬ Nonempty (HolomorphGroup (SemiNamedC 2) ≃* SemiNamedC 2 × SemiNamedC 2) := by
  have h := (automorphismsCyclicOuterEqualsAut 2).1
  refine ⟨Subgroup.eq_top_of_card_eq _ (h.trans automorphismsSmallCyclicCounts.1.symm),?_⟩
  rintro ⟨e⟩
  have eq := Nat.card_congr e.toEquiv
  rw [holNamedC2Card,Nat.card_prod] at eq
  have two : Nat.card (SemiNamedC 2)=2 := Nat.card_eq_fintype_card.trans (by decide)
  rw [two] at eq
  omega

theorem holNamedA4TrivialCentreDoesNotSuffice :
    center (alternatingGroup (Fin 4))=⊥ ∧
    ¬ Nonempty (HolomorphGroup (alternatingGroup (Fin 4)) ≃*
      alternatingGroup (Fin 4) × alternatingGroup (Fin 4)) := by
  refine ⟨?_,?_⟩
  · ext x
    change x ∈ (center (alternatingGroup (Fin 4)) : Set (alternatingGroup (Fin 4))) ↔ _
    rw [centreEx01A4Centre]
    simp
  · rintro ⟨e⟩
    have eq := Nat.card_congr e.toEquiv
    have card : Nat.card (alternatingGroup (Fin 4))=12 := by
      rw [Nat.card_eq_fintype_card,card_alternatingGroup,Fintype.card_fin]; decide
    rw [holNamedNonabelianHolomorphCards.2.2.2.2,Nat.card_prod,card] at eq
    omega

theorem holNamedC4CentreIsHalfTurn (g : SemiNamedC 4) :
    g ∈ holFixedByAllAutomorphisms (SemiNamedC 4) ↔ g=1 ∨ g=Multiplicative.ofAdd 2 := by
  let inv : MulAut (SemiNamedC 4) :=
    { toFun := fun x => x⁻¹
      invFun := fun x => x⁻¹
      left_inv := inv_inv
      right_inv := inv_inv
      map_mul' := fun a b => (mul_inv_rev a b).trans (mul_comm _ _) }
  constructor
  · intro fixed
    exact (by decide : ∀ g : SemiNamedC 4, g⁻¹=g → g=1 ∨ g=Multiplicative.ofAdd 2) g (fixed inv)
  · rintro (rfl|rfl)
    · exact (holFixedByAllAutomorphisms _).one_mem
    · intro f
      let h : SemiNamedC 4 := Multiplicative.ofAdd 2
      have square : f h^2=1 := by rw [← map_pow,show h^2=1 by decide,map_one]
      have nonone : f h≠1 := fun hv => (by decide : h≠1) (f.injective (hv.trans (map_one f).symm))
      exact (by decide : ∀ q : SemiNamedC 4, q^2=1 → q≠1 → q=Multiplicative.ofAdd 2) _ square nonone

theorem holNamedC4HolomorphCentreByTranslation (u : HolomorphGroup (SemiNamedC 4)) :
    u ∈ Subgroup.center (HolomorphGroup (SemiNamedC 4)) ↔
      (u.left=1 ∨ u.left=Multiplicative.ofAdd 2) ∧ u.right=1 := by
  rw [holCentreByFactors,holNamedC4CentreIsHalfTurn]

end NamedIntegerAndFiniteWitnesses

end

section

section NamedIdentifications

open Subgroup
open Arche.Lessons.Products.SemidirectProducts
open Arche.Lessons.Products.InternalDirectProduct
open Arche.Lessons.Homomorphisms.Automorphisms

noncomputable def holNamedC2IsC2 : HolomorphGroup (SemiNamedC 2) ≃* SemiNamedC 2 := by
  let : Subsingleton (MulAut (SemiNamedC 2)) :=
    (Nat.card_eq_one_iff_unique.mp automorphismsSmallCyclicCounts.1).1
  exact
    { toFun := SemidirectProduct.left
      invFun := fun g => ⟨g,1⟩
      left_inv := fun u => SemidirectProduct.ext rfl (Subsingleton.elim _ _)
      right_inv := fun _ => rfl
      map_mul' := fun p q => by
        change p.left*p.right q.left=p.left*q.left
        rw [show p.right=1 from Subsingleton.elim _ _]
        rfl }

noncomputable def holNamedC3IsS3 : HolomorphGroup (SemiNamedC 3) ≃* AutomorphismsS3 :=
  (holCyclicAsAffinePairs 3).symm.trans ((semiNamedAffineGroupByComposition (ZMod 3)).trans
    (holNamedC3AffineDihedral.symm.trans ((semiNamedMathlibDihedralIso 3).symm.trans semiNamedTriangleIso)))

noncomputable def holNamedC4IsD4 : HolomorphGroup (SemiNamedC 4) ≃* DihedralGroup 4 :=
  (holCyclicAsAffinePairs 4).symm.trans
    ((semiNamedAffineGroupByComposition (ZMod 4)).trans holNamedC4AffineDihedral.symm)

noncomputable def holNamedC6IsS3TimesC2 : HolomorphGroup (SemiNamedC 6) ≃* AutomorphismsS3 × SemiNamedC 2 :=
  (holCyclicAsAffinePairs 6).symm.trans ((semiNamedAffineGroupByComposition (ZMod 6)).trans
    (holNamedC6AffineDihedral.symm.trans (internalHexagonSplitsByNamedFactors.trans MulEquiv.prodComm)))

noncomputable def holNamedC8KleinComplement :
    (SemiNamedC 8 ⋊[(semiNamedScalarAction (ZMod 8)).comp holNamedMod8UnitsKlein.toMonoidHom]
      (SemiNamedC 2 × SemiNamedC 2)) ≃* HolomorphGroup (SemiNamedC 8) :=
  (SemidirectProduct.congr (MulEquiv.refl _) holNamedMod8UnitsKlein (fun _ => rfl)).trans
    (holCyclicAsAffinePairs 8)

theorem holNamedAGLThreeBinaryCard :
    Nat.card (HolomorphGroup (Multiplicative (Fin 3 → ZMod 2)))=8*7*6*4 := by
  rw [holElementaryOrder]
  simp [Fin.prod_univ_succ]

private theorem holNamedD4BaseCentreCard : Nat.card (center (DihedralGroup 4))=2 := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight (fun g : DihedralGroup 4 => mem_center_iff.trans
    ((by decide : ∀ g : DihedralGroup 4, (∀ a : DihedralGroup 4, a*g=g*a) ↔
      g=1 ∨ g=DihedralGroup.r 2) g))),Nat.card_eq_fintype_card]
  decide

private theorem holNamedTwoTranslationImageLeHolomorph (G : Type*) [Group G] :
    (holTwoTranslations G).range ≤ (holAffineRepresentation G).range := by
  rintro _ ⟨⟨g,h⟩,rfl⟩
  exact ⟨⟨g*h⁻¹,MulAut.conj h⟩,(holTwoTranslationsLeftInner G g h).symm⟩

theorem holNamedD4TwoTranslationsAndIndex :
    Nat.card (holTwoTranslations (DihedralGroup 4)).range=32 ∧
    (holTwoTranslations (DihedralGroup 4)).range.relIndex
      (holAffineRepresentation (DihedralGroup 4)).range=2 := by
  have card : Nat.card (holTwoTranslations (DihedralGroup 4)).range=32 := by
    rw [holTwoTranslationsCard,DihedralGroup.nat_card,holNamedD4BaseCentreCard]
    decide
  refine ⟨card,?_⟩
  have index := ((holTwoTranslations (DihedralGroup 4)).range).relIndex_mul_card
    (holAffineRepresentation (DihedralGroup 4)).range
  rw [inf_eq_left.mpr (holNamedTwoTranslationImageLeHolomorph _),card,
    Nat.card_congr (MonoidHom.ofInjective (holAffineRepresentationInjective (DihedralGroup 4))).symm.toEquiv,
    holNamedNonabelianHolomorphCards.2.1] at index
  omega

theorem holNamedD6CentralShift (a : MulAut (DihedralGroup 6)) :
    holNamedDihedralAutomorphism (1 : (ZMod 6)ˣ) 3 * a =
        a * holNamedDihedralAutomorphism (1 : (ZMod 6)ˣ) 3 := by
  obtain ⟨u,b,rfl⟩ := holNamedDihedralAutomorphismsExact (by decide : 3≤6) a
  rw [holNamedDihedralAutomorphism_mul,holNamedDihedralAutomorphism_mul,one_mul,mul_one,
    Units.val_one,one_mul,(by decide : ∀ u : (ZMod 6)ˣ, (u : ZMod 6)*3=3) u,add_comm b 3]

end NamedIdentifications

end

section

section HolomorphExerciseCyclicTables

open Arche.Lessons.Products.SemidirectProducts

private def holExerciseUnit (n a : ℕ) (coprime : Nat.Coprime a n) : (ZMod n)ˣ :=
  ZMod.unitOfCoprime a coprime

private def holExerciseSevenTwo := holExerciseUnit 7 2 (by decide)
private def holExerciseSevenThree := holExerciseUnit 7 3 (by decide)
private def holExerciseSevenFive := holExerciseUnit 7 5 (by decide)
private def holExerciseSevenSix := holExerciseUnit 7 6 (by decide)

abbrev HolExerciseCyclicPair (n : ℕ) := SemiNamedAffine (ZMod n)
def holExerciseAt {n : ℕ} (b : ZMod n) (a : (ZMod n)ˣ) : HolExerciseCyclicPair n :=
  semiNamedAffinePair (ZMod n) b a

private theorem holExerciseAtMul {n : ℕ} (b d : ZMod n) (a c : (ZMod n)ˣ) :
    holExerciseAt b a * holExerciseAt d c=holExerciseAt (b+(a : ZMod n)*d) (a*c) :=
  semiNamedAffinePair_mul _ _ _ _ _

private theorem holExerciseAtPow {n : ℕ} (b : ZMod n) (a : (ZMod n)ˣ) (k : ℕ) :
    (holExerciseAt b a)^k =
      holExerciseAt ((∑ i ∈ Finset.range k, (a : ZMod n)^i) * b) (a^k) := by
  induction k with
  | zero =>
    simp only [pow_zero,Finset.range_zero,Finset.sum_empty,zero_mul]
    rfl
  | succ k ih =>
    rw [pow_succ,ih,holExerciseAtMul,Finset.sum_range_succ,add_mul,pow_succ]
    rw [Units.val_pow_eq_pow_val]

private theorem holExerciseAtSquare {n : ℕ} (b : ZMod n) (a : (ZMod n)ˣ) :
    (holExerciseAt b a)^2=holExerciseAt ((1+(a : ZMod n))*b) (a^2) := by
  rw [pow_two,holExerciseAtMul,pow_two,add_mul,one_mul]

private theorem holExerciseFiniteOrderTest {G : Type*} [Group G] (g : G) (k : ℕ) (positive : 0<k)
    (period : g^k=1) (minimal : ∀ i : Fin k, 0 < i.val → g^i.val≠1) : orderOf g=k :=
  (orderOf_eq_iff positive).mpr ⟨period,fun i hi hip => minimal ⟨i,hi⟩ hip⟩

theorem holExercise01Arithmetic :
    holExerciseAt 2 holExerciseSevenThree * holExerciseAt 1 holExerciseSevenFive=holExerciseAt 5 1 ∧
    holExerciseAt 1 holExerciseSevenFive * holExerciseAt 2 holExerciseSevenThree=holExerciseAt 4 1 ∧
    (holExerciseAt 2 holExerciseSevenThree)⁻¹=holExerciseAt 4 holExerciseSevenFive ∧
    holExerciseAt 2 holExerciseSevenThree * holExerciseAt 1 1 *
      (holExerciseAt 2 holExerciseSevenThree)⁻¹=holExerciseAt 3 1 := by
  have inv : (holExerciseAt 2 holExerciseSevenThree)⁻¹=holExerciseAt 4 holExerciseSevenFive := by
    apply inv_eq_of_mul_eq_one_right
    rw [holExerciseAtMul]
    exact congrArg₂ holExerciseAt (by decide : (2 : ZMod 7)+(holExerciseSevenThree : ZMod 7)*4=0)
      (by decide : holExerciseSevenThree*holExerciseSevenFive=1)
  simp only [inv,holExerciseAtMul]
  exact ⟨congrArg₂ holExerciseAt (by decide) (by decide),
    congrArg₂ holExerciseAt (by decide) (by decide),True.intro,
    congrArg₂ holExerciseAt (by decide) (by decide)⟩

theorem holExercise01Orders :
    orderOf (holExerciseAt 4 holExerciseSevenSix)=2 ∧
    orderOf (holExerciseAt 1 holExerciseSevenTwo)=3 ∧
    orderOf (holExerciseAt 2 holExerciseSevenThree)=6 := by
  refine ⟨?_,?_,?_⟩
  · let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact orderOf_eq_prime (by rw [holExerciseAtSquare]; exact congrArg₂ holExerciseAt (by decide) (by decide)) (by decide)
  · let : Fact (Nat.Prime 3) := ⟨by decide⟩
    exact orderOf_eq_prime (by rw [holExerciseAtPow]; exact congrArg₂ holExerciseAt (by decide) (by decide)) (by decide)
  · have scalarOrder : orderOf holExerciseSevenThree=6 :=
      holExerciseFiniteOrderTest _ _ (by decide) (by decide) (by decide)
    have divides := orderOf_dvd_of_pow_eq_one
      (show (holExerciseAt 2 holExerciseSevenThree)^6=1 by
        rw [holExerciseAtPow]
        exact congrArg₂ holExerciseAt (by decide) (by decide))
    apply Nat.dvd_antisymm divides
    have d := orderOf_map_dvd (SemidirectProduct.rightHom :
      HolExerciseCyclicPair 7 →* (ZMod 7)ˣ) (holExerciseAt 2 holExerciseSevenThree)
    change orderOf holExerciseSevenThree ∣ orderOf (holExerciseAt 2 holExerciseSevenThree) at d
    rwa [scalarOrder] at d

theorem holExercise01FixedPoint (x : ZMod 7) :
    semiNamedToAffinePerm (ZMod 7) (holExerciseAt 2 holExerciseSevenThree) x=3*x+2 ∧
    (semiNamedToAffinePerm (ZMod 7) (holExerciseAt 2 holExerciseSevenThree) x=x ↔ x=6) := by
  constructor
  · rfl
  · change (3 : ZMod 7)*x+2=x ↔ x=6
    let : Fact (Nat.Prime 7) := ⟨by decide⟩
    have nonzero : (2 : ZMod 7)≠0 := by decide
    constructor
    · intro h
      apply mul_left_cancel₀ nonzero
      have eq : (2 : ZMod 7)*x= -2 := by linear_combination h
      exact eq.trans (by decide)
    · rintro rfl
      decide

private def holExerciseOrderDisplay5 (b : ZMod 5) (a : (ZMod 5)ˣ) : ℕ :=
  if a=1 then if b=0 then 1 else 5 else if a=(-1 : (ZMod 5)ˣ) then 2 else 4

private def holExerciseOrderDisplay6 (b : ZMod 6) (a : (ZMod 6)ˣ) : ℕ :=
  if a=1 then if b=0 then 1 else if b=3 then 2 else if b=2 ∨ b=4 then 3 else 6 else 2

def holExerciseTranslationOrderDisplay8 (b : ZMod 8) : ℕ :=
  if b=0 then 1 else if b=4 then 2 else if b=2 ∨ b=6 then 4 else 8

def holExerciseOrderDisplay8 (b : ZMod 8) (a : (ZMod 8)ˣ) : ℕ :=
  if a=1 then holExerciseTranslationOrderDisplay8 b else 2 * holExerciseTranslationOrderDisplay8 ((1+(a : ZMod 8))*b)

private theorem holExerciseOrder5 (b : ZMod 5) (a : (ZMod 5)ˣ) :
    orderOf (holExerciseAt b a)=holExerciseOrderDisplay5 b a := by
  apply holExerciseFiniteOrderTest
  · exact (by decide : ∀ b a, 0<holExerciseOrderDisplay5 b a) b a
  · rw [holExerciseAtPow]
    decide +revert
  · decide +revert

private theorem holExerciseOrder6 (b : ZMod 6) (a : (ZMod 6)ˣ) :
    orderOf (holExerciseAt b a)=holExerciseOrderDisplay6 b a := by
  apply holExerciseFiniteOrderTest
  · exact (by decide : ∀ b a, 0<holExerciseOrderDisplay6 b a) b a
  · rw [holExerciseAtPow]
    decide +revert
  · decide +revert

private theorem holExerciseOrderOfTranslation8 (b : ZMod 8) :
    orderOf (holExerciseAt b 1)=holExerciseTranslationOrderDisplay8 b := by
  apply holExerciseFiniteOrderTest
  · exact (by decide : ∀ b, 0<holExerciseTranslationOrderDisplay8 b) b
  · rw [holExerciseAtPow]
    decide +revert
  · decide +revert

theorem holExerciseOrder8 (b : ZMod 8) (a : (ZMod 8)ˣ) :
    orderOf (holExerciseAt b a)=holExerciseOrderDisplay8 b a := by
  by_cases ha : a=1
  · subst a
    change orderOf (holExerciseAt b 1)=holExerciseTranslationOrderDisplay8 b
    exact holExerciseOrderOfTranslation8 b
  · let f := holExerciseAt b a
    have scalar : orderOf a=2 := by
      let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      exact orderOf_eq_prime ((by decide : ∀ a : (ZMod 8)ˣ, a^2=1) a) ha
    have even : 2∣orderOf f := by
      have h := orderOf_map_dvd (SemidirectProduct.rightHom :
        HolExerciseCyclicPair 8 →* (ZMod 8)ˣ) f
      change orderOf a∣orderOf f at h
      rwa [scalar] at h
    have square : f^2=holExerciseAt ((1+(a : ZMod 8))*b) 1 := by
      rw [holExerciseAtSquare,(orderOf_eq_prime_iff.mp scalar).1]
    have eq := orderOf_pow f (n:=2)
    rw [square,holExerciseOrderOfTranslation8,Nat.gcd_eq_right even] at eq
    have display : holExerciseOrderDisplay8 b a = 2*holExerciseTranslationOrderDisplay8 ((1+(a : ZMod 8))*b) := by
      simp [holExerciseOrderDisplay8,ha]
    rw [display,eq,mul_comm]
    exact (Nat.div_mul_cancel even).symm

private local instance (n : ℕ) [NeZero n] : Fintype (HolExerciseCyclicPair n) :=
  Fintype.ofEquiv _ SemidirectProduct.equivProd.symm

private theorem holExerciseTransferOrderCount (n : ℕ) [NeZero n] (display : ZMod n → (ZMod n)ˣ → ℕ)
    (verified : ∀ b a, orderOf (holExerciseAt b a)=display b a) (k : ℕ) :
    Nat.card {g : HolExerciseCyclicPair n // orderOf g=k} =
      Fintype.card {g : HolExerciseCyclicPair n // display g.left.toAdd g.right=k} :=
  (Nat.card_congr (Equiv.subtypeEquivRight (fun g => by
    change orderOf (holExerciseAt g.left.toAdd g.right)=k ↔ _
    rw [verified]))).trans Nat.card_eq_fintype_card

theorem holExercise02OrderTable :
    (∀ k : Fin 9, Nat.card {g : HolExerciseCyclicPair 5 // orderOf g=k.val}=
      (![0,1,5,0,10,4,0,0,0] : Fin 9 → ℕ) k) ∧
    (∀ k : Fin 9, Nat.card {g : HolExerciseCyclicPair 6 // orderOf g=k.val}=
      (![0,1,7,2,0,0,2,0,0] : Fin 9 → ℕ) k) ∧
    (∀ k : Fin 9, Nat.card {g : HolExerciseCyclicPair 8 // orderOf g=k.val}=
      (![0,1,15,0,8,0,0,0,8] : Fin 9 → ℕ) k) := by
  refine ⟨?_,?_,?_⟩
  · simp only [holExerciseTransferOrderCount 5 _ holExerciseOrder5]
    decide
  · simp only [holExerciseTransferOrderCount 6 _ holExerciseOrder6]
    decide
  · simp only [holExerciseTransferOrderCount 8 _ holExerciseOrder8]
    decide

end HolomorphExerciseCyclicTables

end

section

section HolomorphExerciseCyclicCentre

open Arche.Lessons.Products.SemidirectProducts

private theorem holExercise10Coordinates {n : ℕ} (a : (ZMod n)ˣ) (b : ZMod n) :
    holCyclicAsAffinePairs n (semiNamedAffinePair (ZMod n) b a)∈
      Subgroup.center (HolomorphGroup (Multiplicative (ZMod n))) ↔
      a=1 ∧ ∀ u : (ZMod n)ˣ, (u : ZMod n)*b=b := by
  rw [holCentreByFactors]
  change ((∀ f : MulAut (Multiplicative (ZMod n)), f (Multiplicative.ofAdd b)=Multiplicative.ofAdd b) ∧
    holCyclicMultipliersAreAutomorphisms n a=1) ↔ _
  constructor
  · intro h
    refine ⟨(holCyclicMultipliersAreAutomorphisms n).injective (h.2.trans (map_one _).symm),fun u => ?_⟩
    exact congrArg Multiplicative.toAdd (h.1 (holCyclicMultipliersAreAutomorphisms n u))
  · rintro ⟨rfl,h⟩
    refine ⟨fun f => ?_,map_one _⟩
    obtain ⟨u,rfl⟩ := (holCyclicMultipliersAreAutomorphisms n).surjective f
    exact Multiplicative.toAdd.injective (h u)

private theorem holExercise10FixedImpliesDouble {n : ℕ} (b : ZMod n)
    (fixed : ∀ a : (ZMod n)ˣ, (a : ZMod n)*b=b) : b+b=0 := by
  have neg := fixed (-1)
  rw [Units.val_neg,Units.val_one,neg_one_mul] at neg
  linear_combination -neg

theorem holExercise10OddCentre {n : ℕ} (odd : Odd n) (a : (ZMod n)ˣ) (b : ZMod n) :
    holCyclicAsAffinePairs n (semiNamedAffinePair (ZMod n) b a)∈
      Subgroup.center (HolomorphGroup (Multiplicative (ZMod n))) ↔ a=1 ∧ b=0 := by
  rw [holExercise10Coordinates]
  constructor
  · exact fun ⟨ha,hb⟩ => ⟨ha,(ZMod.add_self_eq_zero_iff_eq_zero odd).mp (holExercise10FixedImpliesDouble _ hb)⟩
  · rintro ⟨ha,rfl⟩
    exact ⟨ha,fun _ => mul_zero _⟩

private theorem holExercise10EvenHalfFixed (m : ℕ) (u : (ZMod (2*m))ˣ) :
    (u : ZMod (2*m))*(m : ZMod (2*m))=m := by
  rcases eq_zero_or_neZero m with rfl|hm
  · simp
  let : NeZero (2*m) := ⟨by have := hm.ne; omega⟩
  let f : ZMod (2*m) →+* ZMod 2 := ZMod.castHom (dvd_mul_right 2 m) _
  let a := (u : ZMod (2*m)).val
  have cast : f u.val=(a : ZMod 2) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val u.val]
    exact map_natCast _ _
  have notEven : ¬ 2∣a := by
    intro h
    have unit : (Units.map f.toMonoidHom u).val≠0 := (Units.map f.toMonoidHom u).ne_zero
    apply unit
    exact cast.trans ((ZMod.natCast_eq_zero_iff a 2).mpr h)
  obtain ⟨k,hk⟩ := Nat.not_even_iff_odd.mp (fun h => notEven (even_iff_two_dvd.mp h))
  have ha : (u : ZMod (2*m))=(2*(k : ZMod (2*m))+1) := by
    rw [← ZMod.natCast_zmod_val u.val]
    change (↑a : ZMod (2*m))=_
    rw [hk,Nat.cast_add,Nat.cast_mul]
    norm_num
  have zero : ((2 : ZMod (2*m))*(m : ZMod (2*m))) = 0 := by
    change ((↑(2 : ℕ) : ZMod (2*m))*(m : ZMod (2*m))) = 0
    rw [← Nat.cast_mul,ZMod.natCast_self]
  rw [ha]
  linear_combination (k : ZMod (2*m))*zero

theorem holExercise10EvenCentre (m : ℕ) (positive : 0 < m) (a : (ZMod (2*m))ˣ) (b : ZMod (2*m)) :
    holCyclicAsAffinePairs (2*m) (semiNamedAffinePair (ZMod (2*m)) b a)∈
      Subgroup.center (HolomorphGroup (Multiplicative (ZMod (2*m)))) ↔
      a=1 ∧ (b=0 ∨ b=(m : ZMod (2*m))) := by
  let : NeZero (2*m) := ⟨by omega⟩
  rw [holExercise10Coordinates]
  constructor
  · rintro ⟨ha,hb⟩
    refine ⟨ha,?_⟩
    have double := holExercise10FixedImpliesDouble b hb
    have d : 2*m∣(b.val+b.val) := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      simpa only [Nat.cast_add,ZMod.natCast_zmod_val] using double
    have d' : m∣b.val := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) (by simpa only [two_mul] using d)
    have small := ZMod.val_lt b
    have key : b.val=0 ∨ b.val=m := by
      obtain ⟨k,hk⟩ := d'
      rcases k with _|(_|k)
      · left; simp [hk]
      · right; simp [hk]
      · have ge : m*2 ≤ b.val := by rw [hk]; exact Nat.mul_le_mul_left m (by omega)
        omega
    rcases key with k|k
    · exact .inl ((ZMod.val_eq_zero b).mp k)
    · exact .inr (by rw [← ZMod.natCast_zmod_val b,k])
  · rintro ⟨ha,rfl|rfl⟩
    · exact ⟨ha,fun _ => mul_zero _⟩
    · exact ⟨ha,holExercise10EvenHalfFixed m⟩

end HolomorphExerciseCyclicCentre

end

section

section HolomorphExerciseLinearOrders

open Arche.Lessons.Products.SemidirectProducts
open Arche.Lessons.Homomorphisms.Automorphisms

private abbrev HolExVector (p n : ℕ) := Multiplicative (Fin n → ZMod p)

private theorem holExerciseLinearCard (p n : ℕ) :
    Nat.card (HolExVector p n)=p^n := by
  change Nat.card (Fin n → ZMod p)=_
  rw [Nat.card_fun,Nat.card_zmod,Nat.card_fin]

theorem holExercise03Orders :
    Nat.card (HolomorphGroup (HolExVector 2 3))=1344 ∧
    Nat.card (HolomorphGroup (HolExVector 3 2))=432 ∧
    Nat.card (HolomorphGroup (HolExVector 5 2))=12000 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [holElementaryOrder,holElementaryOrder,holElementaryOrder]
  decide

private theorem holExerciseFullForSmallParameters (p n : ℕ) [Fact (Nat.Prime p)]
    (positive : 0<n) (small : p^n=2 ∨ p^n=3 ∨ p^n=4) :
    (holAffineRepresentation (HolExVector p n)).range=⊤ := by
  have pLow := (Fact.out : Nat.Prime p).two_le
  have bound : p^n≤4 := by rcases small with h|h|h <;> omega
  have pBound : p≤4 := (Nat.le_self_pow (by omega : n≠0) p).trans bound
  have nBound : n≤2 := by
    by_contra! h
    have large : 8 ≤ p^n := calc
      8=2^3 := rfl
      _ ≤ p^3 := Nat.pow_le_pow_left pLow _
      _ ≤ p^n := Nat.pow_le_pow_right (by omega : 0<p) (by omega)
    omega
  have count : Nat.card (HolomorphGroup (HolExVector p n)) =
      Nat.card (Equiv.Perm (HolExVector p n)) := by
    rw [holElementaryOrder,Nat.card_perm,holExerciseLinearCard]
    interval_cases p <;> interval_cases n
    · decide
    · decide
    · decide
    · exfalso
      omega
    · exact False.elim ((by decide : ¬Nat.Prime 4) (Fact.out : Nat.Prime 4))
    · exact False.elim ((by decide : ¬Nat.Prime 4) (Fact.out : Nat.Prime 4))
  apply Subgroup.eq_top_of_card_eq
  exact (Nat.card_congr (MonoidHom.ofInjective
    (holAffineRepresentationInjective (HolExVector p n))).toEquiv.symm).trans count

theorem holExercise03FullPrecisely (p n : ℕ) [Fact (Nat.Prime p)] (positive : 0<n) :
    (holAffineRepresentation (HolExVector p n)).range=⊤ ↔ p^n=2 ∨ p^n=3 ∨ p^n=4 := by
  refine ⟨fun full => ?_,holExerciseFullForSmallParameters p n positive⟩
  rcases holNamedFullSymmetricClassification full with one|two|three|four
  · rw [holExerciseLinearCard] at one
    have lower := (Nat.le_self_pow (by omega : n≠0) p)
    have prime := (Fact.out : Nat.Prime p).two_le
    omega
  · obtain ⟨e⟩ := two
    exact .inl ((holExerciseLinearCard p n).symm.trans ((Nat.card_congr e.toEquiv.symm).trans (Nat.card_zmod 2)))
  · obtain ⟨e⟩ := three
    exact .inr (.inl ((holExerciseLinearCard p n).symm.trans ((Nat.card_congr e.toEquiv.symm).trans (Nat.card_zmod 3))))
  · obtain ⟨e⟩ := four
    have card4 : Nat.card AutomorphismsV4=4 := by
      change Nat.card (ZMod 2 × ZMod 2)=4
      rw [Nat.card_prod,Nat.card_zmod]
    exact .inr (.inr ((holExerciseLinearCard p n).symm.trans ((Nat.card_congr e.toEquiv.symm).trans card4)))

theorem holExercise03OneInThirty :
    ((holAffineRepresentation (HolExVector 2 3)).range).index=30 := by
  let R := (holAffineRepresentation (HolExVector 2 3)).range
  have rCard : Nat.card R=1344 := (Nat.card_congr (MonoidHom.ofInjective
    (holAffineRepresentationInjective (HolExVector 2 3))).toEquiv.symm).trans holExercise03Orders.1
  have h := R.index_mul_card
  rw [rCard,Nat.card_perm,holExerciseLinearCard] at h
  change R.index=30
  apply Nat.eq_of_mul_eq_mul_right (by decide : 0 < 1344)
  exact h.trans (by decide)

end HolomorphExerciseLinearOrders

end

section

section HolomorphExerciseCycleNormalizer

open Subgroup Equiv Equiv.Perm
open scoped Pointwise
open Arche.Lessons.Products.SemidirectProducts

private def holExerciseCycle (n : ℕ) : Equiv.Perm (ZMod n) :=
  semiNamedAffinePerm (ZMod n) 1 1

private def holExerciseTranslation (n : ℕ) : Multiplicative (ZMod n) →* Equiv.Perm (ZMod n) :=
  (semiNamedToAffinePerm (ZMod n)).comp SemidirectProduct.inl

private theorem holExerciseTranslationApply (n : ℕ) (b x : ZMod n) :
    holExerciseTranslation n (Multiplicative.ofAdd b) x=x+b := by
  change 1*x+b=x+b
  rw [one_mul]

private theorem holExerciseTranslationPowers (n : ℕ) :
    Subgroup.zpowers (holExerciseCycle n)=(holExerciseTranslation n).range := by
  have pow (k : ℤ) : (Multiplicative.ofAdd (1 : ZMod n))^k=Multiplicative.ofAdd (k : ZMod n) := by
    apply Multiplicative.toAdd.injective
    simp [toAdd_zpow,zsmul_eq_mul]
  ext g
  constructor
  · rintro ⟨k,rfl⟩
    exact ⟨_,map_zpow _ _ _⟩
  · rintro ⟨a,rfl⟩
    obtain ⟨k,hk⟩ := ZMod.intCast_surjective a.toAdd
    refine ⟨k,?_⟩
    change (holExerciseTranslation n (Multiplicative.ofAdd 1))^k=holExerciseTranslation n a
    rw [← map_zpow,pow,hk]
    rfl

theorem holExercise04NormalizerIsAffine (n : ℕ) :
    Subgroup.normalizer (Subgroup.zpowers (holExerciseCycle n) : Set (Equiv.Perm (ZMod n))) =
      SemiNamedAffineMaps (ZMod n) := by
  let e := (Multiplicative.toAdd : Multiplicative (ZMod n) ≃ ZMod n).permCongrHom
  have translated : (HolLeftTranslations (Multiplicative (ZMod n))).map e.toMonoidHom =
      Subgroup.zpowers (holExerciseCycle n) := by
    rw [holExerciseTranslationPowers]
    change ((holLeftTranslation (Multiplicative (ZMod n))).range).map e.toMonoidHom=_
    rw [MonoidHom.map_range]
    apply congrArg MonoidHom.range
      (show e.toMonoidHom.comp (holLeftTranslation (Multiplicative (ZMod n)))=holExerciseTranslation n from ?_)
    apply MonoidHom.ext
    intro b
    apply Equiv.ext
    intro x
    change b.toAdd+x=(holExerciseTranslation n (Multiplicative.ofAdd b.toAdd)) x
    rw [holExerciseTranslationApply,add_comm]
  have range : ((holAffineRepresentation (Multiplicative (ZMod n))).range).map e.toMonoidHom =
      SemiNamedAffineMaps (ZMod n) := by
    ext q
    constructor
    · rintro ⟨_,⟨u,rfl⟩,rfl⟩
      obtain ⟨⟨b,a⟩,rfl⟩ := (holCyclicAsAffinePairs n).surjective u
      refine ⟨semiNamedAffinePair (ZMod n) b.toAdd a,Equiv.ext (fun x => ?_)⟩
      change ((a : ZMod n)*x+b.toAdd)=_
      exact (holCyclicAffineFormula n a b.toAdd x).symm
    · rintro ⟨⟨b,a⟩,rfl⟩
      let g := holCyclicAsAffinePairs n (semiNamedAffinePair (ZMod n) b.toAdd a)
      refine ⟨holAffineRepresentation _ g,⟨g,rfl⟩,Equiv.ext (fun x => ?_)⟩
      exact holCyclicAffineFormula n a b.toAdd x
  have h := holMapNormalizer e (HolLeftTranslations (Multiplicative (ZMod n)))
  rw [← holAffineImageIsNormalizer,translated,range] at h
  exact h.symm

private theorem holExercise04CardOfNormalizer (n : ℕ) [NeZero n] :
    Nat.card (Subgroup.normalizer (Subgroup.zpowers (holExerciseCycle n) : Set (Equiv.Perm (ZMod n))))=n*n.totient := by
  rw [holExercise04NormalizerIsAffine,← Nat.card_congr (semiNamedAffineGroupByComposition _).toEquiv,
    Nat.card_congr (holCyclicAsAffinePairs n).toEquiv,holCyclicOrder]

@[instance_reducible] private def holExerciseCycleConjugation (n : ℕ) :
    MulAction (Equiv.Perm (ZMod n)) (Subgroup (Equiv.Perm (ZMod n))) :=
  MulAction.compHom _ (MulAut.conj : Equiv.Perm (ZMod n) →* MulAut (Equiv.Perm (ZMod n)))

private theorem holExercise04OrbitSubgroups (n : ℕ) [NeZero n] (large : 1<n) :
    let _ := holExerciseCycleConjugation n
    MulAction.orbit (Equiv.Perm (ZMod n)) (Subgroup.zpowers (holExerciseCycle n)) =
      { K : Subgroup (Equiv.Perm (ZMod n)) | ∃ q : Equiv.Perm (ZMod n), q.IsCycle ∧
        q.support.card=n ∧ K=Subgroup.zpowers q } := by
  classical
  let := holExerciseCycleConjugation n
  let c := holExerciseCycle n
  have step : ∀ k : ℤ, c^k=holExerciseTranslation n (Multiplicative.ofAdd (k : ZMod n)) := by
    intro k
    change (holExerciseTranslation n (Multiplicative.ofAdd 1))^k=_
    rw [← map_zpow]
    apply congrArg (holExerciseTranslation n)
    apply Multiplicative.toAdd.injective
    simp [toAdd_zpow,zsmul_eq_mul]
  have oneNe : (1 : ZMod n)≠0 := by
    intro h
    have d := (ZMod.natCast_eq_zero_iff 1 n).mp (by simpa only [Nat.cast_one] using h)
    exact (ne_of_gt large) (Nat.dvd_one.mp d)
  have hc : c.IsCycle := by
    refine ⟨0,fun h => oneNe (by simpa [c,holExerciseCycle] using h),fun x _ => ?_⟩
    obtain ⟨k,rfl⟩ := ZMod.intCast_surjective x
    exact ⟨k,by rw [step,holExerciseTranslationApply,zero_add]⟩
  have hsize : c.supportFinset.card=n := by
    have e : c.supportFinset=Finset.univ := by
      ext x
      simp only [mem_supportFinset_iff,Finset.mem_univ,iff_true]
      change (1 : ZMod n)*x+1≠x
      rw [one_mul]
      exact fun h => oneNe (add_eq_left.mp h)
    rw [e,Finset.card_univ,ZMod.card]
  ext K
  constructor
  · rintro ⟨g,rfl⟩
    let q := MulAut.conj g c
    have hq : IsConj c q := isConj_iff.mpr ⟨g,rfl⟩
    have cycleType := (Equiv.Perm.isConj_iff_cycleType_eq.mp hq)
    have hqc : q.IsCycle := by
      rw [← Equiv.Perm.card_cycleType_eq_one,← cycleType,Equiv.Perm.card_cycleType_eq_one]
      exact hc
    have size : q.support.card=n := by
      have sizeEq := cycleType
      rw [hc.cycleType,hqc.cycleType,Multiset.singleton_inj] at sizeEq
      exact sizeEq.symm.trans hsize
    refine ⟨q,hqc,size,?_⟩
    exact MonoidHom.map_zpowers _ _
  · rintro ⟨q,hq,size,rfl⟩
    obtain ⟨g,hg⟩ := isConj_iff.mp (hc.isConj hq (hsize.trans size.symm))
    refine ⟨g,?_⟩
    change (Subgroup.zpowers c).map (MulAut.conj g).toMonoidHom=_
    rw [MonoidHom.map_zpowers]
    exact congrArg Subgroup.zpowers hg

private theorem holExercise04OrbitCount (n : ℕ) [NeZero n] (large : 1<n) :
    Nat.card { K : Subgroup (Equiv.Perm (ZMod n)) // ∃ q : Equiv.Perm (ZMod n), q.IsCycle ∧
        q.support.card=n ∧ K=Subgroup.zpowers q } =
      n.factorial/(n*n.totient) := by
  classical
  let := holExerciseCycleConjugation n
  let T := Subgroup.zpowers (holExerciseCycle n)
  have stab : MulAction.stabilizer (Equiv.Perm (ZMod n)) T = Subgroup.normalizer (T : Set (Equiv.Perm (ZMod n))) := by
    ext g
    exact Subgroup.mem_normalizer_iff_map_conj_eq.symm
  have eq := holExercise04OrbitSubgroups n large
  change Nat.card ↑{ K : Subgroup (Equiv.Perm (ZMod n)) | ∃ q : Equiv.Perm (ZMod n), q.IsCycle ∧
        q.support.card=n ∧ K=Subgroup.zpowers q }=_
  rw [← eq,Nat.card_coe_set_eq,← MulAction.index_stabilizer,stab]
  have ncard : Nat.card (Equiv.Perm (ZMod n))=n.factorial := by rw [Nat.card_perm,Nat.card_zmod]
  rw [← holExercise04CardOfNormalizer n,← ncard,← Subgroup.index_mul_card,
    Nat.mul_div_cancel _ Nat.card_pos]

theorem holExercise04NormalizerOrders :
    Nat.card (Subgroup.normalizer (Subgroup.zpowers (holExerciseCycle 4) : Set (Equiv.Perm (ZMod 4))))=8 ∧
    Nat.card (Subgroup.normalizer (Subgroup.zpowers (holExerciseCycle 5) : Set (Equiv.Perm (ZMod 5))))=20 ∧
    Nat.card (Subgroup.normalizer (Subgroup.zpowers (holExerciseCycle 6) : Set (Equiv.Perm (ZMod 6))))=12 := by
  simp only [holExercise04CardOfNormalizer]
  decide

theorem holExercise04OrbitCounts :
    Nat.card { K : Subgroup (Equiv.Perm (ZMod 4)) // ∃ q : Equiv.Perm (ZMod 4), q.IsCycle ∧
        q.support.card=4 ∧ K=Subgroup.zpowers q }=3 ∧
    Nat.card { K : Subgroup (Equiv.Perm (ZMod 5)) // ∃ q : Equiv.Perm (ZMod 5), q.IsCycle ∧
        q.support.card=5 ∧ K=Subgroup.zpowers q }=6 ∧
    Nat.card { K : Subgroup (Equiv.Perm (ZMod 6)) // ∃ q : Equiv.Perm (ZMod 6), q.IsCycle ∧
        q.support.card=6 ∧ K=Subgroup.zpowers q }=60 := by
  rw [holExercise04OrbitCount 4 (by decide),holExercise04OrbitCount 5 (by decide),holExercise04OrbitCount 6 (by decide)]
  decide

end HolomorphExerciseCycleNormalizer

section HolomorphExerciseSmallNormalizerLabels

open Subgroup Equiv.Perm
open Arche.Lessons.Products.SemidirectProducts

private theorem holExercise04NormalizeSigned {n : ℕ} (unitSigns : ∀ a : (ZMod n)ˣ, a=1 ∨ a= -1)
    (q : Equiv.Perm (ZMod n)) :
    q∈Subgroup.normalizer (Subgroup.zpowers (holExerciseCycle n) : Set (Equiv.Perm (ZMod n))) ↔
      (∃ b : ZMod n, q=semiNamedAffinePerm (ZMod n) b 1) ∨
      (∃ b : ZMod n, q=semiNamedAffinePerm (ZMod n) b (-1)) := by
  rw [holExercise04NormalizerIsAffine]
  constructor
  · rintro ⟨⟨b,a⟩,rfl⟩
    rcases unitSigns a with rfl|rfl
    · exact Or.inl ⟨b.toAdd,rfl⟩
    · exact Or.inr ⟨b.toAdd,rfl⟩
  · rintro (⟨b,rfl⟩|⟨b,rfl⟩)
    · exact ⟨semiNamedAffinePair (ZMod n) b 1,rfl⟩
    · exact ⟨semiNamedAffinePair (ZMod n) b (-1),rfl⟩

theorem holExercise04NormalizeFourBySigned (q : Equiv.Perm (ZMod 4)) :
    q∈Subgroup.normalizer (Subgroup.zpowers (holExerciseCycle 4) : Set (Equiv.Perm (ZMod 4))) ↔
      (∃ b : ZMod 4, q=semiNamedAffinePerm (ZMod 4) b 1) ∨
      (∃ b : ZMod 4, q=semiNamedAffinePerm (ZMod 4) b (-1)) :=
  holExercise04NormalizeSigned (by decide) q

theorem holExercise04NormalizeSixBySigned (q : Equiv.Perm (ZMod 6)) :
    q∈Subgroup.normalizer (Subgroup.zpowers (holExerciseCycle 6) : Set (Equiv.Perm (ZMod 6))) ↔
      (∃ b : ZMod 6, q=semiNamedAffinePerm (ZMod 6) b 1) ∨
      (∃ b : ZMod 6, q=semiNamedAffinePerm (ZMod 6) b (-1)) :=
  holExercise04NormalizeSigned (by decide) q

private abbrev holExerciseSwap4 := Equiv.swap (α:=ZMod 4)
private abbrev holExerciseSwap6 := Equiv.swap (α:=ZMod 6)

theorem holExercise04FourReflections :
    semiNamedAffinePerm (ZMod 4) 0 (-1)=holExerciseSwap4 1 3 ∧
    semiNamedAffinePerm (ZMod 4) 1 (-1)=holExerciseSwap4 1 0*holExerciseSwap4 2 3 ∧
    semiNamedAffinePerm (ZMod 4) 2 (-1)=holExerciseSwap4 2 0 ∧
    semiNamedAffinePerm (ZMod 4) 3 (-1)=holExerciseSwap4 1 2*holExerciseSwap4 3 0 := by
  decide

theorem holExercise04SixReflections :
    semiNamedAffinePerm (ZMod 6) 0 (-1)=holExerciseSwap6 1 5*holExerciseSwap6 2 4 ∧
    semiNamedAffinePerm (ZMod 6) 1 (-1)=holExerciseSwap6 1 0*holExerciseSwap6 2 5*holExerciseSwap6 3 4 ∧
    semiNamedAffinePerm (ZMod 6) 2 (-1)=holExerciseSwap6 2 0*holExerciseSwap6 3 5 ∧
    semiNamedAffinePerm (ZMod 6) 3 (-1)=holExerciseSwap6 1 2*holExerciseSwap6 3 0*holExerciseSwap6 4 5 ∧
    semiNamedAffinePerm (ZMod 6) 4 (-1)=holExerciseSwap6 1 3*holExerciseSwap6 4 0 ∧
    semiNamedAffinePerm (ZMod 6) 5 (-1)=holExerciseSwap6 1 4*holExerciseSwap6 2 3*holExerciseSwap6 5 0 := by
  decide

private def holExerciseFiveGenerator : Equiv.Perm (ZMod 5) :=
  semiNamedAffinePerm (ZMod 5) 0 ⟨2,3,by decide,by decide⟩

theorem holExercise04FiveGenerators :
    Subgroup.normalizer (zpowers (holExerciseCycle 5) : Set (Equiv.Perm (ZMod 5))) =
      Subgroup.closure ({holExerciseCycle 5,holExerciseFiveGenerator} : Set (Equiv.Perm (ZMod 5))) :=
  holNamedFiveNormaliserGenerated

end HolomorphExerciseSmallNormalizerLabels

end

section

section HolomorphExerciseS3Labels

open Subgroup Equiv Equiv.Perm
open Arche.Lessons.Homomorphisms.Automorphisms

private def holExerciseS3Transposition : AutomorphismsS3 := Equiv.swap 0 1
private def holExerciseS3Cycle : AutomorphismsS3 := Equiv.swap 0 1 * Equiv.swap 1 2

private def holExerciseS3LabelFunction : Fin 6 → AutomorphismsS3 :=
  ![1,holExerciseS3Cycle,holExerciseS3Cycle^2,holExerciseS3Transposition,Equiv.swap 0 2,Equiv.swap 1 2]

private noncomputable def holExerciseS3Label : Fin 6 ≃ AutomorphismsS3 :=
  Equiv.ofBijective holExerciseS3LabelFunction (by decide)

private def holExerciseS3LeftCheck : Fin 2 → Equiv.Perm (Fin 6) :=
  ![Equiv.swap 0 1*Equiv.swap 1 2*(Equiv.swap 3 4*Equiv.swap 4 5),
    Equiv.swap 0 3*Equiv.swap 1 5*Equiv.swap 2 4]

private def holExerciseS3RightChecks : Fin 6 → Equiv.Perm (Fin 6) :=
  ![1,Equiv.swap 0 1*Equiv.swap 1 2*(Equiv.swap 3 5*Equiv.swap 5 4),
    Equiv.swap 0 2*Equiv.swap 2 1*(Equiv.swap 3 4*Equiv.swap 4 5),
    Equiv.swap 0 3*Equiv.swap 1 4*Equiv.swap 2 5,
    Equiv.swap 0 4*Equiv.swap 1 5*Equiv.swap 2 3,
    Equiv.swap 0 5*Equiv.swap 1 3*Equiv.swap 2 4]

theorem holExercise05LabelCalculations :
    (∀ i : Fin 6,
      holExerciseS3LabelFunction (holExerciseS3LeftCheck 0 i)=
        holExerciseS3Cycle*holExerciseS3LabelFunction i) ∧
    (∀ i : Fin 6,
      holExerciseS3LabelFunction (holExerciseS3LeftCheck 1 i)=
        holExerciseS3Transposition*holExerciseS3LabelFunction i) ∧
    (∀ i j : Fin 6, holExerciseS3LabelFunction (holExerciseS3RightChecks j i)=
      holExerciseS3LabelFunction i*holExerciseS3LabelFunction j) := by
  decide

private theorem holExerciseS3Generates :
    Subgroup.closure ({holExerciseS3Cycle,holExerciseS3Transposition} : Set AutomorphismsS3)=⊤ := by
  have words : ∀ g : AutomorphismsS3, ∃ (i : Fin 3) (j : Fin 2),
      holExerciseS3Cycle^i.val*holExerciseS3Transposition^j.val=g := by decide
  apply top_le_iff.mp
  intro g _
  obtain ⟨i,j,rfl⟩ := words g
  exact mul_mem (pow_mem (subset_closure (by simp)) _) (pow_mem (subset_closure (by simp)) _)

theorem holExercise05Centraliser (q : Equiv.Perm (Fin 6)) :
    (Commute q (holExerciseS3LeftCheck 0) ∧ Commute q (holExerciseS3LeftCheck 1)) ↔
      ∃ j : Fin 6, q=holExerciseS3RightChecks j := by
  let e := holExerciseS3Label.permCongrHom
  have leftC : e (holExerciseS3LeftCheck 0)=holLeftTranslation AutomorphismsS3 holExerciseS3Cycle := by
    apply Equiv.ext
    intro x
    obtain ⟨i,rfl⟩ := holExerciseS3Label.surjective x
    change holExerciseS3LabelFunction (holExerciseS3LeftCheck 0 (holExerciseS3Label.symm (holExerciseS3Label i))) =
      holExerciseS3Cycle*holExerciseS3Label i
    rw [Equiv.symm_apply_apply]
    exact holExercise05LabelCalculations.1 i
  have leftT : e (holExerciseS3LeftCheck 1)=holLeftTranslation AutomorphismsS3 holExerciseS3Transposition := by
    apply Equiv.ext
    intro x
    obtain ⟨i,rfl⟩ := holExerciseS3Label.surjective x
    change holExerciseS3LabelFunction (holExerciseS3LeftCheck 1 (holExerciseS3Label.symm (holExerciseS3Label i))) =
      holExerciseS3Transposition*holExerciseS3Label i
    rw [Equiv.symm_apply_apply]
    exact holExercise05LabelCalculations.2.1 i
  have right (j : Fin 6) : e (holExerciseS3RightChecks j)=
      holRightTranslation AutomorphismsS3 (holExerciseS3Label j)⁻¹ := by
    apply Equiv.ext
    intro x
    obtain ⟨i,rfl⟩ := holExerciseS3Label.surjective x
    change holExerciseS3LabelFunction (holExerciseS3RightChecks j (holExerciseS3Label.symm (holExerciseS3Label i))) =
      holExerciseS3Label i*(holExerciseS3Label j)⁻¹⁻¹
    rw [Equiv.symm_apply_apply,inv_inv]
    exact holExercise05LabelCalculations.2.2 i j
  have eq : Subgroup.closure ({holLeftTranslation AutomorphismsS3 holExerciseS3Cycle,
      holLeftTranslation AutomorphismsS3 holExerciseS3Transposition} : Set (Equiv.Perm AutomorphismsS3)) =
      HolLeftTranslations AutomorphismsS3 := by
    rw [← Set.image_pair,← MonoidHom.map_closure,holExerciseS3Generates,← MonoidHom.range_eq_map]
  have equivalence : (Commute q (holExerciseS3LeftCheck 0) ∧ Commute q (holExerciseS3LeftCheck 1)) ↔
      e q∈HolRightTranslations AutomorphismsS3 := by
    rw [← holLeftCentraliserByValue,← eq,Subgroup.centralizer_closure,Subgroup.mem_centralizer_iff]
    constructor
    · rintro ⟨h0,h1⟩ p hp
      rcases (show p=holLeftTranslation AutomorphismsS3 holExerciseS3Cycle ∨
          p=holLeftTranslation AutomorphismsS3 holExerciseS3Transposition by simpa only
          [Set.mem_insert_iff,Set.mem_singleton_iff] using hp) with rfl|rfl
      · rw [← leftC]; exact (h0.map e.toMonoidHom).eq.symm
      · rw [← leftT]; exact (h1.map e.toMonoidHom).eq.symm
    · intro h
      constructor
      · apply e.injective
        rw [map_mul,map_mul,leftC]
        exact (h _ (Set.mem_insert _ _)).symm
      · apply e.injective
        rw [map_mul,map_mul,leftT]
        exact (h _ (Set.mem_insert_of_mem _ rfl)).symm
  rw [equivalence]
  constructor
  · rintro ⟨g,hg⟩
    obtain ⟨j,hj⟩ := holExerciseS3Label.surjective g⁻¹
    refine ⟨j,e.injective ?_⟩
    rw [right,hj,inv_inv,hg]
  · rintro ⟨j,rfl⟩
    rw [right]
    exact ⟨_,rfl⟩

end HolomorphExerciseS3Labels

end

section

section HolomorphExerciseTwoTranslationCounts

open Subgroup Equiv.Perm
open Arche.Lessons.Products.SemidirectProducts
open Arche.Lessons.Homomorphisms.Automorphisms
open Arche.Lessons.Cosets.CentreAndCentralisers

private theorem holExercise06IndexFromCards (G : Type*) [Group G] [Finite G] (g z h : ℕ)
    (base : Nat.card G=g) (centre : Nat.card (center G)=z)
    (hol : Nat.card (HolomorphGroup G)=h) :
    Nat.card (holTwoTranslations G).range=g^2/z ∧
    (holTwoTranslations G).range.relIndex (holAffineRepresentation G).range=h/(g^2/z) := by
  have Pcard : Nat.card (holTwoTranslations G).range=g^2/z := by
    rw [holTwoTranslationsCard,base,centre]
  have contained : (holTwoTranslations G).range ≤ (holAffineRepresentation G).range := by
    rintro _ ⟨⟨a,b⟩,rfl⟩
    exact ⟨⟨a*b⁻¹,MulAut.conj b⟩,(holTwoTranslationsLeftInner G a b).symm⟩
  have hcard := ((holTwoTranslations G).range).relIndex_mul_card (holAffineRepresentation G).range
  rw [inf_eq_left.mpr contained,Pcard,Nat.card_congr
    (MonoidHom.ofInjective (holAffineRepresentationInjective G)).toEquiv.symm,hol] at hcard
  refine ⟨Pcard,?_⟩
  have pos : 0 < g^2/z := Pcard ▸ Nat.card_pos
  exact ((Nat.mul_div_cancel _ pos).symm.trans (congrArg (fun j => j/(g^2/z)) hcard))

private theorem holExercise06Q8CentreCard : Nat.card (center (QuaternionGroup 2))=2 := by
  have eq (x : QuaternionGroup 2) : x∈center (QuaternionGroup 2) ↔
      x=1 ∨ x=QuaternionGroup.a 2 := Subgroup.mem_center_iff.trans
    ((by decide : ∀ x : QuaternionGroup 2, (∀ y : QuaternionGroup 2,y*x=x*y) ↔
      x=1 ∨ x=QuaternionGroup.a 2) x)
  rw [Nat.card_congr (Equiv.subtypeEquivRight eq),Nat.card_eq_fintype_card]
  decide

private theorem holExercise06A4CentreCard : Nat.card (center (alternatingGroup (Fin 4)))=1 := by
  have he : center (alternatingGroup (Fin 4))=⊥ :=
    SetLike.coe_injective (centreEx01A4Centre.trans (show ({1} : Set (alternatingGroup (Fin 4)))=↑(⊥ :
      Subgroup (alternatingGroup (Fin 4))) from rfl))
  rw [he,Subgroup.card_bot]

private theorem holExercise06D4CentreCard : Nat.card (center (DihedralGroup 4))=2 := by
  have eq (x : DihedralGroup 4) : x∈center (DihedralGroup 4) ↔
      x=1 ∨ x=DihedralGroup.r 2 := Subgroup.mem_center_iff.trans
    ((by decide : ∀ x : DihedralGroup 4, (∀ y : DihedralGroup 4,y*x=x*y) ↔
      x=1 ∨ x=DihedralGroup.r 2) x)
  rw [Nat.card_congr (Equiv.subtypeEquivRight eq),Nat.card_eq_fintype_card]
  decide

theorem holExercise06S3Counts :
    Nat.card (holTwoTranslations AutomorphismsS3).range=36 ∧
    (holTwoTranslations AutomorphismsS3).range.relIndex (holAffineRepresentation AutomorphismsS3).range=1 :=
  holExercise06IndexFromCards _ 6 1 36 (Nat.card_eq_fintype_card.trans (by decide))
    (by rw [automorphismsS3CentreTrivial,Subgroup.card_bot]) holNamedNonabelianHolomorphCards.1

theorem holExercise06D4Counts :
    Nat.card (holTwoTranslations (DihedralGroup 4)).range=32 ∧
    (holTwoTranslations (DihedralGroup 4)).range.relIndex (holAffineRepresentation (DihedralGroup 4)).range=2 :=
  holExercise06IndexFromCards _ 8 2 64 DihedralGroup.nat_card holExercise06D4CentreCard holNamedNonabelianHolomorphCards.2.1

theorem holExercise06Q8Counts :
    Nat.card (holTwoTranslations (QuaternionGroup 2)).range=32 ∧
    (holTwoTranslations (QuaternionGroup 2)).range.relIndex (holAffineRepresentation (QuaternionGroup 2)).range=6 :=
  holExercise06IndexFromCards _ 8 2 192 (Nat.card_eq_fintype_card.trans QuaternionGroup.card)
    holExercise06Q8CentreCard holNamedNonabelianHolomorphCards.2.2.1

theorem holExercise06A4Counts :
    Nat.card (holTwoTranslations (alternatingGroup (Fin 4))).range=144 ∧
    (holTwoTranslations (alternatingGroup (Fin 4))).range.relIndex (holAffineRepresentation (alternatingGroup (Fin 4))).range=2 :=
  holExercise06IndexFromCards _ 12 1 288
    (by rw [Nat.card_eq_fintype_card,card_alternatingGroup,Fintype.card_fin]; decide)
    holExercise06A4CentreCard holNamedNonabelianHolomorphCards.2.2.2.2

theorem holExercise06C8Counts :
    Nat.card (holTwoTranslations (SemiNamedC 8)).range=8 ∧
    (holTwoTranslations (SemiNamedC 8)).range.relIndex (holAffineRepresentation (SemiNamedC 8)).range=4 :=
  holExercise06IndexFromCards _ 8 8 32 (Nat.card_zmod 8)
    (by rw [Subgroup.center_eq_top,Subgroup.card_top]; exact Nat.card_zmod 8) (holCyclicOrder 8)

end HolomorphExerciseTwoTranslationCounts

end

section

section HolomorphExerciseCharacteristicExamples

open Subgroup
open Arche.Lessons.Products.SemidirectProducts
open Arche.Lessons.Products.SemidirectFamilies
open Arche.Lessons.Homomorphisms.CharacteristicSubgroups
open Arche.Lessons.Homomorphisms.Correspondence

private theorem holExercise08KleinCharacteristic (G : Type*) [Group G] [IsKleinFour G] (H : Subgroup G) :
    H.Characteristic ↔ H=⊥ ∨ H=⊤ := by
  classical
  constructor
  · intro h
    by_cases bot : H=⊥
    · exact .inl bot
    · right
      obtain ⟨z,zNe⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp bot
      let x : G := z
      have hx : x∈H := z.property
      have xNe : x≠1 := fun e => zNe (Subtype.ext e)
      apply top_unique
      intro y _
      by_cases yOne : y=1
      · rw [yOne]; exact H.one_mem
      · let σ := Equiv.swap x y
        have fixes : σ 1=1 := Equiv.swap_apply_of_ne_of_ne (Ne.symm xNe) (Ne.symm yOne)
        let e := IsKleinFour.mulEquiv σ fixes
        have sends : e x=y := Equiv.swap_apply_left x y
        have he := (Subgroup.characteristic_iff_map_eq.mp h) e
        exact he ▸ ⟨x,hx,sends⟩
  · rintro (rfl|rfl) <;> infer_instance

theorem holExercise08Klein (H : Subgroup (DihedralGroup 2)) :
    ((H.map (holBaseInclusion (DihedralGroup 2))).Normal ↔ H=⊥ ∨ H=⊤) ∧
    Nat.card (Subgroup (DihedralGroup 2))=5 := by
  refine ⟨(holImageCharacteristicIffNormal _ _).trans (holExercise08KleinCharacteristic _ H),?_⟩
  rw [semiFamiliesEx05SubgroupCount]
  decide

private abbrev HolExC2C4 := SemiNamedC 2 × SemiNamedC 4

theorem holExercise08FourTimesTwo (H : Subgroup HolExC2C4) :
    ((H.map (holBaseInclusion HolExC2C4)).Normal ↔ H=⊥ ∨
      (∀ x, x∈H ↔ ∃ y : HolExC2C4, y^2=x) ∨ (∀ x, x∈H ↔ x^2=1) ∨ H=⊤) ∧
    Nat.card (Subgroup HolExC2C4)=8 := by
  refine ⟨?_,characteristicEx04ExactlyEightSubgroups⟩
  rw [holImageCharacteristicIffNormal]
  constructor
  · intro h
    rcases (characteristicEx04ExactlyFour H).mp h with hb|hd|hr|ht
    · exact .inl hb
    · right; left
      intro x
      rw [hd]
      change x∈({1,(1,Multiplicative.ofAdd (2 : ZMod 4))} : Finset HolExC2C4) ↔ _
      decide +revert
    · exact .inr (.inr (.inl (fun x => hr ▸ (characteristicEx01ProductSquares x).2)))
    · exact .inr (.inr (.inr ht))
  · intro h
    apply (characteristicEx04ExactlyFour H).mpr
    rcases h with hb|hd|hr|ht
    · exact .inl hb
    · right; left; ext x; rw [hd]
      change (∃ y : HolExC2C4, y^2=x) ↔ x∈({1,(1,Multiplicative.ofAdd (2 : ZMod 4))} : Finset HolExC2C4)
      decide +revert
    · right; right; left; ext x; rw [hr,(characteristicEx01ProductSquares x).2]
    · exact .inr (.inr (.inr ht))

theorem holExercise08Dihedral (H : Subgroup (DihedralGroup 4)) :
    ((H.map (holBaseInclusion (DihedralGroup 4))).Normal ↔
      H=⊥ ∨ H=characteristicD4Centre ∨ H=characteristicD4Rotations ∨ H=⊤) ∧
    Nat.card (Subgroup (DihedralGroup 4))=10 :=
  ⟨(holImageCharacteristicIffNormal _ _).trans (characteristicD4Types _).1,semiFamiliesEx05SmallCounts.1⟩

end HolomorphExerciseCharacteristicExamples

end

section

section HolomorphExerciseTransitivity

open Subgroup Module
open Arche.Lessons.Products.SemidirectProducts

private def holExerciseAutTransitive (G : Type*) [Group G] : Prop :=
  ∀ x y : G, x≠1 → y≠1 → ∃ a : MulAut G, a x=y

theorem holExercise09TwoTransitive {G : Type*} [Group G] :
    (∀ x y x' y' : G, x≠y → x'≠y' → ∃ g : HolomorphGroup G,
      holAffineRepresentation G g x=x' ∧ holAffineRepresentation G g y=y') ↔
      holExerciseAutTransitive G := by
  constructor
  · intro transitive g h hg hh
    obtain ⟨u,fix,act⟩ := transitive 1 g 1 h hg.symm hh.symm
    rw [holAffineAtIdentity] at fix
    rw [holAffineApply,fix,one_mul] at act
    exact ⟨u.right,act⟩
  · intro transitive x y x' y' hxy hxy'
    have gNe : x⁻¹*y≠1 := fun h => hxy (inv_mul_eq_one.mp h)
    have hNe : x'⁻¹*y'≠1 := fun h => hxy' (inv_mul_eq_one.mp h)
    obtain ⟨a,ha⟩ := transitive (x⁻¹*y) (x'⁻¹*y') gNe hNe
    let u : HolomorphGroup G := ⟨(x'*a x⁻¹),a⟩
    refine ⟨u,?_,?_⟩
    · rw [holAffineApply]
      change (x'*a x⁻¹)*a x=x'
      rw [mul_assoc,← map_mul,inv_mul_cancel,map_one,mul_one]
    · rw [holAffineApply]
      change (x'*a x⁻¹)*a y=y'
      rw [mul_assoc,← map_mul,ha,mul_inv_cancel_left]

private theorem holExercise09OrderUniform {G : Type*} [Group G] [Finite G] [Nontrivial G]
    (transitive : holExerciseAutTransitive G) :
    ∃ p : ℕ, p.Prime ∧ (∀ x : G, x≠1 → orderOf x=p) ∧ IsPGroup p G := by
  have large : 1<Nat.card G := Finite.one_lt_card
  obtain ⟨p,hp,pDvd⟩ := Nat.exists_prime_and_dvd (ne_of_gt large)
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨g,ord⟩ := exists_prime_orderOf_dvd_card' p pDvd
  have gNe : g≠1 := fun h => hp.ne_one (by rw [h,orderOf_one] at ord; exact ord.symm)
  have every (x : G) (hn : x≠1) : orderOf x=p := by
    obtain ⟨a,rfl⟩ := transitive g x gNe hn
    rw [a.orderOf_eq,ord]
  have size := Nat.eq_prime_pow_of_unique_prime_dvd (Nat.card_pos (α:=G)).ne' (p:=p) (by
    intro q hq qDvd
    let : Fact q.Prime := ⟨hq⟩
    obtain ⟨x,ho⟩ := exists_prime_orderOf_dvd_card' q qDvd
    have ne : x≠1 := fun h => hq.ne_one (by rw [h,orderOf_one] at ho; exact ho.symm)
    exact ho.symm.trans (every x ne))
  exact ⟨p,hp,every,IsPGroup.of_card size⟩

@[instance_reducible] private def holExerciseAddCommGroup (G : Type*) [Group G] (commute : ∀ a b : G, a*b=b*a) :
    AddCommGroup (Additive G) :=
  { (inferInstance : AddGroup (Additive G)) with add_comm := commute }

theorem holExercise09FiniteElementary {G : Type*} [Group G] [Finite G] [Nontrivial G]
    (transitive : holExerciseAutTransitive G) :
    ∃ p n : ℕ, p.Prime ∧ 0 < n ∧ Nonempty (G ≃* Multiplicative (Fin n → ZMod p)) := by
  classical
  obtain ⟨p,hp,orders,pg⟩ := holExercise09OrderUniform transitive
  let : Fact p.Prime := ⟨hp⟩
  let : Nontrivial (Subgroup.center G) := pg.center_nontrivial
  obtain ⟨z,zNe⟩ := exists_ne (1 : Subgroup.center G)
  have zDifferent : (z : G)≠1 := fun h => zNe (Subtype.ext h)
  have allCentral (x : G) : x∈Subgroup.center G := by
    by_cases zero : x=1
    · rw [zero]; exact Subgroup.one_mem _
    · obtain ⟨a,rfl⟩ := transitive z.val x zDifferent zero
      apply Subgroup.mem_center_iff.mpr
      intro y
      obtain ⟨w,rfl⟩ := a.surjective y
      rw [← map_mul,← map_mul,(Subgroup.mem_center_iff.mp z.property)]
  have comm (a b : G) : a*b=b*a := (Subgroup.mem_center_iff.mp (allCentral b)) a
  let : AddCommGroup (Additive G) := holExerciseAddCommGroup G comm
  have pKills (x : Additive G) : p • x=0 := by
    change x.toMul^p=1
    by_cases h : x.toMul=1
    · rw [h,one_pow]
    · rw [← orders x.toMul h]
      exact pow_orderOf_eq_one _
  let : Module (ZMod p) (Additive G) := AddCommGroup.zmodModule pKills
  let I : Type _ := ↥(Basis.ofVectorSpaceIndex (ZMod p) (Additive G))
  let E : Basis I (ZMod p) (Additive G) := Basis.ofVectorSpace (ZMod p) (Additive G)
  let : Finite I := Finite.of_injective (fun i : I => (i : Additive G)) Subtype.val_injective
  let fi : Fintype I := Fintype.ofFinite I
  let n := @Fintype.card I fi
  let B := E.reindex (@Fintype.equivFin I fi)
  let f : Additive G ≃+ (Fin n → ZMod p) := B.equivFun.toAddEquiv
  let e : G ≃* Multiplicative (Fin n → ZMod p) :=
    f.toMultiplicative
  refine ⟨p,n,hp,?_,⟨e⟩⟩
  by_contra! h
  have n0 : n=0 := by omega
  let : Subsingleton (Fin n → ZMod p) := n0.symm ▸ (inferInstance : Subsingleton (Fin 0 → ZMod p))
  let : Subsingleton G := e.injective.subsingleton
  exact zDifferent (Subsingleton.elim _ _)

private theorem holExerciseVectorOneToAnother {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Finite V]
    (u v : V) (hu : u≠0) (hv : v≠0) : ∃ f : V ≃ₗ[K] V, f u=v := by
  classical
  let U : LinearIndepOn K id ({u} : Set V) := LinearIndepOn.singleton hu
  let W : LinearIndepOn K id ({v} : Set V) := LinearIndepOn.singleton hv
  let B := Basis.extend U
  let C := Basis.extend W
  let u' : U.extend (Set.subset_univ _) := ⟨u,U.subset_extend (Set.subset_univ _) (Set.mem_singleton u)⟩
  let v' : W.extend (Set.subset_univ _) := ⟨v,W.subset_extend (Set.subset_univ _) (Set.mem_singleton v)⟩
  let : Fintype (U.extend (Set.subset_univ _)) := Fintype.ofFinite _
  let : Fintype (W.extend (Set.subset_univ _)) := Fintype.ofFinite _
  let e := (Fintype.equivOfCardEq ((Module.finrank_eq_card_basis B).symm.trans
    (Module.finrank_eq_card_basis C))).setValue u' v'
  refine ⟨B.equiv C e,?_⟩
  have Bu : B u'=u := Basis.extend_apply_self U u'
  have Cv : C v'=v := Basis.extend_apply_self W v'
  calc
    B.equiv C e u = B.equiv C e (B u') := congrArg (B.equiv C e) Bu.symm
    _ = C v' := by rw [Basis.equiv_apply,Equiv.setValue_eq]
    _ = v := Cv

theorem holExercise09ElementaryTransitive (p n : ℕ) [Fact (Nat.Prime p)] :
    holExerciseAutTransitive (Multiplicative (Fin n → ZMod p)) := by
  intro u v hu hv
  obtain ⟨f,h⟩ := holExerciseVectorOneToAnother (K:=ZMod p) u.toAdd v.toAdd hu hv
  exact ⟨f.toAddEquiv.toMultiplicative,Multiplicative.toAdd.injective h⟩

theorem holExercise09RationalCounterexample :
    holExerciseAutTransitive (Multiplicative ℚ) ∧
    (∀ x : Multiplicative ℚ, x≠1 → orderOf x=0) ∧ Infinite (Multiplicative ℚ) := by
  refine ⟨?_,?_,inferInstance⟩
  · intro x y hx hy
    let a : ℚˣ := Units.mk0 (y.toAdd/x.toAdd) (div_ne_zero hy hx)
    exact ⟨(AddAut.mulLeft a).toMultiplicative,Multiplicative.toAdd.injective (div_mul_cancel₀ _ hx)⟩
  · intro x hx
    apply orderOf_eq_zero_iff'.mpr
    intro n positive
    change (n : ℚ)*x.toAdd≠0
    exact mul_ne_zero (Nat.cast_ne_zero.mpr positive.ne') hx

end HolomorphExerciseTransitivity

end

section

section HolomorphExerciseTrueFalse

open Subgroup Module
open Arche.Lessons.Products.SemidirectProducts
open Arche.Lessons.Products.ProductHomomorphisms
open Arche.Lessons.Homomorphisms.Automorphisms

private def holExerciseSwapFactor (G : Type*) [Group G] : MulAut (G × G) :=
  MulEquiv.prodComm

private theorem holExerciseSwapNotInner (G : Type*) [Group G] [Nontrivial G] :
    holExerciseSwapFactor G∉(MulAut.conj : G × G →* MulAut (G × G)).range := by
  rintro ⟨h,hh⟩
  let L : Subgroup (G × G) := (⊤ : Subgroup G).prod (⊥ : Subgroup G)
  have normal : L.Normal := inferInstanceAs ((⊤ : Subgroup G).prod (⊥ : Subgroup G)).Normal
  obtain ⟨x,hx⟩ := exists_ne (1 : G)
  have xl : (x,1)∈L := ⟨Subgroup.mem_top _,Subgroup.one_mem _⟩
  have act := normal.conj_mem _ xl h
  change (MulAut.conj h) (x,1)∈L at act
  rw [hh] at act
  exact hx act.2

theorem holExercise07CentrelessWitness :
    Subgroup.center AutomorphismsS3=⊥ ∧
    ∃ a : MulAut (HolomorphGroup AutomorphismsS3),
      a∉(MulAut.conj : HolomorphGroup AutomorphismsS3 →* _).range := by
  refine ⟨automorphismsS3CentreTrivial,?_⟩
  let e := holCompleteByTwoTranslations AutomorphismsS3 automorphismsS3CentreTrivial
    automorphismsS3CountByAction.2.2
  let a := (MulAut.congr e) (holExerciseSwapFactor AutomorphismsS3)
  refine ⟨a,?_⟩
  rintro ⟨h,rel⟩
  obtain ⟨p,rfl⟩ := e.surjective h
  have swapEq : MulAut.conj p=holExerciseSwapFactor AutomorphismsS3 := by
    apply MulEquiv.ext
    intro x
    apply e.injective
    have applyEq := DFunLike.congr_fun rel (e x)
    change e p*e x*(e p)⁻¹=e (holExerciseSwapFactor AutomorphismsS3 (e.symm (e x))) at applyEq
    rwa [MulEquiv.symm_apply_apply,← map_inv,← map_mul,← map_mul] at applyEq
  exact holExerciseSwapNotInner _ ⟨p,swapEq⟩

noncomputable def holExercise07CoprimeProduct {G H : Type*} [Group G] [Group H] [Finite G] [Finite H]
    (coprime : (Nat.card G).Coprime (Nat.card H)) :
    HolomorphGroup G × HolomorphGroup H ≃* HolomorphGroup (G × H) where
  toFun p := ⟨(p.1.left,p.2.left),factorwiseAutomorphismIsoOfCoprime coprime (p.1.right,p.2.right)⟩
  invFun u := let a := (factorwiseAutomorphismIsoOfCoprime coprime).symm u.right
    (⟨u.left.1,a.1⟩,⟨u.left.2,a.2⟩)
  left_inv p := by simp
  right_inv u := by simp
  map_mul' p q := by
    apply SemidirectProduct.ext
    · rfl
    · exact (factorwiseAutomorphismIsoOfCoprime coprime).map_mul (p.1.right,p.2.right) (q.1.right,q.2.right)

private theorem holExercise07VectorSwap {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (u v : V) (hu : u≠0) (hv : v≠0) (ne : u≠v) : ∃ f : V ≃ₗ[ZMod 2] V, f u=v := by
  classical
  have ind : LinearIndepOn (ZMod 2) id ({u,v} : Set V) := by
    apply linearIndepOn_id_pair hu
    intro a h
    rcases (by decide : ∀ a : ZMod 2, a=0 ∨ a=1) a with rfl|rfl
    · exact hv (by simpa only [zero_smul] using h.symm)
    · exact ne (by simpa only [one_smul] using h)
  let B := Basis.extend ind
  let u' : ind.extend (Set.subset_univ _) := ⟨u,ind.subset_extend (Set.subset_univ _) (Set.mem_insert _ _)⟩
  let v' : ind.extend (Set.subset_univ _) := ⟨v,ind.subset_extend (Set.subset_univ _) (Set.mem_insert_of_mem _ rfl)⟩
  refine ⟨B.equiv B (Equiv.swap u' v'),?_⟩
  have Bu : B u'=u := Basis.extend_apply_self ind u'
  have Bv : B v'=v := Basis.extend_apply_self ind v'
  calc
    B.equiv B (Equiv.swap u' v') u = B.equiv B (Equiv.swap u' v') (B u') :=
      congrArg (B.equiv B (Equiv.swap u' v')) Bu.symm
    _ = B v' := by rw [Basis.equiv_apply,Equiv.swap_apply_left]
    _ = v := Bv

theorem holExercise07AbelianAtMostTwo {G : Type*} [Group G]
    (commute : semidirectPairwiseCommutes (HolomorphGroup G)) :
    ∀ x y : G, x≠1 → y≠1 → x=y := by
  have conditions := (semidirectAbelianByDirectProduct (MonoidHom.id (MulAut G))).mp commute
  have trivial (a : MulAut G) (x : G) : a x=x := conditions.2.2 a x
  let invAut : MulAut G :=
    { toFun := Inv.inv
      invFun := Inv.inv
      left_inv := inv_inv
      right_inv := inv_inv
      map_mul' := fun x y => (mul_inv_rev x y).trans (conditions.1 _ _) }
  let : AddCommGroup (Additive G) := holExerciseAddCommGroup G conditions.1
  have twoKills (x : Additive G) : 2 • x=0 := by
    change x.toMul^2=1
    have fixed : x.toMul⁻¹=x.toMul := trivial invAut x.toMul
    rw [pow_two]
    exact (congrArg (fun y => y*x.toMul) fixed).symm.trans (inv_mul_cancel _)
  let : Module (ZMod 2) (Additive G) := AddCommGroup.zmodModule twoKills
  intro x y hx hy
  by_contra ne
  obtain ⟨f,h⟩ := holExercise07VectorSwap (Additive.ofMul x) (Additive.ofMul y) hx hy ne
  have eq := trivial f.toAddEquiv.toMultiplicative x
  exact ne (eq.symm.trans h)

theorem holExercise07NormalComplementImpliesTrivial {G : Type*} [Group G]
    (normal : (SemidirectProduct.inr : MulAut G →* HolomorphGroup G).range.Normal) :
    ∀ a : MulAut G, a=1 := by
  intro a
  exact MulEquiv.ext ((semidirectNormalImpliesTrivialByConjugation
    (MonoidHom.id (MulAut G)) normal) a)

end HolomorphExerciseTrueFalse

end

section

open Subgroup

section LeftAndRightFlaw

variable {G : Type*} [Group G]

theorem holExercise11EvaluateAtIdentity (σ : Equiv.Perm G)
    (commute : ∀ g : G, Commute σ (holLeftTranslation G g)) (g : G) :
    σ g=g*σ 1 := by
  have e := congrArg (fun q : Equiv.Perm G => q 1) (commute g).eq
  simpa only [Equiv.Perm.mul_apply,holLeftTranslationApply,mul_one] using e

theorem holExercise11WhichSide (σ : Equiv.Perm G)
    (commute : ∀ g : G, Commute σ (holLeftTranslation G g)) :
    σ=holRightTranslation G (σ 1)⁻¹ ∧
      (σ=holLeftTranslation G (σ 1) ↔ σ 1∈center G) := by
  refine ⟨?_,?_⟩
  · apply Equiv.Perm.ext
    intro x
    rw [holRightTranslationApply,inv_inv]
    exact holExercise11EvaluateAtIdentity σ commute x
  · rw [Subgroup.mem_center_iff]
    constructor
    · intro e g
      exact (holExercise11EvaluateAtIdentity σ commute g).symm.trans (congrArg (fun q : Equiv.Perm G => q g) e)
    · intro h
      apply Equiv.Perm.ext
      intro g
      rw [holExercise11EvaluateAtIdentity σ commute g]
      exact h g

theorem holExercise11CorrectedInclusion :
    Subgroup.centralizer (HolLeftTranslations G : Set (Equiv.Perm G)) ≤ HolLeftTranslations G ↔
      IsMulCommutative G := by
  rw [holLeftCentraliserByValue]
  constructor
  · intro inclusion
    refine ⟨⟨fun g k => ?_⟩⟩
    obtain ⟨h,hh⟩ := inclusion (show holRightTranslation G k⁻¹∈HolRightTranslations G from ⟨k⁻¹,rfl⟩)
    have h1 := congrArg (fun p : Equiv.Perm G => p 1) hh
    simp only [holLeftTranslationApply,holRightTranslationApply,mul_one,one_mul,inv_inv] at h1
    have e := congrArg (fun p : Equiv.Perm G => p g) hh
    simpa only [holLeftTranslationApply,holRightTranslationApply,inv_inv,h1] using e.symm
  · intro comm
    let : IsMulCommutative G := comm
    rintro _ ⟨k,rfl⟩
    refine ⟨k⁻¹,Equiv.Perm.ext fun x => ?_⟩
    rw [holLeftTranslationApply,holRightTranslationApply,mul_comm']

theorem holExercise11S3NoNontrivialRightTranslationIsLeft
    (k : Equiv.Perm (Fin 3)) (ne : k≠1) :
    holRightTranslation (Equiv.Perm (Fin 3)) k⁻¹∉HolLeftTranslations (Equiv.Perm (Fin 3)) := by
  intro mem
  obtain ⟨h,e⟩ := mem
  have eq := congrArg (fun q : Equiv.Perm (Equiv.Perm (Fin 3)) => q 1) e
  simp only [holLeftTranslationApply,holRightTranslationApply,mul_one,one_mul,inv_inv] at eq
  have central (x : Equiv.Perm (Fin 3)) : x*k=k*x := by
    have h := congrArg (fun q : Equiv.Perm (Equiv.Perm (Fin 3)) => q x) e
    simpa only [holLeftTranslationApply,holRightTranslationApply,inv_inv,eq] using h.symm
  exact ne ((by decide : ∀ (k : Equiv.Perm (Fin 3)), (∀ x, x*k=k*x) → k=1) k central)

end LeftAndRightFlaw

section MissingIdentityEvaluation

variable {G : Type*} [Group G]

theorem holExercise15EvaluateNormalizerEquation (τ : Equiv.Perm G) (g g' : G)
    (relation : τ*holLeftTranslation G g=holLeftTranslation G g'*τ) :
    g'=τ g*(τ 1)⁻¹ ∧ (τ 1=1 → g'=τ g) := by
  have e := congrArg (fun p : Equiv.Perm G => p 1) relation
  simp only [Equiv.Perm.mul_apply,holLeftTranslationApply,mul_one] at e
  refine ⟨?_,fun fixes => by simpa only [fixes,mul_one] using e.symm⟩
  rw [e,mul_inv_cancel_right]

theorem holExercise15NormalizerCorrection (τ : Equiv.Perm G) (norm : τ∈HolLeftNormalizer G) :
    (∀ g h : G, τ (g*h)=τ g*(τ 1)⁻¹*τ h) ∧
      Nonempty {a : MulAut G // ∀ g : G, a g=(τ 1)⁻¹*τ g} := by
  have formula (g h : G) : τ (g*h)=τ g*(τ 1)⁻¹*τ h := by
    obtain ⟨g',eq⟩ := (Subgroup.mem_normalizer_iff.mp norm _).mp
      (show holLeftTranslation G g∈HolLeftTranslations G from ⟨g,rfl⟩)
    have eq' : τ*holLeftTranslation G g=holLeftTranslation G g'*τ := by rw [eq]; group
    have name := (holExercise15EvaluateNormalizerEquation τ g g' eq').1
    have e := congrArg (fun q : Equiv.Perm G => q h) eq'
    simpa only [Equiv.Perm.mul_apply,holLeftTranslationApply,name] using e
  let e : Equiv.Perm G := τ.trans (Equiv.mulLeft (τ 1)⁻¹)
  have f (g : G) : e g=(τ 1)⁻¹*τ g := rfl
  let a : MulAut G :=
    { toEquiv := e
      map_mul' := fun g h => by change e (g*h)=e g*e h; rw [f,f,f,formula]; group }
  exact ⟨formula,⟨⟨a,f⟩⟩⟩

end MissingIdentityEvaluation

section CentralizerLineOrder

open Equiv

theorem holExercise16CentralizerCard {X : Type*} [Finite X] (T : Subgroup (Perm X)) (x₀ : X)
    (onto : ∀ x : X, ∃ t : T, t.val x₀=x) :
    Nat.card (Subgroup.centralizer (T : Set (Perm X)))≤Nat.card X :=
  Nat.card_le_card_of_injective _ (holCentraliserEvaluationInjective T x₀ onto)

theorem holExercise16AbelianTransitiveDoesNotForceCommutation :
    let a : Perm (Fin 3) := Equiv.swap 0 1*Equiv.swap 1 2
    let T := zpowers a
    let π : Perm (Fin 3) := Equiv.swap 1 2
    IsMulCommutative T ∧ (∀ x : Fin 3, ∃ t : T, t.val 0=x) ∧ π 0=0 ∧
      π∉Subgroup.centralizer (T : Set (Perm (Fin 3))) := by
  dsimp only
  let a : Perm (Fin 3) := Equiv.swap 0 1*Equiv.swap 1 2
  let π : Perm (Fin 3) := Equiv.swap 1 2
  refine ⟨(inferInstance : IsCyclic (zpowers a)).isMulCommutative,?_,by decide,?_⟩
  · intro x
    obtain ⟨i,hi⟩ := (by decide : ∀ x : Fin 3, ∃ i : Fin 3, (a^i.val) 0=x) x
    exact ⟨⟨a^i.val,(zpowers a).pow_mem (mem_zpowers a) _⟩,hi⟩
  · intro h
    exact (by decide : a*π≠π*a) (Subgroup.mem_centralizer_iff.mp h a (mem_zpowers a))

end CentralizerLineOrder

end

section

open Arche.Lessons.Products.SemidirectProducts
open scoped commutatorElement

section Exercise13

variable (n : ℕ)

local notation "R" => ZMod n
local notation "H" => SemiNamedAffine (ZMod n)
local notation "f" => semiNamedAffinePair (ZMod n)

private theorem holExercise13TranslationConjugation (c : Rˣ) (d b : R) :
    f d c * f b 1 * (f d c)⁻¹ = f ((c : R)*b) 1 := by
  apply (mul_inv_eq_iff_eq_mul).mpr
  rw [semiNamedAffinePair_mul, semiNamedAffinePair_mul]
  simp [add_comm]

private theorem holExercise13MultiplierConjugation (a : Rˣ) (b : R) :
    f b 1 * f 0 a * (f b 1)⁻¹ = f ((1-(a : R))*b) a := by
  apply (mul_inv_eq_iff_eq_mul).mpr
  rw [semiNamedAffinePair_mul, semiNamedAffinePair_mul]
  simp only [Units.val_one, mul_zero, add_zero, one_mul, mul_one]
  congr 1
  ring

private def holExercise13Two (odd : Odd n) : Rˣ :=
  ZMod.unitOfCoprime 2 ((Nat.coprime_two_left).mpr odd)

private theorem holExercise13TwoVal (odd : Odd n) :
    (holExercise13Two n odd : R) = 2 := rfl

abbrev holExercise13Translations : Subgroup H :=
  (SemidirectProduct.rightHom (φ := semiNamedScalarAction (ZMod n))).ker

/-- Part (a) constructs each translation as the commutator with multiplier 2. -/
theorem holExercise13DerivedTranslations (odd : Odd n) :
    commutator H = holExercise13Translations n := by
  apply le_antisymm (Group.Abelianization.commutator_le_ker _)
  rintro ⟨b,a⟩ ha
  change a=1 at ha
  subst a
  change f b.toAdd 1 ∈ commutator H
  have hc : ⁅f 0 (holExercise13Two n odd), f b.toAdd 1⁆ ∈ commutator H :=
    Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  have he : ⁅f 0 (holExercise13Two n odd), f b.toAdd 1⁆ = f b.toAdd 1 := by
    rw [commutatorElement_def, holExercise13TranslationConjugation, holExercise13TwoVal]
    apply (mul_inv_eq_iff_eq_mul).mpr
    rw [semiNamedAffinePair_mul]
    simp [two_mul]
  rwa [he] at hc

private def holExercise13TranslationIso : Multiplicative R ≃* holExercise13Translations n where
  toFun b := ⟨f b.toAdd 1, rfl⟩
  invFun u := u.val.left
  left_inv _ := rfl
  right_inv u := by
    apply Subtype.ext
    apply SemidirectProduct.ext
    · rfl
    · exact u.property.symm
  map_mul' b d := by
    apply Subtype.ext
    change f (b.toAdd+d.toAdd) 1 = f b.toAdd 1 * f d.toAdd 1
    rw [semiNamedAffinePair_mul]
    simp

private theorem holExercise13AutScalesTranslation (θ : MulAut H) (odd : Odd n) :
    ∃ u : Rˣ, ∀ b : R, θ (f b 1) = f ((u : R)*b) 1 := by
  let T := holExercise13Translations n
  let ident := holExercise13TranslationIso n
  let _ : T.Characteristic := by
    change (holExercise13Translations n).Characteristic
    rw [← holExercise13DerivedTranslations n odd]
    infer_instance
  let induced : AddAut R := (ident.trans ((MulAut.characteristic T θ).trans ident.symm)).toAdditive
  let u := (ZMod.AddAutEquivUnits n induced).toMul
  refine ⟨u, fun b => ?_⟩
  have act : induced b = (u : R)*b := by
    have hu := (ZMod.AddAutEquivUnits n).symm_apply_apply induced
    exact (congrArg (fun a : AddAut R => a b) hu).symm
  have hm : (θ (f b 1)).right = 1 :=
    (MulAut.characteristic T θ (ident (Multiplicative.ofAdd b))).property
  exact SemidirectProduct.ext act hm

/-- Part (b) obtains the translation correction from the crossed-homomorphism equation. -/
theorem holExercise13EveryAutomorphismInner (odd : Odd n) (θ : MulAut H) :
    ∃ x : H, θ = MulAut.conj x := by
  obtain ⟨u, hu⟩ := holExercise13AutScalesTranslation n θ odd
  let U := f 0 u
  let θ₁ := θ.trans (MulAut.conj U).symm
  have fix (b : R) : θ₁ (f b 1) = f b 1 := by
    change (MulAut.conj U).symm (θ (f b 1)) = f b 1
    apply (MulAut.conj U).injective
    rw [MulEquiv.apply_symm_apply, hu, MulAut.conj_apply]
    exact (holExercise13TranslationConjugation n u 0 b).symm
  let β (a : Rˣ) : R := (θ₁ (f 0 a)).left.toAdd
  have multiplier (a : Rˣ) : (θ₁ (f 0 a)).right = a := by
    have hh := holExercise13TranslationConjugation n a 0 1
    have mapped := congrArg θ₁ hh
    simp only [map_mul, map_inv, fix] at mapped
    let x := θ₁ (f 0 a)
    change x * f 1 1 * x⁻¹ = f ((a : R)*1) 1 at mapped
    change f x.left.toAdd x.right * f 1 1 * (f x.left.toAdd x.right)⁻¹ = _ at mapped
    rw [holExercise13TranslationConjugation] at mapped
    apply Units.ext
    have h := congrArg (fun x : H => x.left.toAdd) mapped
    change (x.right : R)*1 = (a : R)*1 at h
    simpa [x] using h
  have repr (a : Rˣ) : θ₁ (f 0 a) = f (β a) a :=
    SemidirectProduct.ext rfl (multiplier a)
  have cocycle (a c : Rˣ) : β (a*c) = β a+(a : R)*β c := by
    have pair : f 0 (a*c) = f 0 a * f 0 c := by simp
    have hh := congrArg θ₁ pair
    rw [map_mul, repr, repr, repr, semiNamedAffinePair_mul] at hh
    exact congrArg (fun x : H => x.left.toAdd) hh
  let x₀ := -β (holExercise13Two n odd)
  have coboundary (a : Rˣ) : β a = (1-(a : R))*x₀ := by
    let c := holExercise13Two n odd
    have commute := (cocycle a c).symm.trans ((congrArg β (mul_comm a c)).trans (cocycle c a))
    rw [show (c : R) = 2 from holExercise13TwoVal n odd] at commute
    dsimp [x₀]
    linear_combination -commute
  let X := f x₀ 1
  have onMultiplier (a : Rˣ) : θ₁ (f 0 a) = MulAut.conj X (f 0 a) := by
    rw [repr, coboundary, MulAut.conj_apply]
    exact (holExercise13MultiplierConjugation n a x₀).symm
  have onTranslation (b : R) : θ₁ (f b 1) = MulAut.conj X (f b 1) := by
    rw [fix, MulAut.conj_apply, holExercise13TranslationConjugation]
    simp
  have agree : θ₁ = MulAut.conj X := by
    apply MulEquiv.ext
    intro x
    have hx : x = f x.left.toAdd 1 * f 0 x.right := by
      rw [semiNamedAffinePair_mul]
      simp only [Units.val_one, mul_zero, add_zero, one_mul]
      exact SemidirectProduct.ext (by rfl) (by rfl)
    calc
      θ₁ x = θ₁ (f x.left.toAdd 1 * f 0 x.right) := congrArg θ₁ hx
      _ = MulAut.conj X (f x.left.toAdd 1 * f 0 x.right) := by
        rw [map_mul, map_mul, onTranslation, onMultiplier]
      _ = MulAut.conj X x := congrArg (MulAut.conj X) hx.symm
  refine ⟨U*X, MulEquiv.ext fun x => ?_⟩
  have h := congrArg (fun a : MulAut H => MulAut.conj U (a x)) agree
  simpa [θ₁, MulAut.conj_apply, mul_assoc] using h

/-- A central pair has unit 1 from the unit translation, then offset 0 from multiplier 2. -/
theorem holExercise13OddCentre (odd : Odd n) : Subgroup.center H = ⊥ := by
  apply le_antisymm ?_ bot_le
  intro x hx
  let a := x.right
  let b := x.left.toAdd
  change f b a ∈ Subgroup.center H at hx
  have htrans := Subgroup.mem_center_iff.mp hx (f 1 1)
  have hval := congrArg (fun y : H => y.left.toAdd) htrans
  simp only [semiNamedAffinePair_mul] at hval
  change 1 + (1 : Rˣ).val*b = b+(a : R)*1 at hval
  simp at hval
  have ha : a = 1 := by
    apply Units.ext
    simpa using (add_left_cancel (show b+1 = b+(a : R) from (add_comm b 1).trans hval)).symm
  have htwo := Subgroup.mem_center_iff.mp hx (f 0 (holExercise13Two n odd))
  have hbval := congrArg (fun y : H => y.left.toAdd) htwo
  simp only [semiNamedAffinePair_mul] at hbval
  change 0 + (holExercise13Two n odd : R)*b = b+(a : R)*0 at hbval
  rw [holExercise13TwoVal, zero_add, mul_zero, add_zero, two_mul] at hbval
  have hb : b = 0 := add_left_cancel (hbval.trans (add_zero b).symm)
  exact Subgroup.mem_bot.mpr (SemidirectProduct.ext (congrArg Multiplicative.ofAdd hb) ha)

theorem holExercise13OddComplete (odd : Odd n) :
    Subgroup.center H = ⊥ ∧ Function.Surjective (MulAut.conj : H →* MulAut H) :=
  ⟨holExercise13OddCentre n odd, fun θ => by
    obtain ⟨x, h⟩ := holExercise13EveryAutomorphismInner n odd θ
    exact ⟨x, h.symm⟩⟩

end Exercise13

end

section

open Arche.Lessons.Products.SemidirectProducts

section Exercise13Completion

/-- Transport the affine completeness criterion to the cyclic holomorph. -/
theorem holExercise13CyclicHolomorphComplete (n : ℕ) (odd : Odd n) :
    let G := HolomorphGroup (Multiplicative (ZMod n))
    Subgroup.center G = ⊥ ∧ Function.Surjective (MulAut.conj : G →* MulAut G) := by
  let e := holCyclicAsAffinePairs n
  have ⟨central, inner⟩ := holExercise13OddComplete n odd
  constructor
  · rw [← Subgroup.map_center_eq e, central, Subgroup.map_bot]
  · intro θ
    let θ' := (e.trans θ).trans e.symm
    obtain ⟨x, hx⟩ := inner θ'
    refine ⟨e x, MulEquiv.ext fun y => ?_⟩
    obtain ⟨z,rfl⟩ := e.surjective y
    have hh := congrArg (fun a : MulAut (SemiNamedAffine (ZMod n)) => e (a z)) hx
    simpa [θ', MulAut.conj_apply] using hh

theorem holExercise13EvenHolomorphObstruction (m : ℕ) (pos : 0 < m) :
    let G := HolomorphGroup (Multiplicative (ZMod (2*m)))
    ∃ t : G, t ∈ Subgroup.center G ∧ t ≠ 1 := by
  let n := 2*m
  let e := holCyclicAsAffinePairs n
  let x := semiNamedAffinePair (ZMod n) (m : ZMod n) 1
  refine ⟨e x, (holExercise10EvenCentre m pos 1 _).mpr ⟨rfl, Or.inr rfl⟩, ?_⟩
  intro eq
  have h : x=1 := e.injective (eq.trans (map_one e).symm)
  have coord : (m : ZMod n) = 0 := congrArg (fun p : SemiNamedAffine (ZMod n) => p.left.toAdd) h
  let : NeZero n := ⟨by dsimp [n]; omega⟩
  have hm := congrArg ZMod.val coord
  rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by dsimp [n]; omega)] at hm
  omega

end Exercise13Completion

end

section

open Arche.Lessons.Homomorphisms.Automorphisms
open Arche.Lessons.Products.ProductHomomorphisms
open Arche.Lessons.Products.SemidirectProducts

section Solvability

variable {G : Type*} [Group G]

theorem holExercise14SolvabilityIff :
    Group.IsSolvable (HolomorphGroup G) ↔ Group.IsSolvable G ∧ Group.IsSolvable (MulAut G) := by
  let ι : G →* HolomorphGroup G := SemidirectProduct.inl
  let π : HolomorphGroup G →* MulAut G := SemidirectProduct.rightHom
  constructor
  · intro h
    let : Group.IsSolvable (HolomorphGroup G) := h
    exact ⟨Group.isSolvable_of_isSolvable_injective (f := ι)
      (fun _ _ he => congrArg SemidirectProduct.left he),
      Group.isSolvable_of_surjective (f := π) (fun a => ⟨⟨1,a⟩,rfl⟩)⟩
  · rintro ⟨hG,hA⟩
    let : Group.IsSolvable G := hG
    let : Group.IsSolvable (MulAut G) := hA
    exact Group.isSolvable_of_ker_le_range ι π
      (semidirectProjectionKernel (MonoidHom.id (MulAut G))).le

private def holExercise14AutTransport {A B : Type*} [Group A] [Group B] (e : A ≃* B) :
    MulAut A ≃* MulAut B where
  toFun f := (e.symm.trans f).trans e
  invFun f := (e.trans f).trans e.symm
  left_inv f := MulEquiv.ext (fun x => by
    change e.symm (e (f (e.symm (e x))))=f x
    rw [e.symm_apply_apply,e.symm_apply_apply])
  right_inv f := MulEquiv.ext (fun x => by
    change e (e.symm (f (e (e.symm x))))=f x
    rw [e.apply_symm_apply,e.apply_symm_apply])
  map_mul' f g := MulEquiv.ext (fun x => by
    change e (f (g (e.symm x)))=e (f (e.symm (e (g (e.symm x)))))
    rw [e.symm_apply_apply])

private theorem holExercise14S3Solvable : Group.IsSolvable (Equiv.Perm (Fin 3)) := by
  have ab : ∀ a b : alternatingGroup (Fin 3), a*b=b*a :=
    (alternatingGroup.isCyclic_of_card_le_three (by simp : Nat.card (Fin 3)≤3)).commGroup.mul_comm
  let : Group.IsSolvable (alternatingGroup (Fin 3)) := Group.isSolvable_of_comm ab
  let : Group.IsSolvable ℤˣ := inferInstance
  exact Group.isSolvable_of_ker_le_range (alternatingGroup (Fin 3)).subtype Equiv.Perm.sign
    (by change alternatingGroup (Fin 3) ≤ (alternatingGroup (Fin 3)).subtype.range
        intro g hg
        exact ⟨⟨g,hg⟩,rfl⟩)

/-- The three alternatives are the lesson's cited classification of groups of order at most seven. -/
theorem holExercise14SmallGroups
    (classified : (∃ n : ℕ, Nonempty (G ≃* Multiplicative (ZMod n))) ∨
      Nonempty (G ≃* (Multiplicative (ZMod 2) × Multiplicative (ZMod 2))) ∨
      Nonempty (G ≃* Equiv.Perm (Fin 3))) :
    Group.IsSolvable (HolomorphGroup G) := by
  have s3 := holExercise14S3Solvable
  let : Group.IsSolvable (Equiv.Perm (Fin 3)) := s3
  apply holExercise14SolvabilityIff.mpr
  rcases classified with ⟨n,⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
  · have comm : ∀ a b : MulAut (Multiplicative (ZMod n)), a*b=b*a := by
      intro a b
      let i := holCyclicMultipliersAreAutomorphisms n
      exact i.symm.injective (by rw [map_mul,map_mul,mul_comm])
    let : Group.IsSolvable (MulAut (Multiplicative (ZMod n))) := Group.isSolvable_of_comm comm
    exact ⟨Group.isSolvable_of_isSolvable_injective (f := e.toMonoidHom) e.injective,
      Group.isSolvable_of_isSolvable_injective (f := (holExercise14AutTransport e).toMonoidHom)
        (holExercise14AutTransport e).injective⟩
  · let es : MulAut G ≃* Equiv.Perm (Fin 3) :=
      (holExercise14AutTransport e).trans automorphismsV4ByTable
    exact ⟨Group.isSolvable_of_isSolvable_injective (f := e.toMonoidHom) e.injective,
      Group.isSolvable_of_isSolvable_injective (f := es.toMonoidHom) es.injective⟩
  · let es := (holExercise14AutTransport e).trans automorphismsS3AllConjugations.symm
    exact ⟨Group.isSolvable_of_isSolvable_injective (f := e.toMonoidHom) e.injective,
      Group.isSolvable_of_isSolvable_injective (f := es.toMonoidHom) es.injective⟩

private abbrev HolEx14Space := Multiplicative (Fin 3 → ZMod 2)
private abbrev HolEx14GL := Matrix.GeneralLinearGroup (Fin 3) (ZMod 2)

theorem holExercise14WitnessCard :
    Nat.card HolEx14Space=8 ∧ Nat.card HolEx14GL=168 ∧
      Nat.card (HolomorphGroup HolEx14Space)=1344 := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  constructor
  · change Nat.card (Fin 3 → ZMod 2)=8
    rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin]
    decide
  · constructor
    · rw [Matrix.card_GL_field, ZMod.card]
      decide
    · rw [holElementaryOrder]
      decide

set_option maxRecDepth 8192 in
/-- Simplicity is the cited PSL₂(F₇) result transported to GL₃(F₂). -/
theorem holExercise14WitnessNonSolvable (simple : IsSimpleGroup HolEx14GL) :
    ¬ Group.IsSolvable (HolomorphGroup HolEx14Space) := by
  intro h
  let : IsSimpleGroup HolEx14GL := simple
  let : Group.IsSolvable (MulAut HolEx14Space) := (holExercise14SolvabilityIff.mp h).2
  have gl : Group.IsSolvable HolEx14GL :=
    Group.isSolvable_of_surjective (f := (elementaryAutomorphismsByMatrices 2 3).toMonoidHom)
      (elementaryAutomorphismsByMatrices 2 3).surjective
  let : IsMulCommutative HolEx14GL := ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr gl⟩⟩
  have prime : (Nat.card HolEx14GL).Prime := IsSimpleGroup.prime_card
  rw [holExercise14WitnessCard.2.1] at prime
  exact (by decide : ¬Nat.Prime 168) prime

private theorem holExercise14S4Solvable : Group.IsSolvable (Equiv.Perm (Fin 4)) := by
  open Arche.Lessons.Products.ComplementsAndSplitting in
  open Arche.Lessons.Products.InternalSemidirectProducts in
  have hc : Nat.card complementsEx04PairingsAction.ker=2^2 := by
    rw [complementsEx04PairingsKernel]
    exact internalSemiS4KleinSize
  have primeTwo : Fact (Nat.Prime 2) := ⟨by decide⟩
  let : Group.IsNilpotent (Arche.Lessons.Products.ComplementsAndSplitting.complementsEx04PairingsAction.ker) :=
    (IsPGroup.of_card hc).isNilpotent
  let : Group.IsSolvable (Equiv.Perm (Fin 3)) := holExercise14S3Solvable
  let f := Arche.Lessons.Products.ComplementsAndSplitting.complementsEx04PairingsAction
  exact Group.isSolvable_of_ker_le_range f.ker.subtype f
    (fun g hg => ⟨⟨g,hg⟩,rfl⟩)

/-- Apply the cited automorphism identifications for the four remaining groups of order eight. -/
theorem holExercise14OtherOrderEight (card : Nat.card G=8)
    (aut : Nat.card (MulAut G)=4 ∨ Nat.card (MulAut G)=8 ∨
      Nonempty (MulAut G ≃* Equiv.Perm (Fin 4))) :
    Group.IsSolvable (HolomorphGroup G) := by
  have primeTwo : Fact (Nat.Prime 2) := ⟨by decide⟩
  let : Finite G := Nat.finite_of_card_ne_zero (by rw [card]; decide)
  have size : Nat.card G=2^3 := card
  let : Group.IsNilpotent G := (IsPGroup.of_card size).isNilpotent
  apply holExercise14SolvabilityIff.mpr
  refine ⟨inferInstance,?_⟩
  rcases aut with eq | eq | ⟨e⟩
  · let : Finite (MulAut G) := Nat.finite_of_card_ne_zero (by rw [eq]; decide)
    have sizeA : Nat.card (MulAut G)=2^2 := eq
    let : Group.IsNilpotent (MulAut G) := (IsPGroup.of_card sizeA).isNilpotent
    infer_instance
  · let : Finite (MulAut G) := Nat.finite_of_card_ne_zero (by rw [eq]; decide)
    have sizeA : Nat.card (MulAut G)=2^3 := eq
    let : Group.IsNilpotent (MulAut G) := (IsPGroup.of_card sizeA).isNilpotent
    infer_instance
  · obtain ⟨e⟩ := e
    let : Group.IsSolvable (Equiv.Perm (Fin 4)) := holExercise14S4Solvable
    exact Group.isSolvable_of_isSolvable_injective (f := e.toMonoidHom) e.injective

end Solvability

end

section

open Arche.Lessons.Products.SemidirectProducts Subgroup

section Exercise17

local notation "R" => ZMod 8
local notation "H" => SemiNamedAffine (ZMod 8)
local notation "f" => semiNamedAffinePair (ZMod 8)
local notation "U" => (ZMod 8)ˣ

private def holExercise17Unit (a : R) (sq : a^2=1) : U :=
  semidirectSquareUnit a sq

private abbrev holExercise17Three : U := holExercise17Unit 3 (by decide)
private abbrev holExercise17Five : U := holExercise17Unit 5 (by decide)
private abbrev holExercise17Seven : U := holExercise17Unit 7 (by decide)

private abbrev holExercise17Projection : H →* U := SemidirectProduct.rightHom
abbrev holExercise17Translations : Subgroup H := holExercise17Projection.ker

def holExercise17UnitPair (u : U) : Subgroup U where
  carrier := {a | a=1 ∨ a=u}
  one_mem' := Or.inl rfl
  mul_mem' {a b} ha hb := by
    change a=1 ∨ a=u at ha
    change b=1 ∨ b=u at hb
    change a*b=1 ∨ a*b=u
    rcases ha with ha|ha <;> rcases hb with hb|hb <;> rw [ha,hb]
    · exact Or.inl (one_mul 1)
    · exact Or.inr (one_mul u)
    · exact Or.inr (mul_one u)
    · exact Or.inl ((by decide : ∀ a : U, a*a=1) u)
  inv_mem' {a} ha := by
    change a=1 ∨ a=u at ha
    change a⁻¹=1 ∨ a⁻¹=u
    rcases ha with ha|ha <;> rw [ha]
    · exact Or.inl inv_one
    · exact Or.inr ((by decide : ∀ a : U, a⁻¹=a) u)

abbrev holExercise17K (u : U) : Subgroup H :=
  (holExercise17UnitPair u).comap holExercise17Projection

private theorem holExercise17UnitCatalogue (B : Subgroup U) :
    B=⊥ ∨ B=holExercise17UnitPair holExercise17Three ∨
      B=holExercise17UnitPair holExercise17Five ∨
      B=holExercise17UnitPair holExercise17Seven ∨ B=⊤ := by
  have catalogue (a : U) :
      a=1 ∨ a=holExercise17Three ∨ a=holExercise17Five ∨ a=holExercise17Seven :=
    (by decide : ∀ a : U, a=1 ∨ a=holExercise17Three ∨ a=holExercise17Five ∨ a=holExercise17Seven) a
  have prod35 : holExercise17Three * holExercise17Five = holExercise17Seven := by decide
  have prod37 : holExercise17Three * holExercise17Seven = holExercise17Five := by decide
  have prod57 : holExercise17Five * holExercise17Seven = holExercise17Three := by decide
  have top (b₃ : holExercise17Three ∈ B) (b₅ : holExercise17Five ∈ B) : B=⊤ := by
    have b₇ : holExercise17Seven ∈ B := prod35 ▸ B.mul_mem b₃ b₅
    apply top_unique
    intro a _
    rcases catalogue a with rfl|rfl|rfl|rfl
    exacts [B.one_mem, b₃, b₅, b₇]
  have sole (u : U) (hu : u ∈ B) (only : ∀ a ∈ B, a=1 ∨ a=u) :
      B=holExercise17UnitPair u := by
    ext a
    change a∈B ↔ a=1 ∨ a=u
    exact ⟨only a, fun h => h.elim (fun h => h ▸ B.one_mem) (fun h => h ▸ hu)⟩
  by_cases b₃ : holExercise17Three ∈ B
  · by_cases b₅ : holExercise17Five ∈ B
    · exact Or.inr (Or.inr (Or.inr (Or.inr (top b₃ b₅))))
    · have b₇ : holExercise17Seven ∉ B := fun h => b₅ (prod37 ▸ B.mul_mem b₃ h)
      refine Or.inr (Or.inl (sole _ b₃ fun a ha => ?_))
      rcases catalogue a with rfl|rfl|rfl|rfl
      exacts [Or.inl rfl, Or.inr rfl, (b₅ ha).elim, (b₇ ha).elim]
  · by_cases b₅ : holExercise17Five ∈ B
    · have b₇ : holExercise17Seven ∉ B := fun h => b₃ (prod57 ▸ B.mul_mem b₅ h)
      refine Or.inr (Or.inr (Or.inl (sole _ b₅ fun a ha => ?_)))
      rcases catalogue a with rfl|rfl|rfl|rfl
      exacts [Or.inl rfl, (b₃ ha).elim, Or.inr rfl, (b₇ ha).elim]
    · by_cases b₇ : holExercise17Seven ∈ B
      · refine Or.inr (Or.inr (Or.inr (Or.inl (sole _ b₇ fun a ha => ?_))))
        rcases catalogue a with rfl|rfl|rfl|rfl
        exacts [Or.inl rfl, (b₃ ha).elim, (b₅ ha).elim, Or.inr rfl]
      · refine Or.inl (eq_bot_iff.mpr fun a ha => mem_bot.mpr ?_)
        rcases catalogue a with rfl|rfl|rfl|rfl
        exacts [rfl, (b₃ ha).elim, (b₅ ha).elim, (b₇ ha).elim]

/-- Part (a) applies subgroup correspondence to the multiplier projection. -/
theorem holExercise17OverTranslations (K : Subgroup H) :
    holExercise17Translations ≤ K ↔
      K=holExercise17Translations ∨ K=holExercise17K holExercise17Three ∨
      K=holExercise17K holExercise17Five ∨ K=holExercise17K holExercise17Seven ∨ K=⊤ := by
  constructor
  · intro h
    have eq := Subgroup.comap_map_eq_self h
    have cases := holExercise17UnitCatalogue (K.map holExercise17Projection)
    rcases cases with c|c|c|c|c <;> rw [c] at eq
    · exact Or.inl eq.symm
    · exact Or.inr (Or.inl eq.symm)
    · exact Or.inr (Or.inr (Or.inl eq.symm))
    · exact Or.inr (Or.inr (Or.inr (Or.inl eq.symm)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (eq.symm.trans (comap_top _)))))
  · rintro (rfl|rfl|rfl|rfl|rfl)
    exacts [le_rfl, (holExercise17UnitPair _).ker_le_comap _, (holExercise17UnitPair _).ker_le_comap _,
      (holExercise17UnitPair _).ker_le_comap _, le_top]

private theorem holExercise17Bit (j : ZMod 2) : j=0 ∨ j=1 :=
  (by decide : ∀ j : ZMod 2, j=0 ∨ j=1) j

private theorem holExercise17BitOne : (1 : ZMod 2) + 1 = 0 := by decide

private def holExercise17BitUnit (u : U) (j : ZMod 2) : U :=
  if j=0 then 1 else u

private def holExercise17SplitMap (a : R) (sq : a^2=1) :
    InvolutiveTwist a sq →* holExercise17K (holExercise17Unit a sq) where
  toFun x := ⟨f x.left.toAdd (holExercise17BitUnit (holExercise17Unit a sq) x.right.toAdd),
    by change holExercise17BitUnit _ _ = 1 ∨ holExercise17BitUnit _ _ = _
       unfold holExercise17BitUnit
       split <;> simp⟩
  map_one' := rfl
  map_mul' x y := by
    apply Subtype.ext
    obtain ⟨⟨b,j⟩,rfl⟩ := (cyclicTwistPairEquiv 2 _ _ :
      InvolutiveTwist a sq ≃ R × ZMod 2).symm.surjective x
    obtain ⟨⟨d,k⟩,rfl⟩ := (cyclicTwistPairEquiv 2 _ _ :
      InvolutiveTwist a sq ≃ R × ZMod 2).symm.surjective y
    change f (involutiveTwistPair a sq b j * involutiveTwistPair a sq d k).left.toAdd
        (holExercise17BitUnit _ (involutiveTwistPair a sq b j * involutiveTwistPair a sq d k).right.toAdd)
      = f b (holExercise17BitUnit _ j) * f d (holExercise17BitUnit _ k)
    rcases holExercise17Bit j with rfl|rfl <;> rcases holExercise17Bit k with rfl|rfl
    · rw [involutiveTwistPairMul0, semiNamedAffinePair_mul]
      change f (b+d) (holExercise17BitUnit _ ((0:ZMod 2)+0)) =
        f (b+(holExercise17BitUnit _ 0 : R)*d) (holExercise17BitUnit _ 0 * holExercise17BitUnit _ 0)
      simp [holExercise17BitUnit]
    · rw [involutiveTwistPairMul0, semiNamedAffinePair_mul]
      change f (b+d) (holExercise17BitUnit _ 1) =
        f (b+(holExercise17BitUnit _ 0 : R)*d) (holExercise17BitUnit _ 0 * holExercise17BitUnit _ 1)
      simp [holExercise17BitUnit]
    · rw [involutiveTwistPairMul1, semiNamedAffinePair_mul]
      change f (b+a*d) (holExercise17BitUnit _ 1) =
        f (b+(holExercise17BitUnit _ 1 : R)*d) (holExercise17BitUnit _ 1 * holExercise17BitUnit _ 0)
      simp [holExercise17BitUnit, holExercise17Unit, semidirectSquareUnit_val]
    · rw [involutiveTwistPairMul1, semiNamedAffinePair_mul]
      change f (b+a*d) (holExercise17BitUnit _ ((1:ZMod 2)+1)) =
        f (b+(holExercise17BitUnit _ 1 : R)*d) (holExercise17BitUnit _ 1 * holExercise17BitUnit _ 1)
      have h := semidirectSquareUnit_period a sq
      rw [pow_two] at h
      simp [holExercise17BitOne, holExercise17BitUnit, holExercise17Unit, semidirectSquareUnit_val, h]

/-- Part (b) uses the displayed split normal form (t_b f_{a,0}^j). -/
noncomputable def holExercise17Split (a : R) (sq : a^2=1) (ne : a≠1) :
    InvolutiveTwist a sq ≃* holExercise17K (holExercise17Unit a sq) := by
  let e := holExercise17SplitMap a sq
  apply MulEquiv.ofBijective e
  constructor
  · intro x y he
    have hl := congrArg (fun z : holExercise17K (holExercise17Unit a sq) => z.val.left) he
    have hr := congrArg (fun z : holExercise17K (holExercise17Unit a sq) => z.val.right) he
    refine SemidirectProduct.ext hl ?_
    change holExercise17BitUnit (holExercise17Unit a sq) x.right.toAdd =
      holExercise17BitUnit (holExercise17Unit a sq) y.right.toAdd at hr
    have un : holExercise17Unit a sq ≠ 1 :=
      fun h => ne (congrArg (fun u : U => (u : R)) h)
    rcases holExercise17Bit x.right.toAdd with hx|hx <;>
      rcases holExercise17Bit y.right.toAdd with hy|hy
    all_goals first
    | exact congrArg Multiplicative.ofAdd (hx.trans hy.symm)
    | rw [hx,hy] at hr; simp [holExercise17BitUnit, un, Ne.symm un] at hr
  · rintro ⟨⟨v,u⟩,hu⟩
    change u=1 ∨ u=holExercise17Unit a sq at hu
    rcases hu with rfl|rfl
    · exact ⟨involutiveTwistPair a sq v.toAdd 0, rfl⟩
    · exact ⟨involutiveTwistPair a sq v.toAdd 1, rfl⟩

theorem holExercise17SplitDistinct (a b : R) (asq : a^2=1) (bsq : b^2=1)
    (ha : a ∈ ({3,5,7} : Finset R)) (hb : b ∈ ({3,5,7} : Finset R)) (diff : a≠b) :
    ¬Nonempty (holExercise17K (holExercise17Unit a asq) ≃*
      holExercise17K (holExercise17Unit b bsq)) := by
  have ane : a≠1 := fun h => (by decide : (1 : R) ∉ ({3,5,7} : Finset R)) (h ▸ ha)
  have bne : b≠1 := fun h => (by decide : (1 : R) ∉ ({3,5,7} : Finset R)) (h ▸ hb)
  rintro ⟨e⟩
  exact exercise18TwistEightDistinguished a b asq bsq ha hb diff
    ⟨(holExercise17Split a asq ane).trans (e.trans (holExercise17Split b bsq bne).symm)⟩

end Exercise17

end

section

open Arche.Lessons.Products.SemidirectProducts Subgroup

section Exercise17CountAndWitness

local notation "R" => ZMod 8
local notation "H" => SemiNamedAffine (ZMod 8)
local notation "f" => semiNamedAffinePair (ZMod 8)
local notation "U" => (ZMod 8)ˣ

private def holExercise17UnitBySq (a : R) (sq : a^2=1) : U := semidirectSquareUnit a sq
private abbrev holExercise17Unit3 : U := holExercise17UnitBySq 3 (by decide)
private abbrev holExercise17Unit5 : U := holExercise17UnitBySq 5 (by decide)
private abbrev holExercise17Unit7 : U := holExercise17UnitBySq 7 (by decide)

private local instance : Fintype H := Fintype.ofEquiv _ SemidirectProduct.equivProd.symm

private def holExercise17Count (u : U) (k : ℕ) :=
  (Finset.univ.filter fun p : R × U => (p.2=1 ∨ p.2=u) ∧
    holExerciseOrderDisplay8 p.1 p.2=k).card

private theorem holExercise17CountIsOrder (u : U) (k : ℕ) :
    Nat.card {x : holExercise17K u // orderOf x=k} = holExercise17Count u k := by
  let e : {x : holExercise17K u // orderOf x=k} ≃
      {p : R × U // (p.2=1 ∨ p.2=u) ∧ holExerciseOrderDisplay8 p.1 p.2=k} :=
    { toFun := fun x => ⟨(x.val.val.left.toAdd,x.val.val.right), x.val.property, by
        have h : orderOf (x.val : H) = k := by
          exact (orderOf_injective (holExercise17K u).subtype
            (holExercise17K u).subtype_injective x.val).trans x.property
        exact (holExerciseOrder8 _ _).symm.trans h⟩
      invFun := fun p => ⟨⟨f p.val.1 p.val.2,p.property.1⟩, by
        rw [← orderOf_injective _ (holExercise17K u).subtype_injective]
        exact (holExerciseOrder8 _ _).trans p.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, holExercise17Count]
  exact (Nat.card_congr (Equiv.subtypeEquivProp (funext fun p =>
    propext (by simp)))).trans (Nat.card_eq_finsetCard _)

/-- The multipliers are separated before the Exercise 2 order table is counted. -/
theorem holExercise17OrderTables :
    (∀ k : Fin 9, Nat.card {x : holExercise17K holExercise17Unit7 // orderOf x=k.val} =
      (![0,1,9,0,2,0,0,0,4] : Fin 9 → ℕ) k) ∧
    (∀ k : Fin 9, Nat.card {x : holExercise17K holExercise17Unit3 // orderOf x=k.val} =
      (![0,1,5,0,6,0,0,0,4] : Fin 9 → ℕ) k) ∧
    (∀ k : Fin 9, Nat.card {x : holExercise17K holExercise17Unit5 // orderOf x=k.val} =
      (![0,1,3,0,4,0,0,0,8] : Fin 9 → ℕ) k) := by
  simp only [holExercise17CountIsOrder]
  decide

def holExercise17A : H := f 1 holExercise17Unit5
def holExercise17B : H := f 0 holExercise17Unit3

theorem holExercise17ABRelations :
    orderOf holExercise17A=8 ∧ orderOf holExercise17B=2 ∧
      holExercise17B * holExercise17A * holExercise17B⁻¹ = f 3 holExercise17Unit5 ∧
      holExercise17A⁻¹ = f 3 holExercise17Unit5 ∧ holExercise17A^2 = f 6 1 :=
  ⟨(holExerciseOrder8 _ _).trans (by decide), (holExerciseOrder8 _ _).trans (by decide),
    by decide, by decide, by decide⟩

private def holExercise17NormalForm (x : DihedralGroup 8) : H :=
  match x with
  | .r i => holExercise17A^i.val
  | .sr i => holExercise17B*holExercise17A^i.val

private def holExercise17FromDihedral : DihedralGroup 8 →* H where
  toFun := holExercise17NormalForm
  map_one' := rfl
  map_mul' x y := by
    exact (by decide : ∀ a b : DihedralGroup 8,
      holExercise17NormalForm (a*b)=holExercise17NormalForm a*holExercise17NormalForm b) x y

abbrev holExercise17Generated : Subgroup H := closure {holExercise17A, holExercise17B}

theorem holExercise17GeneratedIsNormalForms :
    holExercise17Generated = holExercise17FromDihedral.range := by
  apply le_antisymm
  · apply Subgroup.closure_le _ |>.mpr
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl|rfl
    · exact ⟨DihedralGroup.r 1, by decide⟩
    · exact ⟨DihedralGroup.sr 0, by decide⟩
  · rintro x ⟨g,rfl⟩
    have ha : holExercise17A ∈ holExercise17Generated := subset_closure (by simp)
    have hb : holExercise17B ∈ holExercise17Generated := subset_closure (by simp)
    rcases g with i|i
    · exact holExercise17Generated.pow_mem ha i.val
    · exact holExercise17Generated.mul_mem hb (holExercise17Generated.pow_mem ha i.val)

noncomputable def holExercise17GeneratedDihedral : DihedralGroup 8 ≃* holExercise17Generated :=
  (MulEquiv.ofBijective holExercise17FromDihedral.rangeRestrict
    ⟨MonoidHom.rangeRestrict_injective_iff.mpr (by decide : Function.Injective holExercise17NormalForm),
      MonoidHom.rangeRestrict_surjective _⟩).trans
    (MulEquiv.subgroupCongr holExercise17GeneratedIsNormalForms.symm)

theorem holExercise17GeneratedOrder : Nat.card holExercise17Generated=16 := by
  rw [← Nat.card_congr holExercise17GeneratedDihedral.toEquiv, Nat.card_eq_fintype_card]
  decide

theorem holExercise17GeneratedTranslations (b : R) :
    f b 1 ∈ holExercise17Generated ↔ b=0 ∨ b=2 ∨ b=4 ∨ b=6 := by
  rw [holExercise17GeneratedIsNormalForms]
  exact (by decide : ∀ b : R, (∃ x : DihedralGroup 8,
    holExercise17NormalForm x=f b 1) ↔ b=0 ∨ b=2 ∨ b=4 ∨ b=6) b

theorem holExercise17GeneratedDoesNotContainTranslations :
    ¬ holExercise17Translations ≤ holExercise17Generated := by
  intro h
  have ht : f 1 1 ∈ holExercise17Translations := rfl
  exact (by decide : ¬ ((1:R)=0 ∨ (1:R)=2 ∨ (1:R)=4 ∨ (1:R)=6))
    ((holExercise17GeneratedTranslations 1).mp (h ht))

end Exercise17CountAndWitness

end

section

section Exercise18

open scoped Pointwise

variable (G : Type*) [Group G]

abbrev holExercise18Multiple : Subgroup (Equiv.Perm G) :=
  Subgroup.normalizer (HolLeftNormalizer G : Set (Equiv.Perm G))

theorem holExercise18RegularLeft :
    Function.Bijective (fun t : HolLeftTranslations G => t.val (1 : G)) := by
  constructor
  · intro l r e
    obtain ⟨x, ex⟩ := l.property
    obtain ⟨y, ey⟩ := r.property
    apply Subtype.ext
    rw [← ex, ← ey]
    apply congrArg (holLeftTranslation G)
    simpa [← ex, ← ey, holLeftTranslationApply] using e
  · intro x
    exact ⟨⟨holLeftTranslation G x, ⟨x,rfl⟩⟩, by simp [holLeftTranslationApply]⟩

noncomputable def holExercise18LeftIso : G ≃* HolLeftTranslations G :=
  MulEquiv.ofBijective (holLeftTranslation G).rangeRestrict
    ⟨MonoidHom.rangeRestrict_injective_iff.mpr (holLeftTranslationInjective G),
      MonoidHom.rangeRestrict_surjective _⟩

theorem holExercise18Inversion :
    Equiv.inv G ∈ holExercise18Multiple G ∧
      (Equiv.inv G ∈ HolLeftNormalizer G ↔ ∀ x y : G, x*y=y*x) := by
  constructor
  · rw [holExercise18Multiple, Subgroup.mem_normalizer_iff_map_conj_eq]
    change (Subgroup.normalizer (HolLeftTranslations G : Set (Equiv.Perm G))).map
      (MulAut.conj (Equiv.inv G)).toMonoidHom = HolLeftNormalizer G
    rw [holMapNormalizer, holInversionCarriesLeftSubgroupToRight, holNormalizerLeftEqRight]
  · rw [Subgroup.mem_normalizer_iff_map_conj_eq]
    change (HolLeftTranslations G).map (MulAut.conj (Equiv.inv G)).toMonoidHom =
      HolLeftTranslations G ↔ _
    rw [holInversionCarriesLeftSubgroupToRight]
    constructor
    · intro he x y
      obtain ⟨z, hz⟩ := (show holRightTranslation G x⁻¹ ∈ HolLeftTranslations G from
        he ▸ ⟨x⁻¹, rfl⟩)
      have atOne := congrArg (fun q : Equiv.Perm G => q 1) hz
      have atY := congrArg (fun q : Equiv.Perm G => q y) hz
      simp only [holLeftTranslationApply, holRightTranslationApply, mul_one, inv_inv, one_mul] at atOne
      simpa only [holLeftTranslationApply, holRightTranslationApply, inv_inv, atOne] using atY
    · intro comm
      ext q
      constructor
      · rintro ⟨g, rfl⟩
        exact ⟨g⁻¹, Equiv.ext fun x => comm _ _⟩
      · rintro ⟨g, rfl⟩
        exact ⟨g⁻¹, Equiv.ext fun x => by
          simp only [holRightTranslationApply, holLeftTranslationApply, inv_inv]
          exact comm _ _⟩

def holExercise18Eligible : Set (Subgroup (Equiv.Perm G)) :=
  {T | T ≤ HolLeftNormalizer G ∧ Function.Bijective (fun t : T => t.val (1 : G)) ∧
    Nonempty (G ≃* T) ∧ Subgroup.normalizer (T : Set (Equiv.Perm G)) = HolLeftNormalizer G}

theorem holExercise18EligibleConjugates :
    holExercise18Eligible G = Set.range (fun γ : holExercise18Multiple G =>
      (HolLeftTranslations G).map (MulAut.conj γ.val).toMonoidHom) := by
  ext T
  change (_ ∧ _ ∧ _ ∧ _) ↔ _
  constructor
  · rintro ⟨_, reg, ⟨iso⟩, norm⟩
    obtain ⟨γ, eq⟩ := (holRegularConjugacyClassification (HolLeftTranslations G) 1
      (holExercise18RegularLeft G) T).mpr ⟨reg, ⟨(holExercise18LeftIso G).symm.trans iso⟩⟩
    change (HolLeftTranslations G).map (MulAut.conj γ).toMonoidHom = T at eq
    have mem : γ ∈ holExercise18Multiple G := by
      apply Subgroup.mem_normalizer_iff_map_conj_eq.mpr
      change (Subgroup.normalizer (HolLeftTranslations G : Set (Equiv.Perm G))).map
        (MulAut.conj γ).toMonoidHom = HolLeftNormalizer G
      rw [holMapNormalizer, eq, norm]
    exact ⟨⟨γ,mem⟩,eq⟩
  · rintro ⟨γ, rfl⟩
    let L := HolLeftTranslations G
    let N := HolLeftNormalizer G
    have mem := Subgroup.mem_normalizer_iff_map_conj_eq.mp γ.property
    change N.map (MulAut.conj γ.val).toMonoidHom = N at mem
    have ⟨reg, ⟨iso⟩⟩ := (holRegularConjugacyClassification (HolLeftTranslations G) 1
      (holExercise18RegularLeft G) (L.map (MulAut.conj γ.val).toMonoidHom)).mp ⟨γ.val,rfl⟩
    refine ⟨?_, reg, ⟨(holExercise18LeftIso G).trans iso⟩, ?_⟩
    · change L.map (MulAut.conj γ.val).toMonoidHom ≤ N
      rw [← mem]
      exact Subgroup.map_mono L.le_normalizer
    · rw [← holMapNormalizer]
      exact mem

theorem holExercise18IndexByEligible [Finite G] :
    (holExercise18Eligible G).ncard =
      ((HolLeftNormalizer G).subgroupOf (holExercise18Multiple G)).index := by
  let M := holExercise18Multiple G
  let : MulAction M (Subgroup (Equiv.Perm G)) :=
    MulAction.compHom _ (MulAut.conj.comp M.subtype)
  have orbit : MulAction.orbit M (HolLeftTranslations G) =
      Set.range (fun γ : M => (HolLeftTranslations G).map (MulAut.conj γ.val).toMonoidHom) := rfl
  have stab : MulAction.stabilizer M (HolLeftTranslations G) =
      (HolLeftNormalizer G).subgroupOf M := by
    ext x
    exact Subgroup.mem_normalizer_iff_map_conj_eq.symm
  rw [holExercise18EligibleConjugates, ← orbit, ← MulAction.index_stabilizer, stab]

end Exercise18

end

section

open Arche.Lessons.Homomorphisms.Automorphisms
open Arche.Lessons.Homomorphisms.SimpleGroups
open scoped commutatorElement

section Exercise18Symmetric

private theorem holExercise18NormalIntersectionNontrivial {P : Type*} [Group P]
    (T A B N : Subgroup P) (hT : T ≤ N) (hA : A ≤ N)
    (nT : Subgroup.normalizer (T : Set P)=N) (nA : Subgroup.normalizer (A : Set P)=N)
    (cA : Subgroup.centralizer (A : Set P)=B) (nonB : ¬T≤B) :
    A.subgroupOf T ≠ ⊥ := by
  intro trivial
  apply nonB
  intro t ht
  rw [← cA, Subgroup.mem_centralizer_iff]
  intro a ha
  have haT : a ∈ Subgroup.normalizer (T : Set P) := nT.symm ▸ hA ha
  have htA : t ∈ Subgroup.normalizer (A : Set P) := nA.symm ▸ hT ht
  have hAT := (Subgroup.mem_normalizer_iff.mp haT t).mp ht
  have hTA := (Subgroup.mem_normalizer_iff.mp htA a).mp ha
  have hT' : ⁅t,a⁆ ∈ T := by
    have eq : ⁅t,a⁆ = t*(a*t*a⁻¹)⁻¹ := by rw [commutatorElement_def]; group
    rw [eq]
    exact T.mul_mem ht (T.inv_mem hAT)
  have hA' : ⁅t,a⁆ ∈ A := A.mul_mem hTA (A.inv_mem ha)
  have hc : (⟨⁅t,a⁆,hT'⟩ : T) ∈ (⊥ : Subgroup T) := trivial ▸ hA'
  exact (commutatorElement_eq_one_iff_mul_comm.mp
    (congrArg Subtype.val (Subgroup.mem_bot.mp hc))).symm

private theorem holExercise18RightIso (G : Type*) [Group G] :
    Nonempty (G ≃* HolRightTranslations G) :=
  ⟨MulEquiv.ofBijective (holRightTranslation G).rangeRestrict
    ⟨MonoidHom.rangeRestrict_injective_iff.mpr (holRightTranslationInjective G),
      MonoidHom.rangeRestrict_surjective _⟩⟩

private theorem holExercise18LeftRightEligible (G : Type*) [Group G] :
    HolLeftTranslations G ∈ holExercise18Eligible G ∧
      HolRightTranslations G ∈ holExercise18Eligible G := by
  rw [holExercise18EligibleConjugates]
  refine ⟨⟨1,?_⟩,⟨⟨Equiv.inv G,(holExercise18Inversion G).1⟩,
    holInversionCarriesLeftSubgroupToRight G⟩⟩
  have he : (MulAut.conj (1 : Equiv.Perm G)).toMonoidHom = MonoidHom.id _ := by
    apply MonoidHom.ext
    intro x
    simp
  change (HolLeftTranslations G).map (MulAut.conj (1 : Equiv.Perm G)).toMonoidHom = _
  rw [he, Subgroup.map_id]

/-- Two distinct proper nontrivial intersections with the translation factors cannot both
be the unique proper nontrivial normal subgroup of the symmetric group of degree three. -/
theorem holExercise18S3ExactEligible :
    holExercise18Eligible AutomorphismsS3 =
      {HolLeftTranslations AutomorphismsS3, HolRightTranslations AutomorphismsS3} := by
  let G := AutomorphismsS3
  let L := HolLeftTranslations G
  let R := HolRightTranslations G
  let N := HolLeftNormalizer G
  have nR : Subgroup.normalizer (R : Set (Equiv.Perm G))=N :=
    (holNormalizerLeftEqRight G).symm
  have rN : R ≤ N := nR ▸ R.le_normalizer
  have disjoint : L ⊓ R = ⊥ := by
    rw [holLeftRightIntersection, automorphismsS3CentreTrivial, Subgroup.map_bot]
  ext T
  constructor
  · rintro ⟨hT, _, ⟨iso⟩, nT⟩
    by_cases hL : T=L
    · exact Or.inl hL
    by_cases hR : T=R
    · exact Or.inr hR
    have nonL : ¬ T≤L := fun h =>
      hL (Subgroup.eq_of_le_of_card_ge h
        ((Nat.card_congr (holExercise18LeftIso G).toEquiv).symm.trans
          (Nat.card_congr iso.toEquiv) |> le_of_eq))
    obtain ⟨ri⟩ := holExercise18RightIso G
    have nonR : ¬ T≤R := fun h =>
      hR (Subgroup.eq_of_le_of_card_ge h
        ((Nat.card_congr ri.toEquiv).symm.trans (Nat.card_congr iso.toEquiv) |> le_of_eq))
    have Lnon : L.subgroupOf T ≠ ⊥ :=
      holExercise18NormalIntersectionNontrivial T L R N hT L.le_normalizer nT rfl
        (holLeftCentraliserByValue G) nonR
    have Rnon : R.subgroupOf T ≠ ⊥ :=
      holExercise18NormalIntersectionNontrivial T R L N hT rN nT nR
        (holRightCentraliserByValue G) nonL
    have Lproper : L.subgroupOf T ≠ ⊤ := fun he => nonL (fun x hx =>
      show (⟨x,hx⟩ : T) ∈ L.subgroupOf T from he.symm ▸ Subgroup.mem_top _)
    have Rproper : R.subgroupOf T ≠ ⊤ := fun he => nonR (fun x hx =>
      show (⟨x,hx⟩ : T) ∈ R.subgroupOf T from he.symm ▸ Subgroup.mem_top _)
    have pull (A : Subgroup (Equiv.Perm G))
        (normal : Subgroup.normalizer (A : Set (Equiv.Perm G))=N)
        (nb : A.subgroupOf T ≠ ⊥) (nt : A.subgroupOf T ≠ ⊤) :
        (A.subgroupOf T).map iso.symm.toMonoidHom=simpleExamplesS3Alternating := by
      have norm : (A.subgroupOf T).Normal := ⟨fun x hx y =>
        (Subgroup.mem_normalizer_iff.mp (normal.symm ▸ hT y.property) x.val).mp hx⟩
      rcases (simpleExamplesS3NormalsAndMaximal _).1.mp
        (MulEquiv.normal_map_iff.mpr norm) with hb|hs|ht
      · exact (nb ((iso.symm.mapSubgroup).injective (hb.trans (Subgroup.map_bot _).symm))).elim
      · exact hs
      · have top : (⊤ : Subgroup T).map iso.symm.toMonoidHom=⊤ :=
          Subgroup.map_top_of_surjective _ iso.symm.surjective
        exact (nt ((iso.symm.mapSubgroup).injective (ht.trans top.symm))).elim
    have intersection := (iso.symm.mapSubgroup).injective
      ((pull L rfl Lnon Lproper).trans (pull R nR Rnon Rproper).symm)
    exfalso
    apply Lnon
    apply le_antisymm ?_ bot_le
    intro x hx
    have xr : x ∈ R.subgroupOf T := intersection ▸ hx
    have both : x.val ∈ L ⊓ R := ⟨hx,xr⟩
    rw [disjoint, Subgroup.mem_bot] at both
    exact Subgroup.mem_bot.mpr (Subtype.ext both)
  · rintro (rfl|rfl)
    exacts [(holExercise18LeftRightEligible G).1, (holExercise18LeftRightEligible G).2]

theorem holExercise18S3IndexAndOrder :
    ((HolLeftNormalizer AutomorphismsS3).subgroupOf (holExercise18Multiple AutomorphismsS3)).index=2 ∧
    Nat.card (holExercise18Multiple AutomorphismsS3)=72 := by
  let G := AutomorphismsS3
  let L := HolLeftTranslations G
  let R := HolRightTranslations G
  let N := HolLeftNormalizer G
  let M := holExercise18Multiple G
  have LG : Nat.card L = 6 := (Nat.card_congr (holExercise18LeftIso G).toEquiv).symm.trans
    (Nat.card_eq_fintype_card.trans (by decide))
  have distinct : L ≠ R := by
    intro eq
    have both : L ⊓ R = _ := holLeftRightIntersection G
    rw [← eq, inf_idem, automorphismsS3CentreTrivial, Subgroup.map_bot] at both
    rw [both, Subgroup.card_bot] at LG
    omega
  have index : (N.subgroupOf M).index=2 := by
    rw [← holExercise18IndexByEligible, holExercise18S3ExactEligible, Set.ncard_pair distinct]
  have orderN : Nat.card N = 36 := by
    rw [← Nat.card_congr (holomorphicNormalizerIso G).toEquiv, holomorphCard,
      automorphismsS3GroupOrders.1]
    rw [Nat.card_eq_fintype_card]
    decide
  refine ⟨index, ?_⟩
  have count := Subgroup.index_mul_card (N.subgroupOf M)
  rw [index, Nat.card_congr (Subgroup.subgroupOfEquivOfLe N.le_normalizer).toEquiv,
    orderN] at count
  exact count.symm

end Exercise18Symmetric

end

section

open Arche.Lessons.Cosets.NormalSubgroups
open Arche.Lessons.Homomorphisms.Automorphisms

section Exercise18Abelian

private abbrev holExercise18C4 := Multiplicative (ZMod 4)

theorem holExercise18C4Order :
    holExercise18Multiple holExercise18C4 = HolLeftNormalizer holExercise18C4 ∧
      Nat.card (holExercise18Multiple holExercise18C4)=8 := by
  let G := holExercise18C4
  let N := HolLeftNormalizer G
  let M := holExercise18Multiple G
  have ncard : Nat.card N=8 := by
    rw [← Nat.card_congr (holomorphicNormalizerIso G).toEquiv]
    exact (holCyclicOrder 4).trans (by decide)
  have size : Nat.card (Equiv.Perm G)=24 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm]
    decide
  have ind : N.index=3 := by rw [N.index_eq_card_div, size, ncard]
  have contained : N≤M := N.le_normalizer
  have nnormal : ¬ N.Normal := by
    let iso : Equiv.Perm G ≃* Equiv.Perm (Fin 4) :=
      (Fintype.equivOfCardEq (by decide : Fintype.card G=Fintype.card (Fin 4))).permCongrHom
    intro hn
    let mapN := N.map iso.toMonoidHom
    have mappedCard : Nat.card mapN=8 :=
      (Nat.card_congr (iso.subgroupMap N).toEquiv).symm.trans ncard
    have mappedNormal : mapN.Normal := by
      change (N.map (iso : Equiv.Perm G →* Equiv.Perm (Fin 4))).Normal
      exact MulEquiv.normal_map_iff.mpr hn
    rcases (symmetricFourNormalSubgroupsByClassSizes mapN).mp mappedNormal with hb|hk|ha|ht
    · rw [hb, Subgroup.card_bot] at mappedCard
      contradiction
    · rw [hk] at mappedCard
      change Nat.card ↥({1, Equiv.swap 0 1 * Equiv.swap 2 3,
        Equiv.swap 0 2 * Equiv.swap 1 3, Equiv.swap 0 3 * Equiv.swap 1 2} :
          Finset (Equiv.Perm (Fin 4))) = 8 at mappedCard
      rw [Nat.card_eq_finsetCard] at mappedCard
      exact (by decide : ({1, Equiv.swap 0 1 * Equiv.swap 2 3,
        Equiv.swap 0 2 * Equiv.swap 1 3, Equiv.swap 0 3 * Equiv.swap 1 2} :
          Finset (Equiv.Perm (Fin 4))).card ≠ 8) mappedCard
    · rw [ha] at mappedCard
      have ac : Nat.card (alternatingGroup (Fin 4))=12 := by
        rw [Nat.card_eq_fintype_card, card_alternatingGroup]
        decide
      omega
    · rw [ht, Subgroup.card_top, Nat.card_eq_fintype_card, Fintype.card_perm] at mappedCard
      norm_num [Nat.factorial] at mappedCard
  have divides : M.index ∣ 3 := ind ▸ Subgroup.index_dvd_of_le contained
  have cases := (Nat.dvd_prime Nat.prime_three).mp divides
  have eq : M=N := by
    rcases cases with one|three
    · exact (nnormal (Subgroup.normalizer_eq_top_iff.mp (Subgroup.index_eq_one.mp one))).elim
    · have hdiv : N.index ∣ M.index := by rw [ind, three]
      exact (Subgroup.eq_of_index_dvd_index contained hdiv).symm
  change M=N ∧ Nat.card M=8
  exact ⟨eq,eq.symm ▸ ncard⟩

theorem holExercise18V4Order :
    holExercise18Multiple AutomorphismsV4 = HolLeftNormalizer AutomorphismsV4 ∧
      Nat.card (holExercise18Multiple AutomorphismsV4)=24 := by
  let G := AutomorphismsV4
  let N := HolLeftNormalizer G
  let M := holExercise18Multiple G
  have size : Nat.card G=4 := IsKleinFour.card_four
  have order : Nat.card N=24 := by
    rw [← Nat.card_congr (holomorphicNormalizerIso G).toEquiv, holomorphCard, size,
      automorphismsV4LinearBasisCount.2.2.2]
  have top : N=⊤ := by
    apply Subgroup.eq_top_of_card_eq
    rw [order, Nat.card_eq_fintype_card, Fintype.card_perm]
    decide
  have eq : M=N := le_antisymm (top.symm ▸ le_top) N.le_normalizer
  change M=N ∧ Nat.card M=24
  exact ⟨eq,eq.symm ▸ order⟩

end Exercise18Abelian

end

section

open Arche.Lessons.Homomorphisms.Automorphisms

section Exercise12

variable {G X : Type*} [Group G]

def holExercise12RegularCopies (G X : Type*) [Group G] (x : X) :
    Set (Subgroup (Equiv.Perm X)) :=
  {T | Function.Bijective (fun t : T => t.val x) ∧ Nonempty (G ≃* T)}

private def holExercise12AutEquiv {A B : Type*} [Group A] [Group B] (e : A ≃* B) :
    MulAut A ≃ MulAut B where
  toFun f := (e.symm.trans f).trans e
  invFun f := (e.trans f).trans e.symm
  left_inv f := MulEquiv.ext <| by intro a; simp
  right_inv f := MulEquiv.ext <| by intro b; simp

/-- Count regular copies of a specified group by relabelling its left regular representation. -/
theorem holExercise12ConjugatesCount [Finite X] (e : G ≃ X) (x : X) :
    (holExercise12RegularCopies G X x).ncard =
      (Nat.card X).factorial / (Nat.card X * Nat.card (MulAut G)) := by
  let L := HolLeftTranslations G
  let cong : Equiv.Perm G ≃* Equiv.Perm X := e.permCongrHom
  let T := L.map cong.toMonoidHom
  let iso : G ≃* T := (holExercise18LeftIso G).trans (cong.subgroupMap L)
  have atOne (g : G) : (iso g).val (e 1) = e g := by
    change e (holLeftTranslation G g (e.symm (e 1))) = e g
    simp [holLeftTranslationApply]
  have base : Function.Bijective (fun t : T => t.val (e 1)) := by
    have h : (fun t : T => t.val (e 1)) = e ∘ iso.symm := by
      funext t
      obtain ⟨g,rfl⟩ := iso.surjective t
      simpa using atOne g
    rw [h]
    exact e.bijective.comp iso.symm.bijective
  have reg := holRegularAtEveryPoint T (e 1) base x
  have setEq : holExercise12RegularCopies G X x =
      Set.range (fun γ : Equiv.Perm X => T.map (MulAut.conj γ).toMonoidHom) := by
    ext U
    rw [holRegularConjugacyClassification T x reg]
    change (_ ∧ Nonempty (G ≃* U)) ↔ (_ ∧ Nonempty (T ≃* U))
    exact and_congr_right (fun _ => ⟨fun ⟨f⟩ => ⟨iso.symm.trans f⟩,
      fun ⟨f⟩ => ⟨iso.trans f⟩⟩)
  rw [setEq, holRegularConjugatesCount T x reg, ← Nat.card_congr (holExercise12AutEquiv iso)]

private noncomputable def holExercise12Label (G : Type*) [Finite G] (n : ℕ)
    (card : Nat.card G=n) : G ≃ Fin n :=
  (Finite.equivFin G).trans (finCongr card)

theorem holExercise12Counts :
    (holExercise12RegularCopies (Multiplicative (ZMod 4)) (Fin 4) 0).ncard = 3 ∧
    (holExercise12RegularCopies AutomorphismsV4 (Fin 4) 0).ncard = 1 ∧
    (holExercise12RegularCopies (Multiplicative (ZMod 6)) (Fin 6) 0).ncard = 60 ∧
    (holExercise12RegularCopies AutomorphismsS3 (Fin 6) 0).ncard = 20 := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [holExercise12ConjugatesCount (holExercise12Label _ 4 (by
      rw [Nat.card_eq_fintype_card]; decide)), automorphismsSmallCyclicCounts.2.2.1]
    simp
    decide
  · rw [holExercise12ConjugatesCount (holExercise12Label _ 4 (by
      rw [Nat.card_eq_fintype_card]; decide)), automorphismsV4LinearBasisCount.2.2.2]
    simp
    decide
  · rw [holExercise12ConjugatesCount (holExercise12Label _ 6 (by
      rw [Nat.card_eq_fintype_card]; decide)), automorphismsSmallCyclicCounts.2.2.2.2]
    simp
    decide
  · rw [holExercise12ConjugatesCount (holExercise12Label _ 6 (by
      rw [Nat.card_eq_fintype_card]; decide)), automorphismsS3GroupOrders.1]
    simp
    decide

end Exercise12

end

section

open Arche.Lessons.Homomorphisms.Automorphisms Subgroup

section Exercise12Descriptions

/-- A cyclic group's evaluation is bijective precisely when its generator cycles over all points. -/
theorem holExercise12RegularZpowersIffFullCycle {X : Type*} (f : Equiv.Perm X) (x : X) :
    Function.Bijective (fun q : zpowers f => q.val x) ↔ f.IsCycleOn Set.univ := by
  constructor
  · intro reg
    refine ⟨f.bijective.bijOn_univ, fun a _ b _ => ?_⟩
    obtain ⟨⟨q,hq⟩,eq⟩ := (holRegularAtEveryPoint (zpowers f) x reg a).surjective b
    obtain ⟨k,rfl⟩ := hq
    exact ⟨k,eq⟩
  · intro cycle
    have trans : ∀ b : X, ∃ t : zpowers f, t.val x=b := fun b => by
      obtain ⟨k,hk⟩ := cycle.2 (Set.mem_univ x) (Set.mem_univ b)
      exact ⟨⟨f^k, ⟨k,rfl⟩⟩,hk⟩
    refine ⟨?_,trans⟩
    intro l r e
    have incl (a : zpowers f) : a.val ∈ centralizer (zpowers f : Set (Equiv.Perm X)) := by
      apply mem_centralizer_iff.mpr
      intro q hq
      obtain ⟨j,rfl⟩ := hq
      obtain ⟨k,hk⟩ := a.property
      rw [← hk]
      exact ((Commute.refl f).zpow_zpow j k).eq
    have eq := holCentraliserEvaluationInjective (zpowers f) x trans
      (a₁ := ⟨l.val,incl l⟩) (a₂ := ⟨r.val,incl r⟩) e
    exact Subtype.ext (congrArg (fun z : centralizer (zpowers f : Set (Equiv.Perm X)) => z.val) eq)

private abbrev holExercise12Perm4 := Equiv.Perm (Fin 4)

private def holExercise12DoubleTranspositions : Finset holExercise12Perm4 :=
  {1, Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.swap 0 2 * Equiv.swap 1 3,
    Equiv.swap 0 3 * Equiv.swap 1 2}

/-- A regular four-group has only fixed-point-free involutions besides the identity. -/
theorem holExercise12KleinDoubleTranspositions (T : Subgroup holExercise12Perm4)
    (regular : Function.Bijective (fun t : T => t.val 0))
    (iso : AutomorphismsV4 ≃* T) :
    (T : Set holExercise12Perm4) = (holExercise12DoubleTranspositions : Set holExercise12Perm4) := by
  have incl : (T : Set holExercise12Perm4) ⊆ (holExercise12DoubleTranspositions : Set holExercise12Perm4) := by
    intro q hq
    by_cases one : q=1
    · subst q
      decide
    have fixedNone (i : Fin 4) : q i≠i := by
      intro fixed
      have inj := (holRegularAtEveryPoint T 0 regular i).injective
      exact one (congrArg Subtype.val (inj (show (⟨q,hq⟩ : T).val i = (1 : T).val i from fixed)))
    obtain ⟨a, ha⟩ := iso.surjective ⟨q,hq⟩
    have aa : a^2=1 := (by decide : ∀ a : AutomorphismsV4, a^2=1) a
    have qq : (⟨q,hq⟩ : T)^2=1 := by rw [← ha, ← map_pow, aa, map_one]
    have qSq : q^2=1 := congrArg (fun z : T => z.val) qq
    exact (by decide : ∀ q : holExercise12Perm4, q^2=1 →
      (∀ i : Fin 4, q i ≠ i) → q ∈ holExercise12DoubleTranspositions) q qSq fixedNone
  have card : Nat.card T=4 := (Nat.card_congr iso.toEquiv).symm.trans IsKleinFour.card_four
  apply Set.Finite.eq_of_subset_of_card_le (Set.toFinite _) incl
  change Nat.card ↥holExercise12DoubleTranspositions ≤ Nat.card T
  rw [Nat.card_eq_finsetCard,card]
  decide

end Exercise12Descriptions

end

section

open Subgroup
open Arche.Lessons.Products.SemidirectProducts

section InvolutionTwist

abbrev HolExercise19C2 := Multiplicative (ZMod 2)
def holExercise19Odd : HolExercise19C2 := Multiplicative.ofAdd 1

theorem holExercise19C2Cases : ∀ i : HolExercise19C2, i=1 ∨ i=holExercise19Odd := by decide
theorem holExercise19OddSq : holExercise19Odd*holExercise19Odd=1 := by decide

variable {G : Type*} [Group G] (χ : G →* HolExercise19C2) (z : center G)
variable (zsq : (z : G)^2=1) (zker : χ z=1)

def holExercise19CentralPowers : HolExercise19C2 →* center G :=
  semiNamedCyclicPowers 2 z (Subtype.ext zsq)

theorem holExercise19CentralPowersOdd :
    holExercise19CentralPowers z zsq holExercise19Odd=z := by
  change z^1=z
  rw [pow_one]

include zker in
theorem holExercise19CentralPowersKer (j : HolExercise19C2) :
    χ (holExercise19CentralPowers z zsq j)=1 := by
  rcases holExercise19C2Cases j with rfl|rfl
  · rw [map_one]
    exact χ.map_one
  · rw [holExercise19CentralPowersOdd,zker]

theorem holExercise19CentralPowersSquare (j : HolExercise19C2) :
    ((holExercise19CentralPowers z zsq j : center G) : G)^2=1 := by
  rcases holExercise19C2Cases j with rfl|rfl
  · rw [map_one,Subgroup.coe_one,one_pow]
  · rwa [holExercise19CentralPowersOdd]

def holExercise19TwistFun (x : G) : G :=
  x * (holExercise19CentralPowers z zsq (χ x) : G)

include zker in
theorem holExercise19TwistPreservesSign (x : G) :
    χ (holExercise19TwistFun χ z zsq x)=χ x := by
  rw [holExercise19TwistFun,map_mul,holExercise19CentralPowersKer χ z zsq zker,mul_one]

include zker in
theorem holExercise19Twice (x : G) :
    holExercise19TwistFun χ z zsq (holExercise19TwistFun χ z zsq x)=x := by
  unfold holExercise19TwistFun at ⊢
  change holExercise19TwistFun χ z zsq x *
    (holExercise19CentralPowers z zsq (χ (holExercise19TwistFun χ z zsq x)) : G)=x
  rw [holExercise19TwistPreservesSign χ z zsq zker]
  unfold holExercise19TwistFun
  rw [mul_assoc,← pow_two,holExercise19CentralPowersSquare z zsq,mul_one]

def holExercise19Twist : MulAut G where
  toEquiv := ⟨holExercise19TwistFun χ z zsq,holExercise19TwistFun χ z zsq,
    holExercise19Twice χ z zsq zker,holExercise19Twice χ z zsq zker⟩
  map_mul' x y := by
    change x*y*((holExercise19CentralPowers z zsq (χ (x*y)) : center G) : G) =
      (x*((holExercise19CentralPowers z zsq (χ x) : center G) : G))*
      (y*((holExercise19CentralPowers z zsq (χ y) : center G) : G))
    rw [map_mul χ,map_mul (holExercise19CentralPowers z zsq)]
    change x*y*((holExercise19CentralPowers z zsq (χ x) : G)*
      (holExercise19CentralPowers z zsq (χ y) : G))=_
    rw [mul_assoc x y,← mul_assoc y,mul_comm' y (holExercise19CentralPowers z zsq (χ x))]
    group
where
  mul_comm' (x : G) (y : center G) : x * (y : G)=(y : G)*x := Subgroup.mem_center_iff.mp y.property x

theorem holExercise19TwistSquare : holExercise19Twist χ z zsq zker ^ 2=1 := by
  apply DFunLike.ext
  intro x
  rw [pow_two]
  exact holExercise19Twice χ z zsq zker x

theorem holExercise19TwistOnSigns (x : G) :
    (χ x=1 → holExercise19Twist χ z zsq zker x=x) ∧
    (χ x=holExercise19Odd → holExercise19Twist χ z zsq zker x=x*(z : G)) := by
  change (χ x=1 → holExercise19TwistFun χ z zsq x=x) ∧
    (χ x=holExercise19Odd → holExercise19TwistFun χ z zsq x=x*(z : G))
  unfold holExercise19TwistFun
  exact ⟨fun h => by rw [h,map_one,Subgroup.coe_one,mul_one],
    fun h => by rw [h,holExercise19CentralPowersOdd]⟩

theorem holExercise19TwistCommuting (β : MulAut G) (sign : ∀ x : G, χ (β x)=χ x)
    (fixed : β z=z) : Commute β (holExercise19Twist χ z zsq zker) := by
  apply DFunLike.ext
  intro x
  have act := holExercise19TwistOnSigns χ z zsq zker x
  have actB := holExercise19TwistOnSigns χ z zsq zker (β x)
  change β (holExercise19Twist χ z zsq zker x)=holExercise19Twist χ z zsq zker (β x)
  rcases holExercise19C2Cases (χ x) with h|h
  · rw [act.1 h,actB.1 ((sign x).trans h)]
  · rw [act.2 h,actB.2 ((sign x).trans h),map_mul,fixed]

def holExercise19TwistAction : HolExercise19C2 →* MulAut G :=
  semiNamedCyclicPowers 2 (holExercise19Twist χ z zsq zker) (holExercise19TwistSquare χ z zsq zker)

theorem holExercise19TwistActionOdd :
    holExercise19TwistAction χ z zsq zker holExercise19Odd=holExercise19Twist χ z zsq zker := by
  change holExercise19Twist χ z zsq zker ^ 1=holExercise19Twist χ z zsq zker
  rw [pow_one]

theorem holExercise19TwistActionSign (j : HolExercise19C2) (x : G) :
    χ (holExercise19TwistAction χ z zsq zker j x)=χ x := by
  rcases holExercise19C2Cases j with rfl|rfl
  · rw [map_one]
    rfl
  · rw [holExercise19TwistActionOdd]
    exact holExercise19TwistPreservesSign χ z zsq zker x

def holExercise19RegularTwist : Subgroup (HolomorphGroup G) where
  carrier := {u | u.right=holExercise19TwistAction χ z zsq zker (χ u.left)}
  one_mem' := by change 1=holExercise19TwistAction χ z zsq zker (χ 1); rw [map_one,map_one]
  mul_mem' {u v} hu hv := by
    change u.right=holExercise19TwistAction χ z zsq zker (χ u.left) at hu
    change v.right=holExercise19TwistAction χ z zsq zker (χ v.left) at hv
    change u.right*v.right=holExercise19TwistAction χ z zsq zker (χ (u.left*u.right v.left))
    rw [hu,hv,map_mul χ,holExercise19TwistActionSign χ z zsq zker,map_mul]
  inv_mem' {u} hu := by
    change u.right=holExercise19TwistAction χ z zsq zker (χ u.left) at hu
    change u.right⁻¹=holExercise19TwistAction χ z zsq zker (χ (u.right⁻¹ u.left⁻¹))
    rw [hu,← map_inv (holExercise19TwistAction χ z zsq zker),holExercise19TwistActionSign χ z zsq zker,map_inv χ,map_inv]

def holExercise19Graph (x : G) : holExercise19RegularTwist χ z zsq zker :=
  ⟨⟨x,holExercise19TwistAction χ z zsq zker (χ x)⟩,rfl⟩

def holExercise19GraphCoordinates : holExercise19RegularTwist χ z zsq zker ≃ G where
  toFun x := x.val.left
  invFun := holExercise19Graph χ z zsq zker
  left_inv x := Subtype.ext (SemidirectProduct.ext rfl x.property.symm)
  right_inv _ := rfl

theorem holExercise19RegularEvaluation :
    Function.Bijective (fun x : holExercise19RegularTwist χ z zsq zker => holAffineRepresentation G x 1) := by
  convert (holExercise19GraphCoordinates χ z zsq zker).bijective using 1
  funext x
  exact holAffineAtIdentity G x

theorem holExercise19GraphMultiplication (x y : G) :
    holExercise19Graph χ z zsq zker x * holExercise19Graph χ z zsq zker y =
      holExercise19Graph χ z zsq zker (x * holExercise19TwistAction χ z zsq zker (χ x) y) := by
  apply (holExercise19GraphCoordinates χ z zsq zker).injective
  rfl

theorem holExercise19RegularTwistNormal (sign : ∀ (β : MulAut G) (x : G), χ (β x)=χ x)
    (fixed : ∀ β : MulAut G, β z=z) : (holExercise19RegularTwist χ z zsq zker).Normal := by
  let eval : HolomorphGroup G →* HolExercise19C2 :=
    { toFun := fun g => χ g.left
      map_one' := χ.map_one
      map_mul' := fun g h => by change χ (g.left*g.right h.left)=χ g.left*χ h.left; rw [map_mul χ,sign] }
  have central (j : HolExercise19C2) (β : MulAut G) :
      Commute β (holExercise19TwistAction χ z zsq zker j) := by
    rcases holExercise19C2Cases j with rfl|rfl
    · rw [map_one]
      exact Commute.one_right β
    · rw [holExercise19TwistActionOdd]
      exact holExercise19TwistCommuting χ z zsq zker β (sign β) (fixed β)
  constructor
  intro x hx g
  let power := holExercise19TwistAction χ z zsq zker
  change x.right=power (eval x) at hx
  change (g*x*g⁻¹).right=power (eval (g*x*g⁻¹))
  change g.right*x.right*g.right⁻¹=power (eval (g*x*g⁻¹))
  have ee : eval (g*x*g⁻¹)=eval x := by
    rw [map_mul,map_mul,map_inv,mul_comm (eval g),mul_inv_cancel_right]
  rw [ee,hx,(central (eval x) g.right).eq,mul_inv_cancel_right]

end InvolutionTwist

end

section

open Subgroup
open DihedralGroup QuaternionGroup

section DihedralAndDicyclicTwists

private theorem holExercise19SignPreservedByGenerator {G : Type*} [Group G]
    (χ : G →* HolExercise19C2) (c : G) (gen : χ.ker=zpowers c)
    (k : ℕ) (outside : ∀ x : G, χ x≠1 → orderOf x=k) (different : orderOf c≠k) :
    ∀ (β : MulAut G) (x : G), χ (β x)=χ x := by
  have preserve (β : MulAut G) (x : G) (hx : χ x=1) : χ (β x)=1 := by
    have hc : χ (β c)=1 := by
      by_contra neq
      exact different ((β.orderOf_eq c).symm.trans (outside _ neq))
    have mem : x∈zpowers c := gen ▸ (show x∈χ.ker from hx)
    obtain ⟨i,rfl⟩ := mem_zpowers_iff.mp mem
    rw [map_zpow,map_zpow,hc,one_zpow]
  intro β x
  rcases holExercise19C2Cases (χ x) with hx|hx
  · exact (preserve β x hx).trans hx.symm
  · rcases holExercise19C2Cases (χ (β x)) with hf|hf
    · have h := preserve β.symm (β x) hf
      rw [β.symm_apply_apply,hx] at h
      exact ((by decide : holExercise19Odd≠1) h).elim
    · exact hf.trans hx.symm

private theorem holExercise19TwoHalves (m : ℕ) : (m : ZMod (2*m))+(m : ZMod (2*m))=0 := by
  rw [← Nat.cast_add,← two_mul,ZMod.natCast_self]

private theorem holExercise19NegHalf (m : ℕ) : -(m : ZMod (2*m))=(m : ZMod (2*m)) :=
  (eq_neg_of_add_eq_zero_left (holExercise19TwoHalves m)).symm

private theorem holExercise19HalfNonzero (m : ℕ) (pos : 0 < m) : (m : ZMod (2*m))≠0 := by
  intro h
  have e := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt (by omega),ZMod.val_zero] at e
  omega

private theorem holExercise19CoordinateInvolution (m : ℕ) (pos : 0 < m) (x : ZMod (2*m))
    (ne : x≠0) (sum : x+x=0) : x=m := by
  let : NeZero (2*m) := ⟨by omega⟩
  have neg : -x=x := (eq_neg_of_add_eq_zero_left sum).symm
  have h := ((ZMod.neg_eq_self_iff x).mp neg).resolve_left ne
  have xv : x.val=m := by omega
  rw [← ZMod.natCast_zmod_val x,xv]

def holExercise19DihedralSign (m : ℕ) : DihedralGroup (2*m) →* HolExercise19C2 where
  toFun g := match g with | r _ => 1 | sr _ => holExercise19Odd
  map_one' := rfl
  map_mul' := by
    intro g h
    cases g <;> cases h <;> first | rfl | exact holExercise19OddSq.symm

def holExercise19DicyclicSign (m : ℕ) : QuaternionGroup m →* HolExercise19C2 where
  toFun g := match g with | a _ => 1 | xa _ => holExercise19Odd
  map_one' := rfl
  map_mul' := by
    intro g h
    cases g <;> cases h <;> first | rfl | exact holExercise19OddSq.symm

def holExercise19DihedralHalf (m : ℕ) : center (DihedralGroup (2*m)) :=
  ⟨r m,Subgroup.mem_center_iff.mpr (fun x => by
    cases x with
    | r i => simp only [r_mul_r,add_comm]
    | sr i =>
      simp only [sr_mul_r,r_mul_sr,sub_eq_add_neg,holExercise19NegHalf])⟩

def holExercise19DicyclicHalf (m : ℕ) : center (QuaternionGroup m) :=
  ⟨a m,Subgroup.mem_center_iff.mpr (fun x => by
    cases x with
    | a i => simp only [a_mul_a,add_comm]
    | xa i =>
      simp only [xa_mul_a,a_mul_xa,sub_eq_add_neg,holExercise19NegHalf])⟩

theorem holExercise19DihedralHalfSq (m : ℕ) : ((holExercise19DihedralHalf m).val)^2=1 := by
  change (r (m : ZMod (2*m)))^2=r 0
  rw [pow_two,r_mul_r,holExercise19TwoHalves]

theorem holExercise19DicyclicHalfSq (m : ℕ) : ((holExercise19DicyclicHalf m).val)^2=1 := by
  change (a (m : ZMod (2*m)))^2=a 0
  rw [pow_two,a_mul_a,holExercise19TwoHalves]

private def holExercise19DicyclicBase (m : ℕ) : Multiplicative (ZMod (2*m)) →* QuaternionGroup m where
  toFun x := a x.toAdd
  map_one' := rfl
  map_mul' i j := (a_mul_a i.toAdd j.toAdd).symm

theorem holExercise19DihedralCyclicKernel (m : ℕ) :
    (holExercise19DihedralSign m).ker=zpowers (r (1 : ZMod (2*m))) := by
  ext x
  cases x with
  | r i =>
    obtain ⟨k,rfl⟩ := ZMod.intCast_surjective i
    exact ⟨fun _ => ⟨k,r_one_zpow k⟩,fun _ => rfl⟩
  | sr i =>
    refine ⟨fun h => ((by decide : holExercise19Odd≠1) h).elim,?_⟩
    rintro ⟨k,e⟩
    change (r (1 : ZMod (2*m)))^k=sr i at e
    rw [r_one_zpow] at e
    cases e

theorem holExercise19DicyclicCyclicKernel (m : ℕ) :
    (holExercise19DicyclicSign m).ker=zpowers (a (1 : ZMod (2*m))) := by
  have powers (k : ℤ) : (a (1 : ZMod (2*m)))^k=a (k : ZMod (2*m)) := by
    change (holExercise19DicyclicBase m (Multiplicative.ofAdd 1))^k=
      holExercise19DicyclicBase m (Multiplicative.ofAdd (k : ZMod (2*m)))
    rw [← map_zpow]
    apply congrArg (holExercise19DicyclicBase m)
    apply Multiplicative.toAdd.injective
    simp [toAdd_zpow,zsmul_eq_mul]
  ext x
  cases x with
  | a i =>
    obtain ⟨k,rfl⟩ := ZMod.intCast_surjective i
    exact ⟨fun _ => ⟨k,powers k⟩,fun _ => rfl⟩
  | xa i =>
    refine ⟨fun h => ((by decide : holExercise19Odd≠1) h).elim,?_⟩
    rintro ⟨k,e⟩
    change (a (1 : ZMod (2*m)))^k=xa i at e
    rw [powers] at e
    cases e

theorem holExercise19DihedralAutomorphismsPreserveSign (m : ℕ) (minimum : 2 ≤ m) :
    ∀ (β : MulAut (DihedralGroup (2*m))) x,
      holExercise19DihedralSign m (β x)=holExercise19DihedralSign m x := by
  refine holExercise19SignPreservedByGenerator (holExercise19DihedralSign m) (r 1)
    (holExercise19DihedralCyclicKernel m) 2 ?_ ?_
  · intro x outside
    cases x with
    | r i => exact (outside rfl).elim
    | sr i => exact orderOf_sr _
  · rw [orderOf_r_one]
    omega

theorem holExercise19DicyclicAutomorphismsPreserveSign (m : ℕ) (minimum : 3 ≤ m) :
    ∀ (β : MulAut (QuaternionGroup m)) x,
      holExercise19DicyclicSign m (β x)=holExercise19DicyclicSign m x := by
  let : NeZero m := ⟨by omega⟩
  refine holExercise19SignPreservedByGenerator (holExercise19DicyclicSign m) (a 1)
    (holExercise19DicyclicCyclicKernel m) 4 ?_ ?_
  · intro x outside
    cases x with
    | a i => exact (outside rfl).elim
    | xa i => exact orderOf_xa _
  · rw [orderOf_a_one]
    omega

theorem holExercise19DihedralAutomorphismsFixHalf (m : ℕ) (minimum : 2 ≤ m)
    (β : MulAut (DihedralGroup (2*m))) :
    β (holExercise19DihedralHalf m).val=(holExercise19DihedralHalf m).val := by
  have sign : holExercise19DihedralSign m (β (r m))=1 :=
    (holExercise19DihedralAutomorphismsPreserveSign m minimum β _).trans rfl
  have sq : (β (r m))^2=1 := by rw [← map_pow,show (r (m : ZMod (2*m)))^2=1 from holExercise19DihedralHalfSq m,map_one]
  have ne : β (r m)≠1 := fun e => holExercise19HalfNonzero m (by omega)
    (r.inj (β.injective (e.trans (map_one β).symm)))
  change β (r (m : ZMod (2*m)))=r m
  revert sign sq ne
  cases β (r (m : ZMod (2*m))) with
  | sr i =>
    intro sign _ _
    exact ((by decide : holExercise19Odd≠1) sign).elim
  | r i =>
    intro _ sq ne
    apply congrArg r
    rw [pow_two,r_mul_r] at sq
    exact holExercise19CoordinateInvolution m (by omega) i (fun e => ne (congrArg r e)) (r.inj sq)

theorem holExercise19DicyclicAutomorphismsFixHalf (m : ℕ) (minimum : 3 ≤ m)
    (β : MulAut (QuaternionGroup m)) :
    β (holExercise19DicyclicHalf m).val=(holExercise19DicyclicHalf m).val := by
  have sign : holExercise19DicyclicSign m (β (a m))=1 :=
    (holExercise19DicyclicAutomorphismsPreserveSign m minimum β _).trans rfl
  have sq : (β (a m))^2=1 := by rw [← map_pow,show (a (m : ZMod (2*m)))^2=1 from holExercise19DicyclicHalfSq m,map_one]
  have ne : β (a m)≠1 := fun e => holExercise19HalfNonzero m (by omega)
    (a.inj (β.injective (e.trans (map_one β).symm)))
  change β (a (m : ZMod (2*m)))=a m
  revert sign sq ne
  cases β (a (m : ZMod (2*m))) with
  | xa i =>
    intro sign _ _
    exact ((by decide : holExercise19Odd≠1) sign).elim
  | a i =>
    intro _ sq ne
    apply congrArg a
    rw [pow_two,a_mul_a] at sq
    exact holExercise19CoordinateInvolution m (by omega) i (fun e => ne (congrArg a e)) (a.inj sq)

theorem holExercise19DihedralHalfSign (m : ℕ) :
    holExercise19DihedralSign m (holExercise19DihedralHalf m).val=1 := rfl

theorem holExercise19DicyclicHalfSign (m : ℕ) :
    holExercise19DicyclicSign m (holExercise19DicyclicHalf m).val=1 := rfl

abbrev holExercise19DihedralRegular (m : ℕ) :=
  holExercise19RegularTwist (holExercise19DihedralSign m) (holExercise19DihedralHalf m)
    (holExercise19DihedralHalfSq m) (holExercise19DihedralHalfSign m)

abbrev holExercise19DicyclicRegular (m : ℕ) :=
  holExercise19RegularTwist (holExercise19DicyclicSign m) (holExercise19DicyclicHalf m)
    (holExercise19DicyclicHalfSq m) (holExercise19DicyclicHalfSign m)

theorem holExercise19DihedralRegularNormal (m : ℕ) (minimum : 2 ≤ m) :
    (holExercise19DihedralRegular m).Normal :=
  holExercise19RegularTwistNormal _ _ _ _ (holExercise19DihedralAutomorphismsPreserveSign m minimum)
    (holExercise19DihedralAutomorphismsFixHalf m minimum)

theorem holExercise19DicyclicRegularNormal (m : ℕ) (minimum : 3 ≤ m) :
    (holExercise19DicyclicRegular m).Normal :=
  holExercise19RegularTwistNormal _ _ _ _ (holExercise19DicyclicAutomorphismsPreserveSign m minimum)
    (holExercise19DicyclicAutomorphismsFixHalf m minimum)

end DihedralAndDicyclicTwists

end

section

open Subgroup
open DihedralGroup QuaternionGroup

section InterchangingTheTwoFamilies

private abbrev holExercise19GraphD (m : ℕ) :=
  holExercise19Graph (holExercise19DihedralSign m) (holExercise19DihedralHalf m)
    (holExercise19DihedralHalfSq m) (holExercise19DihedralHalfSign m)

private abbrev holExercise19GraphQ (m : ℕ) :=
  holExercise19Graph (holExercise19DicyclicSign m) (holExercise19DicyclicHalf m)
    (holExercise19DicyclicHalfSq m) (holExercise19DicyclicHalfSign m)

private theorem holExercise19DGraphRotMul (m : ℕ) (i : ZMod (2*m)) (g : DihedralGroup (2*m)) :
    holExercise19GraphD m (r i)*holExercise19GraphD m g=holExercise19GraphD m (r i*g) := by
  rw [holExercise19GraphMultiplication]
  change holExercise19GraphD m (r i*((holExercise19TwistAction _ _ _ _ 1) g))=_
  rw [map_one]
  rfl

private theorem holExercise19QGraphRotMul (m : ℕ) (i : ZMod (2*m)) (g : QuaternionGroup m) :
    holExercise19GraphQ m (a i)*holExercise19GraphQ m g=holExercise19GraphQ m (a i*g) := by
  rw [holExercise19GraphMultiplication]
  change holExercise19GraphQ m (a i*((holExercise19TwistAction _ _ _ _ 1) g))=_
  rw [map_one]
  rfl

private theorem holExercise19DGraphReflectMul (m : ℕ) (i : ZMod (2*m)) (g : DihedralGroup (2*m)) :
    holExercise19GraphD m (sr i)*holExercise19GraphD m g=holExercise19GraphD m
      (sr i*(holExercise19Twist (holExercise19DihedralSign m) (holExercise19DihedralHalf m)
        (holExercise19DihedralHalfSq m) (holExercise19DihedralHalfSign m) g)) := by
  rw [holExercise19GraphMultiplication]
  change holExercise19GraphD m (sr i*(holExercise19TwistAction _ _ _ _ holExercise19Odd g))=_
  rw [holExercise19TwistActionOdd]

private theorem holExercise19QGraphReflectMul (m : ℕ) (i : ZMod (2*m)) (g : QuaternionGroup m) :
    holExercise19GraphQ m (xa i)*holExercise19GraphQ m g=holExercise19GraphQ m
      (xa i*(holExercise19Twist (holExercise19DicyclicSign m) (holExercise19DicyclicHalf m)
        (holExercise19DicyclicHalfSq m) (holExercise19DicyclicHalfSign m) g)) := by
  rw [holExercise19GraphMultiplication]
  change holExercise19GraphQ m (xa i*(holExercise19TwistAction _ _ _ _ holExercise19Odd g))=_
  rw [holExercise19TwistActionOdd]

/-- The left coordinate is the image of the identity under the proposed regular permutation. -/
noncomputable def holExercise19DihedralTwistIso (m : ℕ) : QuaternionGroup m ≃* holExercise19DihedralRegular m := by
  let f : QuaternionGroup m →* holExercise19DihedralRegular m :=
    { toFun := fun g => match g with
        | a i => holExercise19GraphD m (r i)
        | xa i => holExercise19GraphD m (sr i)
      map_one' := rfl
      map_mul' := by
        intro g h
        cases g with
        | a i =>
          cases h with
          | a j => exact (holExercise19DGraphRotMul m i (r j)).symm
          | xa j => exact (holExercise19DGraphRotMul m i (sr j)).symm
        | xa i =>
          cases h with
          | a j =>
            change holExercise19GraphD m (sr (i+j))=holExercise19GraphD m (sr i)*holExercise19GraphD m (r j)
            rw [holExercise19DGraphReflectMul]
            rw [(holExercise19TwistOnSigns (holExercise19DihedralSign m) _ _ _ (r j)).1 rfl,sr_mul_r]
          | xa j =>
            change holExercise19GraphD m (r ((m : ZMod (2*m))+j-i))=
              holExercise19GraphD m (sr i)*holExercise19GraphD m (sr j)
            rw [holExercise19DGraphReflectMul,(holExercise19TwistOnSigns (holExercise19DihedralSign m) _ _ _ (sr j)).2 rfl]
            change holExercise19GraphD m (r ((m : ZMod (2*m))+j-i))=holExercise19GraphD m (sr i*(sr j*r m))
            rw [sr_mul_r,sr_mul_sr,add_comm j] }
  have bij : Function.Bijective f := by
    let e : QuaternionGroup m ≃ DihedralGroup (2*m) :=
      ⟨fun g => match g with | a i => r i | xa i => sr i,
        fun g => match g with | r i => a i | sr i => xa i,
        fun g => by cases g <;> rfl,fun g => by cases g <;> rfl⟩
    let E := e.trans (holExercise19GraphCoordinates
      (holExercise19DihedralSign m) (holExercise19DihedralHalf m) (holExercise19DihedralHalfSq m) (holExercise19DihedralHalfSign m)).symm
    have same : (f : QuaternionGroup m → holExercise19DihedralRegular m)=E := by
      funext g
      cases g <;> rfl
    rw [same]
    exact E.bijective
  exact MulEquiv.ofBijective f bij

noncomputable def holExercise19DicyclicTwistIso (m : ℕ) : DihedralGroup (2*m) ≃* holExercise19DicyclicRegular m := by
  let f : DihedralGroup (2*m) →* holExercise19DicyclicRegular m :=
    { toFun := fun g => match g with
        | r i => holExercise19GraphQ m (a i)
        | sr i => holExercise19GraphQ m (xa i)
      map_one' := rfl
      map_mul' := by
        intro g h
        cases g with
        | r i =>
          cases h with
          | r j => exact (holExercise19QGraphRotMul m i (a j)).symm
          | sr j => exact (holExercise19QGraphRotMul m i (xa j)).symm
        | sr i =>
          cases h with
          | r j =>
            change holExercise19GraphQ m (xa (i+j))=holExercise19GraphQ m (xa i)*holExercise19GraphQ m (a j)
            rw [holExercise19QGraphReflectMul]
            rw [(holExercise19TwistOnSigns (holExercise19DicyclicSign m) _ _ _ (a j)).1 rfl,xa_mul_a]
          | sr j =>
            change holExercise19GraphQ m (a (j-i))=holExercise19GraphQ m (xa i)*holExercise19GraphQ m (xa j)
            rw [holExercise19QGraphReflectMul,(holExercise19TwistOnSigns (holExercise19DicyclicSign m) _ _ _ (xa j)).2 rfl]
            change holExercise19GraphQ m (a (j-i))=holExercise19GraphQ m (xa i*(xa j*a m))
            rw [xa_mul_a,xa_mul_xa]
            have eq : (m : ZMod (2*m))+(j+(m : ZMod (2*m)))=j := by
              rw [add_left_comm,holExercise19TwoHalves,add_zero]
            rw [eq] }
  have bij : Function.Bijective f := by
    let e : DihedralGroup (2*m) ≃ QuaternionGroup m :=
      ⟨fun g => match g with | r i => a i | sr i => xa i,
        fun g => match g with | a i => r i | xa i => sr i,
        fun g => by cases g <;> rfl,fun g => by cases g <;> rfl⟩
    let E := e.trans (holExercise19GraphCoordinates
      (holExercise19DicyclicSign m) (holExercise19DicyclicHalf m) (holExercise19DicyclicHalfSq m) (holExercise19DicyclicHalfSign m)).symm
    have same : (f : DihedralGroup (2*m) → holExercise19DicyclicRegular m)=E := by
      funext g
      cases g <;> rfl
    rw [same]
    exact E.bijective
  exact MulEquiv.ofBijective f bij

theorem holExercise19DihedralTwistGeneratorData (m : ℕ) (minimum : 2 ≤ m) :
    let A := holExercise19GraphD m (r 1)
    let B := holExercise19GraphD m (sr 0)
    orderOf A=2*m ∧ orderOf B=4 ∧ B^2=A^m ∧ B*A*B⁻¹=A⁻¹ := by
  let : NeZero m := ⟨by omega⟩
  let A := holExercise19GraphD m (r 1)
  let B := holExercise19GraphD m (sr 0)
  let e := holExercise19DihedralTwistIso m
  have ea : e (a 1)=A := rfl
  have eb : e (xa 0)=B := rfl
  change orderOf A=2*m ∧ orderOf B=4 ∧ B^2=A^m ∧ B*A*B⁻¹=A⁻¹
  have square : (xa (0 : ZMod (2*m)))^2=(a 1)^m := by rw [xa_sq,a_one_pow]
  have invert : (xa (0 : ZMod (2*m)))*a 1*(xa 0)⁻¹=(a 1)⁻¹ := by
    have invB : (xa (0 : ZMod (2*m)))⁻¹=xa m := by
      apply inv_eq_of_mul_eq_one_left
      rw [xa_mul_xa,add_zero,sub_self]
      rfl
    have invA : (a (1 : ZMod (2*m)))⁻¹=a (-1) := by
      apply inv_eq_of_mul_eq_one_left
      rw [a_mul_a,neg_add_cancel]
      rfl
    rw [invA,invB,xa_mul_a,zero_add,xa_mul_xa,holExercise19TwoHalves,zero_sub]
  rw [← ea,← eb]
  exact ⟨(e.orderOf_eq _).trans orderOf_a_one,(e.orderOf_eq _).trans (orderOf_xa _),
    by simpa only [map_pow] using congrArg e square,
    by simpa only [map_mul,map_inv] using congrArg e invert⟩

theorem holExercise19DicyclicTwistGeneratorData (m : ℕ) :
    let A := holExercise19GraphQ m (a 1)
    let B := holExercise19GraphQ m (xa 0)
    orderOf A=2*m ∧ orderOf B=2 ∧ B^2=1 ∧ B*A*B⁻¹=A⁻¹ := by
  let A := holExercise19GraphQ m (a 1)
  let B := holExercise19GraphQ m (xa 0)
  let e := holExercise19DicyclicTwistIso m
  have ea : e (r 1)=A := rfl
  have eb : e (sr 0)=B := rfl
  change orderOf A=2*m ∧ orderOf B=2 ∧ B^2=1 ∧ B*A*B⁻¹=A⁻¹
  have square : (sr (0 : ZMod (2*m)))^2=1 := by rw [pow_two,sr_mul_sr,sub_self]; rfl
  have invert : (sr (0 : ZMod (2*m)))*r 1*(sr 0)⁻¹=(r 1)⁻¹ := by
    rw [inv_sr,inv_r,sr_mul_r,zero_add,sr_mul_sr,zero_sub]
  rw [← ea,← eb]
  exact ⟨(e.orderOf_eq _).trans orderOf_r_one,(e.orderOf_eq _).trans (orderOf_sr _),
    by simpa only [map_pow,map_one] using congrArg e square,
    by simpa only [map_mul,map_inv] using congrArg e invert⟩

end InterchangingTheTwoFamilies

end

section

open Subgroup

section MutualHolomorphEmbeddings

private def holExercise19Transport {A B : Type*} [Group A] [Group B] (e : A ≃* B) :
    HolomorphGroup A ≃* HolomorphGroup B :=
  SemidirectProduct.congr e (MulAut.congr e) (fun u => by
    apply DFunLike.ext
    intro x
    change e (u x)=e (u (e.symm (e x)))
    rw [e.symm_apply_apply])

private theorem holExercise19ImageNormalizerContainment {G : Type*} [Group G]
    (T : Subgroup (HolomorphGroup G)) [T.Normal] :
    (holAffineRepresentation G).range ≤ normalizer (T.map (holAffineRepresentation G) : Set (Equiv.Perm G)) := by
  rw [Subgroup.le_normalizer_iff]
  rintro _ ⟨g,rfl⟩ _ ⟨t,mt,rfl⟩
  refine ⟨g*t*g⁻¹,(inferInstance : T.Normal).conj_mem t mt g,?_⟩
  rw [map_mul,map_mul,map_inv]

noncomputable def holExercise19EmbeddingIntoTwist {G : Type*} [Group G]
    (T : Subgroup (HolomorphGroup G)) [T.Normal]
    (regular : Function.Bijective (fun t : T => holAffineRepresentation G t 1)) :
    HolomorphGroup G →* HolomorphGroup T := by
  let f := holAffineRepresentation G
  let U := T.map f
  let e : T ≃* U := T.equivMapOfInjective f (holAffineRepresentationInjective G)
  have actual : Function.Bijective (fun u : U => u.val 1) := by
    have eq (u : U) : u.val 1=f (e.symm u).val 1 := by
      have h := congrArg Subtype.val (e.apply_symm_apply u)
      exact congrArg (fun w : Equiv.Perm G => w 1) h.symm
    exact (show (fun u : U => u.val 1)=(fun t : T => f t 1) ∘ e.symm from funext eq) ▸
      regular.comp e.symm.bijective
  let includeNormalizer : HolomorphGroup G →* normalizer (U : Set (Equiv.Perm G)) :=
    { toFun := fun g => ⟨f g,holExercise19ImageNormalizerContainment T ⟨g,rfl⟩⟩
      map_one' := Subtype.ext (map_one f)
      map_mul' := fun g h => Subtype.ext (map_mul f g h) }
  exact (holExercise19Transport e.symm).toMonoidHom.comp
    ((holRegularNormalizerIso U 1 actual).toMonoidHom.comp includeNormalizer)

theorem holExercise19EmbeddingIntoTwistInjective {G : Type*} [Group G]
    (T : Subgroup (HolomorphGroup G)) [T.Normal]
    (regular : Function.Bijective (fun t : T => holAffineRepresentation G t 1)) :
    Function.Injective (holExercise19EmbeddingIntoTwist T regular) := by
  intro g h eq
  unfold holExercise19EmbeddingIntoTwist at eq
  dsimp only [MonoidHom.comp_apply] at eq
  have e := (MulEquiv.injective _ ((MulEquiv.injective _) eq))
  exact holAffineRepresentationInjective G (congrArg Subtype.val e)

noncomputable def holExercise19DihedralIntoDicyclic (m : ℕ) (large : 2 ≤ m) :
    HolomorphGroup (DihedralGroup (2*m)) →* HolomorphGroup (QuaternionGroup m) := by
  let : (holExercise19DihedralRegular m).Normal := holExercise19DihedralRegularNormal m large
  exact (holExercise19Transport (holExercise19DihedralTwistIso m).symm).toMonoidHom.comp
    (holExercise19EmbeddingIntoTwist (holExercise19DihedralRegular m) (holExercise19RegularEvaluation _ _ _ _))

theorem holExercise19DihedralIntoDicyclicInjective (m : ℕ) (large : 2 ≤ m) :
    Function.Injective (holExercise19DihedralIntoDicyclic m large) := by
  let : (holExercise19DihedralRegular m).Normal := holExercise19DihedralRegularNormal m large
  unfold holExercise19DihedralIntoDicyclic
  exact (holExercise19Transport (holExercise19DihedralTwistIso m).symm).injective.comp
    (holExercise19EmbeddingIntoTwistInjective _ _)

noncomputable def holExercise19DicyclicIntoDihedral (m : ℕ) (large : 3 ≤ m) :
    HolomorphGroup (QuaternionGroup m) →* HolomorphGroup (DihedralGroup (2*m)) := by
  let : (holExercise19DicyclicRegular m).Normal := holExercise19DicyclicRegularNormal m large
  exact (holExercise19Transport (holExercise19DicyclicTwistIso m).symm).toMonoidHom.comp
    (holExercise19EmbeddingIntoTwist (holExercise19DicyclicRegular m) (holExercise19RegularEvaluation _ _ _ _))

theorem holExercise19DicyclicIntoDihedralInjective (m : ℕ) (large : 3 ≤ m) :
    Function.Injective (holExercise19DicyclicIntoDihedral m large) := by
  let : (holExercise19DicyclicRegular m).Normal := holExercise19DicyclicRegularNormal m large
  unfold holExercise19DicyclicIntoDihedral
  exact (holExercise19Transport (holExercise19DicyclicTwistIso m).symm).injective.comp
    (holExercise19EmbeddingIntoTwistInjective _ _)

noncomputable def holExercise19SameHolomorph (m : ℕ) (large : 3 ≤ m) :
    HolomorphGroup (DihedralGroup (2*m)) ≃* HolomorphGroup (QuaternionGroup m) := by
  let : NeZero m := ⟨by omega⟩
  let : NeZero (2*m) := ⟨by omega⟩
  let : Finite (HolomorphGroup (DihedralGroup (2*m))) := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  let : Finite (HolomorphGroup (QuaternionGroup m)) := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  have first := holExercise19DihedralIntoDicyclicInjective m (by omega)
  have second := holExercise19DicyclicIntoDihedralInjective m large
  have equal := Nat.le_antisymm (Nat.card_le_card_of_injective _ first)
    (Nat.card_le_card_of_injective _ second)
  exact MulEquiv.ofBijective _ ((Nat.bijective_iff_injective_and_card _).mpr ⟨first,equal⟩)

end MutualHolomorphEmbeddings

end

section

open Arche.Lessons.Homomorphisms.Automorphisms

section Exercise19Difference

open QuaternionGroup

theorem holExercise19UniqueDicyclicInvolution (m : ℕ) (pos : 0 < m) (x : QuaternionGroup m) :
    orderOf x=2 ↔ x=a (m : ZMod (2*m)) := by
  let : NeZero m := ⟨by omega⟩
  let : NeZero (2*m) := ⟨by omega⟩
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  constructor
  · intro hx
    cases x with
    | xa j => rw [orderOf_xa] at hx; omega
    | a j =>
      have ⟨square,ne⟩ := orderOf_eq_prime_iff.mp hx
      rw [pow_two, a_mul_a] at square
      change a (j+j) = a 0 at square
      have zero : j+j=0 := a.inj square
      have nj : j≠0 := fun h => ne (by rw [h]; rfl)
      have neg : -j=j := (eq_neg_of_add_eq_zero_left zero).symm
      have ht := ((ZMod.neg_eq_self_iff j).mp neg).resolve_left nj
      have v : j.val=m := by omega
      exact congrArg a ((ZMod.natCast_zmod_val j).symm.trans (congrArg (fun k : ℕ => (k : ZMod (2*m))) v))
  · rintro rfl
    apply orderOf_eq_prime
    · exact holExercise19DicyclicHalfSq m
    · intro he
      change a (m : ZMod (2*m)) = a 0 at he
      have hv := congrArg ZMod.val (a.inj he)
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv
      omega

theorem holExercise19GroupsNonisomorphic (m : ℕ) (minimum : 2 ≤ m) :
    ¬Nonempty (DihedralGroup (2*m) ≃* QuaternionGroup m) := by
  rintro ⟨e⟩
  have a0 := (holExercise19UniqueDicyclicInvolution m (by omega) _).mp
    ((e.orderOf_eq _).trans (DihedralGroup.orderOf_sr 0))
  have a1 := (holExercise19UniqueDicyclicInvolution m (by omega) _).mp
    ((e.orderOf_eq _).trans (DihedralGroup.orderOf_sr 1))
  have he := DihedralGroup.sr.inj (e.injective (a0.trans a1.symm))
  let : NeZero (2*m) := ⟨by omega⟩
  have hv := congrArg ZMod.val he
  rw [ZMod.val_zero, ZMod.val_one'' (by omega)] at hv
  omega

theorem holExercise19SmallHolomorphOrders :
    Nat.card (HolomorphGroup (DihedralGroup 4))=64 ∧
    Nat.card (HolomorphGroup (QuaternionGroup 2))=192 ∧
    ¬ Nonempty (HolomorphGroup (DihedralGroup 4) ≃* HolomorphGroup (QuaternionGroup 2)) := by
  have dc : Nat.card (DihedralGroup 4)=8 := Nat.card_eq_fintype_card.trans (by decide)
  have qc : Nat.card (QuaternionGroup 2)=8 := Nat.card_eq_fintype_card.trans (by decide)
  have d : Nat.card (HolomorphGroup (DihedralGroup 4))=64 := by
    rw [holomorphCard, dc, dihedralAutomorphismOrder (n := 4) (by decide)]
    decide
  have q : Nat.card (HolomorphGroup (QuaternionGroup 2))=192 := by
    rw [holomorphCard, qc, automorphismsEx11QuaternionAutOrder]
  exact ⟨d,q,fun ⟨e⟩ => (by decide : (64 : ℕ) ≠ 192)
    (d.symm.trans ((Nat.card_congr e.toEquiv).trans q))⟩

end Exercise19Difference

end

section

section Exercise20

variable (G : Type*) [Group G]

abbrev holExercise20AutFactor : Subgroup (HolomorphGroup G) :=
  (SemidirectProduct.inr (φ := MonoidHom.id (MulAut G))).range

private theorem holExercise20MemAut (u : HolomorphGroup G) :
    u ∈ holExercise20AutFactor G ↔ u.left = 1 := by
  constructor
  · rintro ⟨a, rfl⟩
    rfl
  · intro h
    exact ⟨u.right, SemidirectProduct.ext h.symm rfl⟩

private theorem holExercise20PairFactor (u : HolomorphGroup G) :
    u = (⟨u.left, 1⟩ : HolomorphGroup G) * ⟨1, u.right⟩ := by
  apply SemidirectProduct.ext <;> simp

private theorem holExercise20ConjugateByTranslation (g : G) (a : MulAut G) :
    (⟨g, 1⟩ : HolomorphGroup G) * ⟨1,a⟩ * (⟨g, 1⟩ : HolomorphGroup G)⁻¹
      = ⟨g * a g⁻¹, a⟩ := by
  apply SemidirectProduct.ext <;>
    simp [SemidirectProduct.mul_left, SemidirectProduct.mul_right, SemidirectProduct.inv_left,
      SemidirectProduct.inv_right]

/-- Part (a) reduces normalizing the automorphism factor to a translation. -/
theorem holExercise20Normalizer (u : HolomorphGroup G) :
    u ∈ Subgroup.normalizer (holExercise20AutFactor G : Set (HolomorphGroup G)) ↔
      u.left ∈ holFixedByAllAutomorphisms G := by
  let A := holExercise20AutFactor G
  have ha : (⟨1, u.right⟩ : HolomorphGroup G) ∈ Subgroup.normalizer (A : Set (HolomorphGroup G)) :=
    A.le_normalizer ((holExercise20MemAut G _).mpr rfl)
  have reduce : u ∈ Subgroup.normalizer (A : Set (HolomorphGroup G)) ↔ (⟨u.left,1⟩ : HolomorphGroup G) ∈ Subgroup.normalizer (A : Set (HolomorphGroup G)) := by
    conv_lhs => rw [holExercise20PairFactor G u]
    exact Subgroup.mul_mem_cancel_right _ ha
  change u ∈ Subgroup.normalizer (A : Set (HolomorphGroup G)) ↔ _
  rw [reduce]
  constructor
  · intro hn a
    have hc := (Subgroup.mem_normalizer_iff.mp hn ⟨1,a⟩).mp
      ((holExercise20MemAut G _).mpr rfl)
    rw [holExercise20ConjugateByTranslation] at hc
    have h : u.left * a u.left⁻¹ = 1 := (holExercise20MemAut G _).mp hc
    rw [map_inv, mul_inv_eq_iff_eq_mul, one_mul] at h
    exact h.symm
  · intro hg
    have hc := (holCentreByFactors G (⟨u.left,1⟩ : HolomorphGroup G)).mpr ⟨hg,rfl⟩
    apply Subgroup.mem_normalizer_iff.mpr
    intro b
    have comm : b * (⟨u.left,1⟩ : HolomorphGroup G) = _ := Subgroup.mem_center_iff.mp hc b
    rw [← comm, mul_inv_cancel_right]

theorem holExercise20NormalizerProduct :
    Subgroup.normalizer (holExercise20AutFactor G : Set (HolomorphGroup G)) =
      Subgroup.center (HolomorphGroup G) ⊔ holExercise20AutFactor G ∧
    Subgroup.center (HolomorphGroup G) ⊓ holExercise20AutFactor G = ⊥ := by
  let A := holExercise20AutFactor G
  let Z := Subgroup.center (HolomorphGroup G)
  have center : Z ≤ Subgroup.normalizer (A : Set (HolomorphGroup G)) := by
    intro u hu
    exact (holExercise20Normalizer G u).mpr ((holCentreByFactors G u).mp hu).1
  constructor
  · apply le_antisymm ?_ (sup_le center A.le_normalizer)
    intro u hu
    have hl : (⟨u.left, 1⟩ : HolomorphGroup G) ∈ Z :=
      (holCentreByFactors G _).mpr ⟨(holExercise20Normalizer G u).mp hu, rfl⟩
    have hr : (⟨1, u.right⟩ : HolomorphGroup G) ∈ A :=
      (holExercise20MemAut G _).mpr rfl
    rw [holExercise20PairFactor G u]
    exact (Z ⊔ A).mul_mem ((show Z ≤ Z ⊔ A from le_sup_left) hl) ((show A ≤ Z ⊔ A from le_sup_right) hr)
  · apply le_antisymm ?_ bot_le
    intro u hu
    exact Subgroup.mem_bot.mpr (SemidirectProduct.ext
      ((holExercise20MemAut G u).mp hu.2) ((holCentreByFactors G u).mp hu.1).2)

open scoped Pointwise

/-- Within the normalizer, multiplication is the internal direct-product isomorphism. -/
noncomputable def holExercise20NormalizerDirectProduct :
    let N := Subgroup.normalizer (holExercise20AutFactor G : Set (HolomorphGroup G))
    (Subgroup.center (HolomorphGroup G)).subgroupOf N ×
      (holExercise20AutFactor G).subgroupOf N ≃* N := by
  let A := holExercise20AutFactor G
  let Z := Subgroup.center (HolomorphGroup G)
  let N := Subgroup.normalizer (A : Set (HolomorphGroup G))
  have zN : Z ≤ N := by
    intro x hx
    exact (holExercise20Normalizer G x).mpr ((holCentreByFactors G x).mp hx).1
  letI : (Z.subgroupOf N).Normal := inferInstance
  letI : (A.subgroupOf N).Normal :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer A.le_normalizer).mpr le_rfl
  have meet : Z.subgroupOf N ⊓ A.subgroupOf N = ⊥ := by
    apply le_antisymm ?_ bot_le
    intro x hx
    have h : x.val ∈ Z ⊓ A := ⟨hx.1,hx.2⟩
    rw [(holExercise20NormalizerProduct G).2, Subgroup.mem_bot] at h
    exact Subgroup.mem_bot.mpr (Subtype.ext h)
  have full : (Z.subgroupOf N : Set N) * (A.subgroupOf N : Set N) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro u
    have hz : (⟨u.val.left,1⟩ : HolomorphGroup G) ∈ Z :=
      (holCentreByFactors G _).mpr ⟨(holExercise20Normalizer G u.val).mp u.property,rfl⟩
    have ha : (⟨1,u.val.right⟩ : HolomorphGroup G) ∈ A :=
      (holExercise20MemAut G _).mpr rfl
    exact ⟨⟨_,zN hz⟩,hz,⟨_,A.le_normalizer ha⟩,ha,
      Subtype.ext (holExercise20PairFactor G u.val).symm⟩
  exact Arche.Lessons.Products.InternalDirectProduct.internalIsoByMultiplication
    (Z.subgroupOf N) (A.subgroupOf N) meet full

def holExercise20Stabilizer (x : G) : Subgroup (HolomorphGroup G) :=
  (holExercise20AutFactor G).map (MulAut.conj (⟨x,1⟩ : HolomorphGroup G)).toMonoidHom

theorem holExercise20StabilizerActs (x : G) (u : HolomorphGroup G) :
    u ∈ holExercise20Stabilizer G x ↔ holAffineRepresentation G u x = x := by
  rw [holExercise20Stabilizer, Subgroup.mem_map_equiv, holExercise20MemAut]
  rw [holAffineApply]
  have hleft : ((MulAut.conj (⟨x,1⟩ : HolomorphGroup G)).symm u).left =
      x⁻¹ * (u.left * u.right x) := by
    simp [MulAut.conj_symm_apply, SemidirectProduct.mul_left, SemidirectProduct.inv_left,
      SemidirectProduct.inv_right, mul_assoc]
  rw [hleft, inv_mul_eq_one, eq_comm]

theorem holExercise20StabilizerEquality (x y : G) :
    holExercise20Stabilizer G x = holExercise20Stabilizer G y ↔
      x⁻¹*y ∈ holFixedByAllAutomorphisms G := by
  let X : HolomorphGroup G := ⟨x,1⟩
  let Y : HolomorphGroup G := ⟨y,1⟩
  let A := holExercise20AutFactor G
  change A.map (MulAut.conj X).toMonoidHom = A.map (MulAut.conj Y).toMonoidHom ↔ _
  have hom : (MulAut.conj X⁻¹).toMonoidHom.comp (MulAut.conj Y).toMonoidHom =
      (MulAut.conj (X⁻¹*Y)).toMonoidHom := by
    apply MonoidHom.ext
    intro u
    simp [MulAut.conj_apply, mul_assoc]
  have cancel : (MulAut.conj X⁻¹).toMonoidHom.comp (MulAut.conj X).toMonoidHom =
      MonoidHom.id _ := by
    apply MonoidHom.ext
    intro u
    simp [MulAut.conj_apply, mul_assoc]
  have recog : A.map (MulAut.conj X).toMonoidHom = A.map (MulAut.conj Y).toMonoidHom ↔
      X⁻¹*Y ∈ Subgroup.normalizer (A : Set (HolomorphGroup G)) := by
    rw [Subgroup.mem_normalizer_iff_map_conj_eq]
    constructor
    · intro he
      have hh := congrArg (fun H : Subgroup (HolomorphGroup G) =>
        H.map (MulAut.conj X⁻¹).toMonoidHom) he
      rw [Subgroup.map_map, Subgroup.map_map, cancel, hom, Subgroup.map_id] at hh
      exact hh.symm
    · intro he
      change A.map (MulAut.conj (X⁻¹*Y)).toMonoidHom = A at he
      apply Subgroup.map_injective (f := (MulAut.conj X⁻¹).toMonoidHom) (MulAut.conj X⁻¹).injective
      rw [Subgroup.map_map, Subgroup.map_map, cancel, hom, Subgroup.map_id]
      exact he.symm
  rw [recog, holExercise20Normalizer]
  simp [X, Y, SemidirectProduct.inv_left, SemidirectProduct.inv_right,
    SemidirectProduct.mul_left]

open scoped Pointwise in
/-- The different stabilizers are indexed by the left cosets of the common fixed subgroup. -/
noncomputable def holExercise20StabilizerCosets :
    (G ⧸ holFixedByAllAutomorphisms G) ≃ Set.range (holExercise20Stabilizer G) :=
  Equiv.ofBijective
    (Quotient.lift (fun x : G => (⟨holExercise20Stabilizer G x, ⟨x, rfl⟩⟩ :
      Set.range (holExercise20Stabilizer G))) (fun x y h =>
        Subtype.ext ((holExercise20StabilizerEquality G x y).mpr (QuotientGroup.leftRel_apply.mp h))))
    ⟨by
      intro q r
      refine Quotient.inductionOn₂ q r fun x y h => ?_
      exact Quotient.sound (QuotientGroup.leftRel_apply.mpr
        ((holExercise20StabilizerEquality G x y).mp (congrArg Subtype.val h))),
      by rintro ⟨S, x, rfl⟩; exact ⟨QuotientGroup.mk x, rfl⟩⟩

theorem holExercise20StabilizerCount :
    Nat.card (Set.range (holExercise20Stabilizer G)) = (holFixedByAllAutomorphisms G).index :=
  (Nat.card_congr (holExercise20StabilizerCosets G)).symm

end Exercise20

end

section

section NamedD6RegularWitness

open Subgroup

abbrev HolNamedD6 := DihedralGroup 6
abbrev HolNamedD6RegularTwist := holExercise19DihedralRegular 3

abbrev holNamedD6DicyclicPermutations : Subgroup (Equiv.Perm HolNamedD6) :=
  HolNamedD6RegularTwist.map (holAffineRepresentation HolNamedD6)

noncomputable def holNamedD6DicyclicEquiv : HolNamedDic3 ≃* holNamedD6DicyclicPermutations :=
  (holExercise19DihedralTwistIso 3).trans
    (HolNamedD6RegularTwist.equivMapOfInjective _ (holAffineRepresentationInjective HolNamedD6))

private theorem holNamedD6RegularInPermutations :
    Function.Bijective (fun p : holNamedD6DicyclicPermutations => (p : Equiv.Perm HolNamedD6) 1) := by
  let e := HolNamedD6RegularTwist.equivMapOfInjective _ (holAffineRepresentationInjective HolNamedD6)
  have f : (fun p : holNamedD6DicyclicPermutations => (p : Equiv.Perm HolNamedD6) 1) =
      fun p => holAffineRepresentation HolNamedD6 (e.symm p).val 1 := by
    funext p
    have eval := congrArg (fun q : holNamedD6DicyclicPermutations => (q : Equiv.Perm HolNamedD6) 1)
      (e.apply_symm_apply p)
    exact eval.symm
  rw [f]
  exact (holExercise19RegularEvaluation _ _ _ _).comp e.symm.bijective

private theorem holNamedD6HolomorphInNormalizer :
    (holAffineRepresentation HolNamedD6).range ≤
      Subgroup.normalizer (holNamedD6DicyclicPermutations : Set (Equiv.Perm HolNamedD6)) := by
  rw [Subgroup.le_normalizer_iff]
  rintro _ ⟨p,rfl⟩ _ ⟨q,hq,rfl⟩
  have hn := holExercise19DihedralRegularNormal 3 (by decide)
  refine ⟨p*q*p⁻¹,hn.conj_mem q hq p,?_⟩
  rw [map_mul,map_mul,map_inv]

theorem holNamedD6NormalizerCardAndEquality :
    Nat.card (HolomorphGroup HolNamedDic3)=144 ∧
    Nat.card (Subgroup.normalizer (holNamedD6DicyclicPermutations : Set (Equiv.Perm HolNamedD6)))=144 ∧
    (holAffineRepresentation HolNamedD6).range =
      Subgroup.normalizer (holNamedD6DicyclicPermutations : Set (Equiv.Perm HolNamedD6)) := by
  have dic : Nat.card HolNamedDic3=12 := by rw [Nat.card_eq_fintype_card,QuaternionGroup.card]
  have hcard : Nat.card (HolomorphGroup HolNamedDic3)=144 := by
    rw [holNamedCard,dic,holNamedDic3AutomorphismsCard]
  have normCard : Nat.card (Subgroup.normalizer
      (holNamedD6DicyclicPermutations : Set (Equiv.Perm HolNamedD6)))=144 := by
    rw [holRegularNormalizerCard _ 1 holNamedD6RegularInPermutations,DihedralGroup.nat_card,
      ← Nat.card_congr (MulAut.congr holNamedD6DicyclicEquiv).toEquiv,holNamedDic3AutomorphismsCard]
  refine ⟨hcard,normCard,Subgroup.eq_of_le_of_card_ge holNamedD6HolomorphInNormalizer ?_⟩
  rw [normCard,Nat.card_congr (MonoidHom.ofInjective
    (holAffineRepresentationInjective HolNamedD6)).symm.toEquiv,holNamedNonabelianHolomorphCards.2.2.2.1]

noncomputable def holNamedD6Dic3SameHolomorphByCard :
    HolomorphGroup HolNamedD6 ≃* HolomorphGroup HolNamedDic3 :=
  (MonoidHom.ofInjective (holAffineRepresentationInjective HolNamedD6)).trans
    ((MulEquiv.subgroupCongr holNamedD6NormalizerCardAndEquality.2.2).trans
      ((holRegularNormalizerIso _ 1 holNamedD6RegularInPermutations).trans
        (holNamedTransport holNamedD6DicyclicEquiv.symm)))

theorem holNamedD6RegularTwistGeneratorRelations :
    let A := holExercise19DihedralTwistIso 3 (QuaternionGroup.a 1)
    let B := holExercise19DihedralTwistIso 3 (QuaternionGroup.xa 0)
    orderOf A=6 ∧ orderOf B=4 ∧ B^2=A^3 ∧ B*A*B⁻¹=A⁻¹ :=
  holExercise19DihedralTwistGeneratorData 3 (by decide)

end NamedD6RegularWitness

end

end Arche.Lessons.Products.Holomorph
