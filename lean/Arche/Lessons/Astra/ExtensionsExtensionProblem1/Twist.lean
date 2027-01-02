import Mathlib
import Arche.Lessons.GroupProofs.ExtensionsCohomology2.OuterAction

namespace Arche.Lessons.Astra.ExtensionsExtensionProblem1.Twist

open Arche.Lessons.GroupProofs.ExtensionsCohomology2.OuterAction
open QuotientGroup

variable {N G G' Q : Type*} [Group N] [Group G] [Group G'] [Group Q]
variable (E : GroupExtension N G Q) (F : GroupExtension N G' Q)

lemma image (a : MulAut N) :
    (E.inl.comp a.symm.toMonoidHom).range = E.inl.range := by
  apply le_antisymm
  · rintro _ ⟨n,rfl⟩
    exact ⟨a.symm n,rfl⟩
  · rintro _ ⟨n,rfl⟩
    exact ⟨a n,congrArg E.inl (a.symm_apply_apply n)⟩

def twist (a : MulAut N) (b : MulAut Q) : GroupExtension N G Q where
  inl := E.inl.comp a.symm.toMonoidHom
  rightHom := b.toMonoidHom.comp E.rightHom
  inl_injective := E.inl_injective.comp a.symm.injective
  rightHom_surjective := b.surjective.comp E.rightHom_surjective
  range_inl_eq_ker_rightHom := by
    rw [image,MonoidHom.ker_comp_of_injective _ _ b.injective,E.range_inl_eq_ker_rightHom]

def transport (a : MulAut N) (b : MulAut Q) (e : E.Equiv F) :
    (twist E a b).Equiv (twist F a b) where
  toMulEquiv := e.toMulEquiv
  inl_comm := funext fun n => e.map_inl (a.symm n)
  rightHom_comm := funext fun g => congrArg b (e.rightHom_map g)

theorem laws (a a' : MulAut N) (b b' : MulAut Q) :
    (twist E a b).inl.range = E.inl.range ∧ twist E 1 1 = E ∧
    twist (twist E a b) a' b' = twist E (a'*a) (b'*b) ∧
    (Nonempty (E.Equiv F) → Nonempty ((twist E a b).Equiv (twist F a b))) :=
  ⟨image E a,rfl,rfl,Nonempty.map (transport E F a b)⟩

/-- Restrict to the identified kernels and descend to the quotients. -/
theorem readOff (θ : G ≃* G') (pair : E.inl.range.map θ.toMonoidHom = F.inl.range) :
    ∃ (a : MulAut N) (b : MulAut Q),
      (∀ n, θ (E.inl n) = F.inl (a n)) ∧ ∀ g, F.rightHom (θ g) = b (E.rightHom g) := by
  let i := MonoidHom.ofInjective E.inl_injective
  let j := MonoidHom.ofInjective F.inl_injective
  let u := (θ.subgroupMap E.inl.range).trans (MulEquiv.subgroupCongr pair)
  let a := (i.trans u).trans j.symm
  let f := F.rightHom.comp θ.toMonoidHom
  have eq : E.rightHom.ker = f.ker := by
    rw [← E.range_inl_eq_ker_rightHom]
    change E.inl.range = F.rightHom.ker.comap θ.toMonoidHom
    rw [← F.range_inl_eq_ker_rightHom,← pair]
    exact (Subgroup.comap_map_eq_self_of_injective θ.injective _).symm
  let r := quotientKerEquivOfSurjective E.rightHom E.rightHom_surjective
  let s := quotientKerEquivOfSurjective f (F.rightHom_surjective.comp θ.surjective)
  let b := r.symm.trans ((quotientMulEquivOfEq eq).trans s)
  refine ⟨a,b,fun n => ?_,fun g => ?_⟩
  · exact (congrArg Subtype.val (j.apply_symm_apply (u (i n)))).symm
  · change f g = s (quotientMulEquivOfEq eq (r.symm (r (g : G ⧸ E.rightHom.ker))))
    rw [r.symm_apply_apply]
    rfl

theorem criterion :
    (∃ θ : G ≃* G', E.inl.range.map θ.toMonoidHom = F.inl.range) ↔
      ∃ (a : MulAut N) (b : MulAut Q), Nonempty ((twist E a b).Equiv F) := by
  constructor
  · rintro ⟨θ,hθ⟩
    obtain ⟨a,b,ha,hb⟩ := readOff E F θ hθ
    refine ⟨a,b,⟨⟨θ,funext fun n => ?_,funext hb⟩⟩⟩
    change θ (E.inl (a.symm n)) = F.inl n
    rw [ha,a.apply_symm_apply]
  · rintro ⟨a,b,⟨e⟩⟩
    refine ⟨e.toMulEquiv,?_⟩
    rw [← (laws E F a a b b).1,MonoidHom.map_range]
    exact congrArg MonoidHom.range (MonoidHom.ext e.map_inl)

theorem outer (a : MulAut N) (b : MulAut Q) (q : Q) :
    psi (twist E a b) q = (a : Out N) * psi E (b.symm q) * (a : Out N)⁻¹ := by
  have conj (g : G) : kappa (twist E a b) g = a * kappa E g * a⁻¹ := by
    apply MulEquiv.ext
    intro n
    apply (twist E a b).inl_injective
    rw [inl_kappa]
    change g * E.inl (a.symm n) * g⁻¹ = E.inl (a.symm (a (kappa E g (a.symm n))))
    rw [a.symm_apply_apply,inl_kappa]
  obtain ⟨g,hg⟩ := E.rightHom_surjective (b.symm q)
  have he : (twist E a b).rightHom g = q := (congrArg b hg).trans (b.apply_symm_apply q)
  rw [← hg,psi_apply,← he,psi_apply,conj]
  rfl

/- Bundle the middle group so a single action covers all extensions of
fixed end groups within a universe. -/
universe u

structure Extension (N Q : Type*) [Group N] [Group Q] where
  middle : Type u
  [group : Group middle]
  seq : GroupExtension N middle Q

attribute [instance] Extension.group

def relation (N Q : Type*) [Group N] [Group Q] : Setoid (Extension.{u} N Q) where
  r X Y := Nonempty (X.seq.Equiv Y.seq)
  iseqv := ⟨fun X => ⟨GroupExtension.Equiv.refl X.seq⟩,
    fun e => e.map GroupExtension.Equiv.symm,
    fun e f => e.elim fun a => f.map a.trans⟩

abbrev Classes (N Q : Type*) [Group N] [Group Q] := Quotient (relation.{u} N Q)

def change (p : MulAut N × MulAut Q) (X : Extension.{u} N Q) : Extension.{u} N Q :=
  { X with seq := twist X.seq p.1 p.2 }

instance classAction : MulAction (MulAut N × MulAut Q) (Classes.{u} N Q) where
  smul p := Quotient.map (change p) (fun X Y e =>
    Nonempty.map (transport X.seq Y.seq p.1 p.2) e)
  one_smul := by
    intro x
    induction x using Quotient.inductionOn
    rfl
  mul_smul := by
    intro a b x
    induction x using Quotient.inductionOn
    rfl

theorem orbit (X Y : Extension.{u} N Q) :
    (∃ θ : X.middle ≃* Y.middle, X.seq.inl.range.map θ.toMonoidHom = Y.seq.inl.range) ↔
      Quotient.mk (relation N Q) Y ∈ MulAction.orbit (MulAut N × MulAut Q)
        (Quotient.mk (relation N Q) X) := by
  rw [criterion]
  constructor
  · rintro ⟨a,b,e⟩
    exact ⟨(a,b),Quotient.sound (s := relation N Q) (a := change (a,b) X) (b := Y) e⟩
  · rintro ⟨p,h⟩
    change Quotient.mk (relation N Q) (change p X) = Quotient.mk (relation N Q) Y at h
    exact ⟨p.1,p.2,Quotient.exact h⟩

theorem certificate : (type_of% (@laws)) ∧ (type_of% (@criterion)) ∧
    (type_of% (@outer)) ∧ (type_of% (@orbit)) :=
  ⟨@laws,@criterion,@outer,@orbit⟩

end Arche.Lessons.Astra.ExtensionsExtensionProblem1.Twist
