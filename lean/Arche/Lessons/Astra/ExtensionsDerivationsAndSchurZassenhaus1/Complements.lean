import Arche.Lessons.GroupProofs.ExtensionsCohomology2.Shared
import Arche.Lessons.Astra.ExtensionsSplitExtensions1.Section

namespace Arche.Lessons.Astra.ExtensionsDerivationsAndSchurZassenhaus1.Complements
open Arche.Lessons.GroupProofs.ExtensionsCohomology2.Shared
open Arche.Lessons.Astra.ExtensionsSplitExtensions1.Section
open Multiplicative
noncomputable section

variable {Q A G : Type*} [Group Q] [AddCommGroup A] [Group G] [DistribMulAction Q A]
  (E : GroupExtension (Multiplicative A) G Q) (s : E.Splitting)

def twist (c : Q → A) (x : Q) := E.inl (ofAdd (c x)) * s x

omit [DistribMulAction Q A] in
lemma right (c : Q → A) (x : Q) : E.rightHom (twist E s c x) = x := by
  rw [twist,map_mul,E.rightHom_inl,one_mul,s.rightHom_splitting]

omit [DistribMulAction Q A] in
lemma inj : Function.Injective (twist E s) := by
  intro c b h
  funext x
  exact congrArg toAdd (E.inl_injective (mul_right_cancel (congrFun h x)))

omit [DistribMulAction Q A] in
lemma allSections (f : Q → G) (hf : ∀ x, E.rightHom (f x) = x) :
    ∃! c, twist E s c = f := by
  have h (x : Q) : f x * (s x)⁻¹ ∈ E.inl.range := by
    rw [E.range_inl_eq_ker_rightHom,MonoidHom.mem_ker,map_mul,map_inv,hf,
      s.rightHom_splitting,mul_inv_cancel]
  choose a ha using h
  have e : twist E s (fun x => (a x).toAdd) = f := by
    funext x
    change E.inl (a x) * s x = f x
    rw [ha,inv_mul_cancel_right]
  exact ⟨_,e,fun _ h' => inj E s (h'.trans e.symm)⟩

variable (act : ∀ (x : Q) (a : A), E.inl (ofAdd (x • a)) = s x * E.inl (ofAdd a) * (s x)⁻¹)
include act in
lemma move (x : Q) (a : A) : s x * E.inl (ofAdd a) = E.inl (ofAdd (x • a)) * s x := by
  rw [act,inv_mul_cancel_right]

include act in
lemma isHom (c : Q → A) : (∀ x y, twist E s c (x*y) = twist E s c x * twist E s c y) ↔
    c ∈ Z1 Q A := by
  have key (x y : Q) : twist E s c x * twist E s c y =
      E.inl (ofAdd (c x + x • c y)) * s (x*y) := by
    unfold twist
    rw [mul_assoc,← mul_assoc (s x),move E s act,map_mul,ofAdd_add,map_mul]
    group
  constructor
  · intro h x y
    exact congrArg toAdd (E.inl_injective (mul_right_cancel ((h x y).trans (key x y))))
  · intro h x y
    rw [key,twist,h x y]

def splitOf (ha : ∀ (x : Q) (a : A), E.inl (ofAdd (x • a)) = s x * E.inl (ofAdd a) * (s x)⁻¹)
    (u : Z1 Q A) : E.Splitting :=
  ⟨⟨⟨twist E s u.val,by rw [twist,derivation_one,ofAdd_zero,map_one,map_one,mul_one]⟩,
    (isHom E s ha u.val).mpr u.property⟩,right E s u.val⟩

include act in
lemma bij : Function.Bijective (splitOf E s act) := by
  constructor
  · intro u v h
    apply Subtype.ext
    apply inj E s
    exact congrArg (fun t : E.Splitting => (t : Q → G)) h
  · intro t
    obtain ⟨c,hc,_⟩ := allSections E s t t.rightHom_splitting
    have hu := (isHom E s act c).mp (by rw [hc]; exact map_mul t)
    exact ⟨⟨c,hu⟩,DFunLike.ext _ _ fun x => congrFun hc x⟩

abbrev Comps := {K : Subgroup G // E.inl.range.IsComplement' K}
def K (ha : ∀ (x : Q) (a : A), E.inl (ofAdd (x • a)) = s x * E.inl (ofAdd a) * (s x)⁻¹) :
    Z1 Q A ≃ Comps E :=
  (Equiv.ofBijective _ (bij E s ha)).trans (correspondence E)

include act in
lemma members (u : Z1 Q A) (g : G) : g ∈ (K E s act u).val ↔
    ∃ x, twist E s u.val x = g := Iff.rfl

def conjugate (g : G) (L : Subgroup G) := L.map (MulAut.conj g).toMonoidHom
def orbit (L : Subgroup G) : Set (Subgroup G) := Set.range fun g : G => conjugate g L

lemma conjMul (g h : G) (L : Subgroup G) :
    conjugate (g*h) L = conjugate g (conjugate h L) := by
  unfold conjugate
  rw [Subgroup.map_map]
  congr 1
  ext u
  change (g*h)*u*(g*h)⁻¹ = g*(h*u*h⁻¹)*g⁻¹
  group

lemma self (L : Subgroup G) {g : G} (hg : g ∈ L) : conjugate g L = L := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact L.mul_mem (L.mul_mem hg hx) (L.inv_mem hg)
  · intro hy
    exact ⟨_,L.mul_mem (L.mul_mem (L.inv_mem hg) hy) hg,by
      change g*(g⁻¹*y*g)*g⁻¹ = y
      group⟩

include act
lemma byKernel (u : Z1 Q A) (a : A) :
    conjugate (E.inl (ofAdd a)) (K E s act u).val = (K E s act (u + principal Q A a)).val := by
  have h (x : Q) : E.inl (ofAdd a) * twist E s u.val x * (E.inl (ofAdd a))⁻¹ =
      twist E s (u + principal Q A a).val x := by
    change _ = E.inl (ofAdd (u.val x + (a - x • a))) * s x
    rw [twist,add_comm (u.val x),sub_add_eq_add_sub,sub_eq_add_neg,ofAdd_add,ofAdd_add,
      ofAdd_neg,map_mul,map_mul,map_inv,act]
    group
  ext y
  constructor
  · rintro ⟨g,hg,rfl⟩
    obtain ⟨x,rfl⟩ := (members E s act u g).mp hg
    exact ⟨x,(h x).symm⟩
  · intro hy
    obtain ⟨x,rfl⟩ := (members E s act _ y).mp hy
    exact ⟨_,(members E s act u _).mpr ⟨x,rfl⟩,h x⟩

lemma reduce (u : Z1 Q A) (L : Subgroup G) :
    L ∈ orbit (K E s act u).val ↔ ∃ a : A,
      conjugate (E.inl (ofAdd a)) (K E s act u).val = L := by
  constructor
  · rintro ⟨g,rfl⟩
    obtain ⟨⟨n,k⟩,he⟩ := (K E s act u).property.2 g
    change n.val * k.val = g at he
    obtain ⟨a,ha⟩ := n.property
    refine ⟨a.toAdd,?_⟩
    change conjugate (E.inl a) _ = conjugate g _
    rw [← he,ha,conjMul,self _ k.property]
  · rintro ⟨a,h⟩
    exact ⟨_,h⟩

lemma iffB (u v : Z1 Q A) :
    (K E s act v).val ∈ orbit (K E s act u).val ↔ v-u ∈ B1 Q A := by
  rw [reduce E s act]
  constructor
  · rintro ⟨a,ha⟩
    rw [byKernel] at ha
    have h := (K E s act).injective (Subtype.ext ha)
    exact ⟨a,by rw [← h,add_sub_cancel_left]⟩
  · rintro ⟨a,ha⟩
    refine ⟨a,?_⟩
    rw [byKernel,ha,add_sub_cancel]


lemma description (u : Z1 Q A) : orbit (K E s act u).val =
    Set.range fun b : B1 Q A => (K E s act (u + b.val)).val := by
  ext L
  rw [reduce E s act]
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨⟨_,show principal Q A a ∈ B1 Q A from ⟨a,rfl⟩⟩,(byKernel E s act u a).symm⟩
  · rintro ⟨⟨_,a,rfl⟩,rfl⟩
    exact ⟨a,byKernel E s act u a⟩

lemma classSize (u : Z1 Q A) :
    ∃ e : B1 Q A ≃ ↥(orbit (K E s act u).val),
      ∀ b, (e b).val = (K E s act (u + b.val)).val := by
  rw [description E s act]
  refine ⟨Equiv.ofInjective (fun b : B1 Q A => (K E s act (u + b.val)).val) ?_,fun _ => rfl⟩
  intro b c h
  exact Subtype.ext (add_left_cancel ((K E s act).injective (Subtype.ext h)))

omit act in
lemma orbitEq (L M : Subgroup G) : orbit L = orbit M ↔ L ∈ orbit M := by
  constructor
  · intro h
    rw [← h]
    exact ⟨1,self L L.one_mem⟩
  · rintro ⟨g,rfl⟩
    ext N
    constructor
    · rintro ⟨h,rfl⟩
      exact ⟨h*g,conjMul h g M⟩
    · rintro ⟨h,rfl⟩
      exact ⟨h*g⁻¹,by change conjugate _ (conjugate _ M) = _; rw [← conjMul,inv_mul_cancel_right]⟩

abbrev Classes := ↥(Set.range fun L : Comps E => orbit L.val)

lemma correspondenceH :
    ∃ e : Classes E ≃ H1 Q A, ∀ u : Z1 Q A,
      e ⟨orbit (K E s act u).val,K E s act u,rfl⟩ = QuotientAddGroup.mk u := by
  let f (u : Z1 Q A) : Classes E := ⟨_,K E s act u,rfl⟩
  have eq (u v : Z1 Q A) : f u = f v ↔ (QuotientAddGroup.mk u : H1 Q A) =
      QuotientAddGroup.mk v := by
    rw [Subtype.ext_iff,QuotientAddGroup.eq_iff_sub_mem]
    exact (orbitEq _ _).trans (iffB E s act v u)
  let g : H1 Q A → Classes E := Quotient.lift f (fun _ _ h => (eq _ _).mpr (Quotient.sound h))
  have hg : Function.Bijective g := by
    constructor
    · intro x y
      refine Quotient.inductionOn₂ x y ?_
      exact fun u v => (eq u v).mp
    · rintro ⟨_,L,rfl⟩
      obtain ⟨u,rfl⟩ := (K E s act).surjective L
      exact ⟨QuotientAddGroup.mk u,rfl⟩
  exact ⟨(Equiv.ofBijective g hg).symm,fun u =>
    (Equiv.ofBijective g hg).symm_apply_apply (QuotientAddGroup.mk u)⟩


theorem certificate :
    (∀ c : Q → A, (∀ x, E.rightHom (twist E s c x) = x) ∧
      ((∀ x y, twist E s c (x*y) = twist E s c x * twist E s c y) ↔ c ∈ Z1 Q A)) ∧
    (∀ f : Q → G, (∀ x, E.rightHom (f x) = x) → ∃! c, twist E s c = f) ∧
    Function.Bijective (K E s act) ∧
    (∀ u : Z1 Q A, ∀ g, g ∈ (K E s act u).val ↔
      ∃ x, E.inl (ofAdd (u.val x)) * s x = g) ∧
    (∀ u : Z1 Q A, ∀ a : A, conjugate (E.inl (ofAdd a)) (K E s act u).val =
      (K E s act (u + principal Q A a)).val) ∧
    (∀ u v : Z1 Q A,
      ((K E s act v).val ∈ orbit (K E s act u).val ↔ ∃ a : A,
        conjugate (E.inl (ofAdd a)) (K E s act u).val = (K E s act v).val) ∧
      ((K E s act v).val ∈ orbit (K E s act u).val ↔ v-u ∈ B1 Q A)) ∧
    (∃ e : Classes E ≃ H1 Q A, ∀ u : Z1 Q A,
      e ⟨orbit (K E s act u).val,K E s act u,rfl⟩ = QuotientAddGroup.mk u) ∧
    (∀ u : Z1 Q A, ∃ e : B1 Q A ≃ ↥(orbit (K E s act u).val),
      ∀ b, (e b).val = (K E s act (u + b.val)).val) ∧
    (∀ u : Z1 Q A, ∀ x : Q, s.semidirectProductMulEquiv
      ⟨ofAdd (u.val x), x⟩ = twist E s u.val x) :=
  ⟨fun c => ⟨right E s c,isHom E s act c⟩,allSections E s,(K E s act).bijective,
    members E s act,byKernel E s act,fun u v => ⟨reduce E s act u _,iffB E s act u v⟩,
    correspondenceH E s act,classSize E s act,fun _ _ => rfl⟩

end

end Arche.Lessons.Astra.ExtensionsDerivationsAndSchurZassenhaus1.Complements
