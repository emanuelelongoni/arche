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

lemma right (c : Q → A) (x : Q) : E.rightHom (twist E s c x) = x := by
  rw [twist,map_mul,E.rightHom_inl,one_mul,s.rightHom_splitting]

lemma inj : Function.Injective (twist E s) := by
  intro c b h
  funext x
  exact congrArg toAdd (E.inl_injective (mul_right_cancel (congrFun h x)))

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
end

end Arche.Lessons.Astra.ExtensionsDerivationsAndSchurZassenhaus1.Complements
