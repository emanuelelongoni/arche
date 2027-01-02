import Arche.Lessons.GroupProofs.ExtensionsCohomology2.Shared
import Arche.Lessons.Astra.ExtensionsFactorSets1.Cocycles
import Mathlib.GroupTheory.Index

namespace Arche.Lessons.Astra.ExtensionsDerivationsAndSchurZassenhaus1.Derivations
open Arche.Lessons.GroupProofs.ExtensionsCohomology2.Shared
open Arche.Lessons.Astra.ExtensionsFactorSets1.Cocycles
noncomputable section
variable (Q A : Type*) [Group Q] [AddCommGroup A] [DistribMulAction Q A]

lemma inverse (u : Z1 Q A) (x : Q) : u.val x⁻¹ = -(x⁻¹ • u.val x) := by
  have h := u.property x⁻¹ x
  rw [inv_mul_cancel, derivation_one] at h
  exact eq_neg_of_add_eq_zero_left h.symm

lemma ker : Z1 Q A = ((d Q A).ker.map (C1 Q A).subtype) := by
  ext u
  constructor
  · intro hu
    refine ⟨⟨u,derivation_one (⟨u,hu⟩ : Z1 Q A)⟩,?_,rfl⟩
    apply AddMonoidHom.mem_ker.mpr
    apply Subtype.ext
    funext x y
    change u x + x • u y - u (x*y) = 0
    rw [hu x y,sub_self]
  · rintro ⟨v,h,rfl⟩ x y
    have e := congrArg (fun f => f.val x y) (AddMonoidHom.mem_ker.mp h)
    change v.val x + x • v.val y - v.val (x*y) = 0 at e
    exact (sub_eq_zero.mp e).symm

lemma fixed_ker (a : A) : a ∈ (principal Q A).ker ↔ ∀ x : Q, x • a = a := by
  rw [AddMonoidHom.mem_ker,Subtype.ext_iff,funext_iff]
  exact forall_congr' fun x => sub_eq_zero.trans eq_comm

def image : B1 Q A ≃+ (A ⧸ (principal Q A).ker) :=
  (QuotientAddGroup.quotientKerEquivRange (principal Q A)).symm

lemma count [Finite Q] [Finite A] :
    Nat.card (Z1 Q A) = Nat.card (H1 Q A) * (principal Q A).ker.index := by
  rw [AddSubgroup.index_eq_card,← Nat.card_congr (image Q A).toEquiv]
  exact (B1 Q A).index_mul_card.symm

variable (triv : ∀ (x : Q) (a : A), x • a = a)
include triv in
lemma zero_B : B1 Q A = ⊥ := by
  apply bot_unique
  rintro _ ⟨a,rfl⟩
  apply AddSubgroup.mem_bot.mpr
  apply Subtype.ext
  funext x
  exact sub_eq_zero.mpr (triv x a).symm

def ordinary (h : ∀ (x : Q) (a : A), x • a = a) :
    Z1 Q A ≃+ (Additive Q →+ A) where
  toFun u := {
    toFun := fun x => u.val x.toMul
    map_zero' := derivation_one u
    map_add' := fun x y => by
      change u.val (x.toMul*y.toMul) = _
      rw [u.property,h] }
  invFun f := ⟨fun x => f (Additive.ofMul x),by
    intro x y
    rw [h]
    exact f.map_add (Additive.ofMul x) (Additive.ofMul y)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

theorem certificate :
    (∀ u : Q → A, u ∈ Z1 Q A ↔ ∀ x y, u (x*y) = u x + x • u y) ∧
    (∀ u : Z1 Q A, u.val 1 = 0 ∧ ∀ x, u.val x⁻¹ = -(x⁻¹ • u.val x)) ∧
    Z1 Q A = ((d Q A).ker.map (C1 Q A).subtype) ∧
    (∀ a : A, (∀ x, (principal Q A a).val x = a - x • a) ∧
      (a ∈ (principal Q A).ker ↔ ∀ x : Q, x • a = a)) ∧
    B1 Q A = (principal Q A).range ∧ Nonempty (B1 Q A ≃+ (A ⧸ (principal Q A).ker)) ∧
    (Finite Q → Finite A → Nat.card (Z1 Q A) = Nat.card (H1 Q A) * (principal Q A).ker.index) ∧
    ((∀ (x : Q) (a : A), x • a = a) → B1 Q A = ⊥ ∧ Nonempty (H1 Q A ≃+ Z1 Q A) ∧
      ∃ e : Z1 Q A ≃+ (Additive Q →+ A), ∀ u x, e u (Additive.ofMul x) = u.val x) := by
  refine ⟨fun _ => Iff.rfl,fun u => ⟨derivation_one u,inverse Q A u⟩,ker Q A,
    fun a => ⟨fun _ => rfl,fixed_ker Q A a⟩,rfl,⟨image Q A⟩,fun _ _ => count Q A,fun h =>
    ⟨zero_B Q A h,⟨(QuotientAddGroup.quotientAddEquivOfEq (zero_B Q A h)).trans
      QuotientAddGroup.quotientBot⟩,ordinary Q A h,fun _ _ => rfl⟩⟩
end

end Arche.Lessons.Astra.ExtensionsDerivationsAndSchurZassenhaus1.Derivations
