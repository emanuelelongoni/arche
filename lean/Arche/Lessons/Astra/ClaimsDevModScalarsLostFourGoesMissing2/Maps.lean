import Arche.Lessons.Next.N9Scalars.RightExact
import Arche.Lessons.Next.N9Scalars.Change
import Mathlib.Data.ZMod.Basic

namespace Arche.Lessons.Astra.ClaimsDevModScalarsLostFourGoesMissing2.Maps
open Arche.Lessons.Next.N9Scalars Shared RightExact Change
open MulOpposite
noncomputable section

abbrev Two := Along (Int.castRingHom (ZMod 2))
def unit : Two := (1 : ZMod 2)
def double : ℤ →ₗ[ℤ] ℤ := LinearMap.mulLeft ℤ 2

lemma inj : Function.Injective double := fun _ _ h => mul_left_cancel₀ (by norm_num : (2:ℤ) ≠ 0) h

lemma twiceZero : oneTensor Two double = 0 := by
  apply tensor_ext
  intro p a
  rw [oneTensor_tens]
  change tens ℤ p ((2:ℤ) • a) = 0
  rw [← balance]
  have hz : op (2:ℤ) • p = 0 := by
    change (show ZMod 2 from p) * (Int.castRingHom (ZMod 2)) 2 = 0
    rw [show (Int.castRingHom (ZMod 2)) 2 = 0 by decide,mul_zero]
  rw [hz,zero_tens]

lemma unit_ne : unit ≠ 0 := by exact (one_ne_zero : (1 : ZMod 2) ≠ 0)

lemma tensor_ne : tens ℤ unit (1:ℤ) ≠ 0 := by
  intro h
  have e := congrArg (ringMap ℤ Two) h
  rw [ringMap_tens,map_zero,op_one,one_smul] at e
  exact unit_ne e

variable {R : Type*} [Ring R] (P : Type*) [AddCommGroup P] [Module Rᵐᵒᵖ P]
  {A : Type*} [AddCommGroup A] [Module R A] {B : Type*} [AddCommGroup B] [Module R B]

theorem certificate (f : A →ₗ[R] B) :
    (Function.Surjective f → Function.Surjective (oneTensor P f)) ∧
    (f = 0 → oneTensor P f = 0) ∧
    (unit ≠ 0 ∧ Function.Injective double ∧ double ≠ 0 ∧
      oneTensor Two double = 0 ∧ ¬ Function.Injective (oneTensor Two double)) := by
  refine ⟨one_surjective,?_,unit_ne,inj,?_,twiceZero,?_⟩
  · rintro rfl
    exact tensor_ext fun p a => by simp [tens_zero]
  · intro h
    exact (one_ne_zero : (1:ℤ) ≠ 0) (inj (by rw [h];rfl))
  · intro h
    exact tensor_ne (h (by rw [twiceZero];rfl))

abbrev evens := LinearMap.range double
def two : evens := ⟨2,1,by change (2:ℤ)*1=2;ring⟩

lemma survives : tens ℤ unit two ≠ 0 := by
  let e := LinearEquiv.ofInjective double inj
  have h : e.symm two = 1 := by
    apply e.injective
    rw [e.apply_symm_apply]
    exact Subtype.ext (mul_one (2:ℤ)).symm
  intro he
  have ht := congrArg (oneTensor Two e.symm.toLinearMap) he
  rw [oneTensor_tens,LinearEquiv.coe_toLinearMap,h,map_zero] at ht
  exact tensor_ne ht

lemma dies : tens ℤ unit (2 : ℤ) = 0 := by
  have h := oneTensor_tens double unit 1
  rw [twiceZero,AddMonoidHom.zero_apply] at h
  exact (show double 1 = 2 from mul_one _ ) ▸ h.symm

theorem direction (V : Submodule R B) :
    (∀ (ι : Type*) (s : Finset ι) (p : ι → P) (a : ι → V),
      (∑ i ∈ s, tens R (p i) (a i)) = 0 → (∑ i ∈ s, tens R (p i) (a i : B)) = 0) ∧
    (tens ℤ unit two ≠ 0 ∧ tens ℤ unit (two : ℤ) = 0) := by
  refine ⟨?_,survives,dies⟩
  intro ι s p a h
  have e := congrArg (oneTensor P V.subtype) h
  simpa only [map_sum,map_zero,oneTensor_tens,Submodule.subtype_apply] using e

end
end Arche.Lessons.Astra.ClaimsDevModScalarsLostFourGoesMissing2.Maps
