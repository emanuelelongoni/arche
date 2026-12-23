import Mathlib

namespace Arche.Lessons.ExactSequences.Flat

open Function
open Module TensorProduct LinearMap
variable {R : Type*} [CommRing R]
variable {M : Type*} [AddCommGroup M] [Module R M]
variable {A : Type*} [AddCommGroup A] [Module R A]
variable {B : Type*} [AddCommGroup B] [Module R B]

private theorem basisFlat [Free R M] : Flat R M := by
  classical
  let b := Free.chooseBasis R M
  rw [Flat.equiv_iff (b.repr.trans
    (finsuppLEquivDirectSum R R (Free.ChooseBasisIndex R M)))]
  exact Flat.directSum_iff.mpr fun _ => Flat.self

/-- mod.exact.flat.proof (a). Pass from the basis sum to the retract. -/
theorem summands : (Free R M → Flat R M) ∧ (Projective R M → Flat R M) := by
  refine ⟨fun _ => basisFlat, fun hp => ?_⟩
  obtain ⟨F,add,modF,free,i,r,h⟩ := Projective.iff_split.mp hp
  let _ : Flat R F := by
    classical
    rw [Flat.equiv_iff ((Free.chooseBasis R F).repr.trans
      (finsuppLEquivDirectSum R R (Free.ChooseBasisIndex R F)))]
    exact Flat.directSum_iff.mpr fun _ => Flat.self
  exact Flat.of_retract i r h

private theorem commute (f : A →ₗ[R] B) {N : Type*} [AddCommGroup N] [Module R N]
    (i : N →ₗ[R] M) (x : N ⊗[R] A) :
    f.lTensor M (i.rTensor A x) = i.rTensor B (f.lTensor N x) := by
  induction x using TensorProduct.inductionOn with
  | tmul => simp
  | add _ _ h k => simp [h,k]

/-- mod.exact.flat.proof (b). Detect an equality in a finite submodule,
using the tensor colimit description of finite relations. -/
theorem pid [IsDomain R] [IsPrincipalIdealRing R] : Flat R M ↔ IsTorsionFree R M := by
  constructor
  · intro flat
    constructor
    intro a ha
    have mul := Flat.rTensor_preserves_injective_linearMap (M := M)
      (toSpanSingleton R R a) ha.right
    have eq : (fun x : M => a • x) = (TensorProduct.lid R M) ∘
        (toSpanSingleton R R a).rTensor M ∘ (TensorProduct.lid R M).symm := by
      funext x
      simp
    rw [IsSMulRegular,eq]
    exact (TensorProduct.lid R M).injective.comp (mul.comp (TensorProduct.lid R M).symm.injective)
  · intro tf
    apply Flat.iff_lTensor_preserves_injective_linearMap.mpr
    intro A B _ _ _ _ f hf x y eq
    obtain ⟨N,fg,sub⟩ := Submodule.exists_fg_le_subset_range_rTensor_subtype {x,y} (by simp)
    obtain ⟨x,rfl⟩ := sub (.inl rfl)
    obtain ⟨y,rfl⟩ := sub (.inr rfl)
    rw [commute,commute] at eq
    obtain ⟨L,fin,le,h⟩ := fg.exists_rTensor_fg_inclusion_eq eq
    let _ : Module.Finite R L := Module.Finite.iff_fg.mpr fin
    let _ : Free R L := Module.free_of_finite_type_torsion_free'
    let _ : Flat R L := basisFlat
    rw [← commute,← commute] at h
    have small := Flat.lTensor_preserves_injective_linearMap (M := L) f hf h
    have big := congrArg (L.subtype.rTensor A) small
    rw [← rTensor_comp_apply,← rTensor_comp_apply] at big
    exact big
end Arche.Lessons.ExactSequences.Flat
