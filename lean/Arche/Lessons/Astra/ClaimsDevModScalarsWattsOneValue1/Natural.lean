import Arche.Lessons.ExactSequences.CyclicHom

set_option autoImplicit false
namespace Arche.Lessons.Astra.ClaimsDevModScalarsWattsOneValue1.Natural
noncomputable section

open TensorProduct
universe u

variable (P Q : Type*) [AddCommGroup P] [AddCommGroup Q]

theorem compose :
    (∃ e : ∀ (M : Type u) [AddCommGroup M], (Q ⊗[ℤ] (P ⊗[ℤ] M)) ≃ₗ[ℤ] ((Q ⊗[ℤ] P) ⊗[ℤ] M),
      ∀ (M N : Type u) [AddCommGroup M] [AddCommGroup N] (f : M →ₗ[ℤ] N) x,
        f.lTensor (Q ⊗[ℤ] P) (e M x) = e N ((f.lTensor P).lTensor Q x)) ∧
    Nonempty ((ZMod 6 ⊗[ℤ] ZMod 4) ≃ₗ[ℤ] ZMod 2) := by
  refine ⟨⟨fun M _ => (TensorProduct.assoc ℤ Q P M).symm, ?_⟩,
    (Arche.Lessons.ExactSequences.CyclicHom.compute 6 4 (by decide) (by decide)).1⟩
  intro M N _ _ f x
  simpa only [LinearMap.lTensor, TensorProduct.map_id] using!
    map_map_assoc_symm (LinearMap.id : Q →ₗ[ℤ] Q) (LinearMap.id : P →ₗ[ℤ] P) f x

private def unitIso (A : Type*) [AddCommGroup A] : (A ⊗[ℤ] ULift.{u} ℤ) ≃ₗ[ℤ] A :=
  (TensorProduct.congr (LinearEquiv.refl ℤ A) ULift.moduleEquiv).trans (TensorProduct.rid ℤ A)

private lemma onOne (a : P) : unitIso.{u} P (a ⊗ₜ[ℤ] (1 : ULift.{u} ℤ)) = a := by
  exact one_smul ℤ a

theorem natural
    (v : ∀ (M : Type u) [AddCommGroup M], (P ⊗[ℤ] M) →ₗ[ℤ] (Q ⊗[ℤ] M))
    (hv : ∀ (M N : Type u) [AddCommGroup M] [AddCommGroup N] (f : M →ₗ[ℤ] N) x,
      f.lTensor Q (v M x) = v N (f.lTensor P x)) :
    ∃! h : P →ₗ[ℤ] Q, ∀ (M : Type u) [AddCommGroup M] (p : P) (m : M),
      v M (p ⊗ₜ[ℤ] m) = h p ⊗ₜ[ℤ] m := by
  let Z := ULift.{u} ℤ
  let h := (unitIso Q).toLinearMap.comp ((v Z).comp ((TensorProduct.mk ℤ P Z).flip 1))
  have he (p : P) : v Z (p ⊗ₜ[ℤ] 1) = h p ⊗ₜ[ℤ] (1 : Z) := by
    apply (unitIso Q).injective
    rw [onOne]
    rfl
  refine ⟨h, ?_, ?_⟩
  · intro M _ p m
    let f : Z →ₗ[ℤ] M := (LinearMap.toSpanSingleton ℤ M m).comp ULift.moduleEquiv.toLinearMap
    have hf : f 1 = m := one_smul ℤ m
    simpa only [he, LinearMap.lTensor_tmul, hf] using (hv Z M f (p ⊗ₜ[ℤ] 1)).symm
  · intro g hg
    ext p
    have a := congrArg (unitIso Q) ((hg Z p 1).symm.trans (he p))
    exact (onOne Q (g p)).symm.trans (a.trans (onOne Q (h p)))

end
end Arche.Lessons.Astra.ClaimsDevModScalarsWattsOneValue1.Natural
