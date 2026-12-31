import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevModScalarsWattsOneValue1.Action
noncomputable section
open Polynomial
open scoped Pointwise

variable (K : Type*) [Field K]

abbrev F (M : Type*) [AddCommGroup M] [Module K[X] M] :=
  M ⧸ ((X : K[X]) • (⊤ : Submodule K[X] M))

abbrev G (M : Type*) [AddCommGroup M] [Module K[X] M] :=
  M ⧸ ((X - 1 : K[X]) • (⊤ : Submodule K[X] M))

abbrev Test := K[X] ⧸ Ideal.span {(X : K[X])}

private lemma regular (p : K[X]) :
    p • (⊤ : Submodule K[X] K[X]) = Ideal.span {p} := by
  rw [← Submodule.ideal_span_singleton_smul]
  exact (Ideal.smul_eq_mul _ ⊤).trans (Ideal.mul_top _)

private lemma zero_action (p : K[X]) {M : Type*} [AddCommGroup M] [Module K[X] M]
    (x : M ⧸ (p • (⊤ : Submodule K[X] M))) : p • x = 0 := by
  obtain ⟨y,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [← Submodule.Quotient.mk_smul,Submodule.Quotient.mk_eq_zero]
  exact Submodule.smul_mem_pointwise_smul _ _ _ trivial

private def at_zero : Test K ≃ₗ[K] K := by
  have eq : Ideal.span {(X : K[X])} = Ideal.span {X - C (0:K)} := by simp
  exact ((Submodule.quotEquivOfEq _ _ eq).restrictScalars K).trans
    (quotientSpanXSubCAlgEquiv (0 : K)).toLinearEquiv

private def left : F K K[X] ≃ₗ[K] K :=
  ((Submodule.quotEquivOfEq _ _ (regular K X)).restrictScalars K).trans (at_zero K)

private def right : G K K[X] ≃ₗ[K] K := by
  have eq : (X - 1 : K[X]) • (⊤ : Submodule K[X] K[X]) = Ideal.span {X - C (1:K)} := by
    rw [regular,map_one]
  exact ((Submodule.quotEquivOfEq _ _ eq).restrictScalars K).trans
    (quotientSpanXSubCAlgEquiv (1 : K)).toLinearEquiv

private lemma test_zero (x : Test K) : (X : K[X]) • x = 0 := by
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
  change Ideal.Quotient.mk _ (X * p) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]
  exact dvd_mul_right _ _

private def test_left : F K (Test K) ≃ₗ[K] K := by
  let i := (LinearMap.id : Test K →ₗ[K[X]] Test K)
  have eq : (X : K[X]) • (⊤ : Submodule K[X] (Test K)) = i.ker := by
    ext x
    rw [Submodule.mem_smul_pointwise_iff_exists]
    change (∃ y ∈ (⊤ : Submodule K[X] (Test K)), (X : K[X]) • y = x) ↔ x = 0
    simp [test_zero,eq_comm]
  exact (((Submodule.quotEquivOfEq _ _ eq).trans
    (i.quotKerEquivOfSurjective (fun x => ⟨x,rfl⟩))).restrictScalars K).trans (at_zero K)

private lemma test_right : Subsingleton (G K (Test K)) := by
  have z (x : G K (Test K)) : x = 0 := by
    obtain ⟨y,rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [Submodule.Quotient.mk_eq_zero,Submodule.mem_smul_pointwise_iff_exists]
    exact ⟨-y,trivial,by rw [sub_smul,test_zero,one_smul,zero_sub,neg_neg]⟩
  exact ⟨fun x y => (z x).trans (z y).symm⟩

theorem certificate :
    Nonempty (F K K[X] ≃ₗ[K] K) ∧ Nonempty (G K K[X] ≃ₗ[K] K) ∧
    (∀ x : F K K[X], (X : K[X]) • x = 0) ∧
    (∀ x : G K K[X], (X : K[X]) • x = x) ∧
    Nonempty (F K (Test K) ≃ₗ[K] K) ∧ Subsingleton (G K (Test K)) := by
  refine ⟨⟨left K⟩,⟨right K⟩,zero_action K X,?_,⟨test_left K⟩,test_right K⟩
  intro x
  simpa only [sub_smul,one_smul,sub_eq_zero] using zero_action K (X - 1) x

end
end Arche.Lessons.Astra.ClaimsDevModScalarsWattsOneValue1.Action
