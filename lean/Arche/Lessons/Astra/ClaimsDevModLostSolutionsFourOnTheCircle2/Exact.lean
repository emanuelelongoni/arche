import Arche.Lessons.Next.N9Lost.Doubles
import Arche.Lessons.ExactSequences.Hom

namespace Arche.Lessons.Astra.ClaimsDevModLostSolutionsFourOnTheCircle2.Exact

open Arche.Lessons.Next.N9Lost.Doubles
open Arche.Lessons.ExactSequences.Hom

set_option autoImplicit false

/-- The identity on the two-hour clock cannot lift to an integer-valued
homomorphism, since the image of 1 would have to be killed by two. -/
lemma no_lift : ¬ ∃ v : ZMod 2 →ₗ[ℤ] ℤ,
    residue.toIntLinearMap.comp v = LinearMap.id := by
  rintro ⟨v,hv⟩
  have H := congrArg v (show (1:ZMod 2) + 1 = 0 by decide)
  rw [map_add,map_zero] at H
  have hz : v 1 = 0 := by omega
  have h := DFunLike.congr_fun hv 1
  rw [LinearMap.comp_apply,hz,map_zero,LinearMap.id_apply] at h
  exact one_ne_zero h.symm

/-- The three valid postcomposition statements, followed by a short exact
sequence and an explicit map disproving the remaining option. -/
theorem where_exact :
    (∀ {R : Type*} [Ring R]
      {M : Type*} [AddCommGroup M] [Module R M]
      {A : Type*} [AddCommGroup A] [Module R A]
      {B : Type*} [AddCommGroup B] [Module R B]
      {C : Type*} [AddCommGroup C] [Module R C]
      (f : A →ₗ[R] B) (g : B →ₗ[R] C),
      Function.Injective f → Function.Exact f g → Function.Surjective g →
      (∀ v : M →ₗ[R] B, g.comp v = 0 → ∃ u : M →ₗ[R] A, v = f.comp u) ∧
      (∀ u : M →ₗ[R] A, f.comp u = 0 → u = 0) ∧
      (∀ u : M →ₗ[R] A, g.comp (f.comp u) = 0)) ∧
    Function.Injective double.toIntLinearMap ∧
    Function.Exact double.toIntLinearMap residue.toIntLinearMap ∧
    Function.Surjective residue.toIntLinearMap ∧
    ¬ ∃ v : ZMod 2 →ₗ[ℤ] ℤ, residue.toIntLinearMap.comp v = LinearMap.id := by
  refine ⟨?_,input_short.1,input_short.2.1,input_short.2.2,no_lift⟩
  intro R _ M _ _ A _ _ B _ _ C _ _ f g hf hfg _
  obtain ⟨hi,he⟩ := (homExact (M := M) f g hfg).1 hf
  refine ⟨?_,?_,fun u => (he _).mpr ⟨u,rfl⟩⟩
  · intro v hv
    obtain ⟨u,hu⟩ := (he v).mp hv
    exact ⟨u,hu.symm⟩
  · intro u hu
    exact hi (hu.trans (LinearMap.comp_zero _).symm)

/-- Restriction to doubles preserves both kinds of end maps, but sends the
middle image to 4ℤ while the middle kernel is all of 2ℤ. -/
theorem two_halves :
    ¬ Claim ∧ T.KeepsInjective ∧ T.KeepsSurjective ∧
    Short double residue ∧ (∀ z : twice (ZMod 2), z = 0) ∧
    (T.map residue).ker = ⊤ ∧
    (∀ y : twice ℤ, y ∈ (T.map double).range ↔ (4 : ℤ) ∣ y) ∧
    ¬ Function.Exact (T.map double) (T.map residue) := by
  refine ⟨?_,T_injective,T_surjective,input_short,end_zero,kernel_all,image_four,not_exact⟩
  intro h
  exact not_exact (h T T_injective T_surjective double residue input_short).2.1

end Arche.Lessons.Astra.ClaimsDevModLostSolutionsFourOnTheCircle2.Exact
