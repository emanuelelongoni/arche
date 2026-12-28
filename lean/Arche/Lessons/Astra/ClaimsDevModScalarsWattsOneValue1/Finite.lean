import Arche.Lessons.Next.N9Scalars.Watts
import Mathlib.Algebra.Module.FinitePresentation

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevModScalarsWattsOneValue1.Finite

open DirectSum
open Arche.Lessons.Next.N9Scalars
open Arche.Lessons.Next.N9Scalars.Watts
open Arche.Lessons.Next.N9Scalars.Shared
open Arche.Lessons.Next.N9Scalars.RightExact

set_option autoImplicit false
universe u w

variable {R : Type u} [Ring R] (F : Construction.{u,w} R)

def homMap (M N : Type u) [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] :
    (M →ₗ[R] N) →+ (F.obj M →+ F.obj N) where
  toFun := F.map
  map_add' := F.map_add
  map_zero' := by
    have H := F.map_add (0 : M →ₗ[R] N) 0
    rw [add_zero] at H
    exact add_eq_left.mp H.symm

section Sums

variable {I : Type u} [DecidableEq I] (M : I → Type u)
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]

lemma project (i : I) :
    (F.map (component R I M i)).comp (F.sumMap M) =
      (component ℤ I (fun i => F.obj (M i)) i).toAddMonoidHom := by
  apply DirectSum.addHom_ext
  intro j x
  rw [AddMonoidHom.comp_apply,Construction.sumMap,DirectSum.toAddMonoid_of,
    ← AddMonoidHom.comp_apply,← F.map_comp]
  change _ = (DirectSum.of (fun i => F.obj (M i)) j x) i
  by_cases h : i = j
  · subst j
    have H : (component R I M i).comp (lof R I M i) = LinearMap.id :=
      LinearMap.ext fun y => of_eq_same _ y
    rw [H,F.map_id,AddMonoidHom.id_apply,of_eq_same]
  · have H : (component R I M i).comp (lof R I M j) = 0 :=
      LinearMap.ext fun y => of_eq_of_ne j i y h
    have hz : F.map (0 : M j →ₗ[R] M i) = 0 := map_zero (homMap F (M j) (M i))
    rw [H,hz,AddMonoidHom.zero_apply,of_eq_of_ne _ _ _ h]

lemma finite_sums [Finite I] : Function.Bijective (F.sumMap M) := by
  let := Fintype.ofFinite I
  constructor
  · intro x y he
    apply DirectSum.ext
    intro i
    have eq := congrArg (F.map (component R I M i)) he
    rw [← AddMonoidHom.comp_apply,← AddMonoidHom.comp_apply,project] at eq
    exact eq
  · intro y
    let a (i : I) := (lof R I M i).comp (component R I M i)
    have decomp : ∑ i, a i = LinearMap.id := by
      apply LinearMap.ext
      intro x
      rw [LinearMap.sum_apply]
      apply DirectSum.ext
      intro j
      rw [DirectSum.sum_apply,Finset.sum_eq_single j]
      · exact of_eq_same j (x j)
      · exact fun i _ h => of_eq_of_ne i j (x i) h.symm
      · simp
    have mapped : ∑ i, F.map (a i) = AddMonoidHom.id _ := by
      change ∑ i, homMap F _ _ (a i) = _
      rw [← map_sum,decomp]
      exact F.map_id _
    refine ⟨∑ i, DirectSum.of (fun i => F.obj (M i)) i (F.map (component R I M i) y), ?_⟩
    rw [map_sum]
    let ev : (F.obj (⨁ i, M i) →+ F.obj (⨁ i, M i)) →+ F.obj (⨁ i, M i) :=
      ⟨⟨fun f => f y,rfl⟩,fun _ _ => rfl⟩
    have H := congrArg ev mapped
    rw [map_sum] at H
    change ∑ i, F.map (a i) y = y at H
    simp only [a,F.map_comp,AddMonoidHom.comp_apply] at H
    simpa only [Construction.sumMap,DirectSum.toAddMonoid_of] using H

end Sums


lemma free_sum (I : Type u) [DecidableEq I] [Finite I] :
    Function.Bijective (tau F (Free R I)) := by
  have square : (tau F (Free R I)).comp (RightExact.sumMap R (F.obj R) fun _ : I => R) =
      (F.sumMap fun _ : I => R).comp (DirectSum.map fun _ : I => tau F R) := by
    apply DirectSum.addHom_ext
    intro i x
    simp only [AddMonoidHom.comp_apply, RightExact.sumMap, Construction.sumMap,
      DirectSum.toAddMonoid_of, DirectSum.map_of]
    exact (tau_natural_apply F _ x).symm
  have h : Function.Bijective
      ((tau F (Free R I)).comp (RightExact.sumMap R (F.obj R) fun _ : I => R)) := by
    rw [square, AddMonoidHom.coe_comp]
    exact (finite_sums F (fun _ : I => R)).comp (copies_bijective (tau_ring F))
  rw [AddMonoidHom.coe_comp] at h
  exact (Function.Bijective.of_comp_iff _ (sumMap_bijective _)).1 h

lemma finite_free (n : ℕ) : Function.Bijective (tau F (Fin n → R)) := by
  let I := ULift.{u} (Fin n)
  let e : Free R I ≃ₗ[R] (Fin n → R) :=
    (DirectSum.linearEquivFunOnFintype R I (fun _ => R)).trans
      (LinearEquiv.funCongrLeft R R Equiv.ulift.symm)
  have he : Function.LeftInverse (F.map e.symm.toLinearMap) (F.map e.toLinearMap) := by
    intro x
    rw [← AddMonoidHom.comp_apply, ← F.map_comp,
      show e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id from
        LinearMap.ext e.symm_apply_apply, F.map_id]
    rfl
  have hs : Function.RightInverse (F.map e.symm.toLinearMap) (F.map e.toLinearMap) := by
    intro x
    rw [← AddMonoidHom.comp_apply, ← F.map_comp,
      show e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id from
        LinearMap.ext e.apply_symm_apply, F.map_id]
    rfl
  have sur := one_surjective (P := F.obj R) (g := e.toLinearMap) e.surjective
  constructor
  · intro x y h
    obtain ⟨x,rfl⟩ := sur x
    obtain ⟨y,rfl⟩ := sur y
    rw [← tau_natural_apply, ← tau_natural_apply] at h
    exact congrArg _ ((free_sum F I).1 (he.injective h))
  · intro x
    obtain ⟨y,hy⟩ := (free_sum F I).2 (F.map e.symm.toLinearMap x)
    exact ⟨oneTensor _ e.toLinearMap y, by rw [← tau_natural_apply,hy,hs x]⟩

/-- Pass to the cokernel of the finite relation matrix. -/
lemma presented (hc : F.KeepsCokernels) (M : Type u) [AddCommGroup M] [Module R M]
    [Module.FinitePresentation R M] : Function.Bijective (tau F M) := by
  obtain ⟨n,m,g,f,hg,hex⟩ := Module.FinitePresentation.exists_fin' R M
  obtain ⟨exF, surF⟩ := hc _ _ _ f g hex hg
  have surT := one_surjective (P := F.obj R) hg
  have exT := one_exact (P := F.obj R) hex hg
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun y => ?_⟩
  · obtain ⟨b,rfl⟩ := surT x
    have h : F.map g (tau F _ b) = 0 := (tau_natural_apply F g b).trans hx
    obtain ⟨a,ha⟩ := (exF _).mp h
    obtain ⟨t,rfl⟩ := (finite_free F m).2 a
    rw [tau_natural_apply] at ha
    rw [← (finite_free F n).1 ha]
    exact exT.apply_apply_eq_zero t
  · obtain ⟨b,rfl⟩ := surF y
    obtain ⟨t,rfl⟩ := (finite_free F n).2 b
    exact ⟨oneTensor _ g t, (tau_natural_apply F g t).symm⟩

theorem m7 :
    (∀ (I : Type u) [DecidableEq I] [Finite I] (M : I → Type u)
      [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)], Function.Bijective (F.sumMap M)) ∧
    (F.KeepsCokernels → ∀ (M : Type u) [AddCommGroup M] [Module R M]
      [Module.FinitePresentation R M], Function.Bijective (tau F M)) :=
  ⟨fun _ _ _ M _ _ => finite_sums F M, presented F⟩

end Arche.Lessons.Astra.ClaimsDevModScalarsWattsOneValue1.Finite
