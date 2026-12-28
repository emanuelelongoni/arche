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
  change _ = (DirectSum.of _ j x) i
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
  letI := Fintype.ofFinite I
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
    have H := DFunLike.congr_fun mapped y
    simp only [AddMonoidHom.sum_apply,a,F.map_comp,AddMonoidHom.comp_apply,
      AddMonoidHom.id_apply] at H
    simpa only [Construction.sumMap,DirectSum.toAddMonoid_of] using H

end Sums

