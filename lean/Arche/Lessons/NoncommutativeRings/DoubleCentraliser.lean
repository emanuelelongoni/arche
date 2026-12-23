import Mathlib

namespace Arche.Lessons.NoncommutativeRings.DoubleCentraliser

open Module LinearMap Submodule
noncomputable section

private theorem orbit {R W : Type*} [Ring R] [AddCommGroup W] [Module R W]
    [IsSemisimpleModule R W] (t : W → W)
    (ht : ∀ p : W →ₗ[R] W, ∀ x, t (p x) = p (t x)) (x : W) :
    ∃ a : R, a • x = t x := by
  let U := span R {x}
  obtain ⟨C,h⟩ := exists_isCompl U
  let p := U.projection C h
  have fix : p x = x := projection_apply_left h ⟨x,mem_span_singleton_self x⟩
  apply mem_span_singleton.mp
  have he := ht p x
  rw [fix] at he
  rw [he]
  exact projection_apply_mem h _

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
def comm (S : Set (Module.End K V)) : Set (Module.End K V) :=
  {t | ∀ a ∈ S, ∀ x, t (a x) = a (t x)}

/-- ring.noncomm.double-centraliser.proof -/
theorem double [FiniteDimensional K V] (A : Subalgebra K (Module.End K V))
    [IsSemisimpleModule A V] : comm (comm (A : Set (Module.End K V))) = ↑A := by
  classical
  ext t
  constructor
  · intro ht
    let ι := Fin (finrank K V)
    let b := Module.finBasis K V
    have : IsSemisimpleModule A (ι → V) :=
      IsSemisimpleModule.congr (Finsupp.linearEquivFunOnFinite A V ι).symm
    let T := fun x : ι → V => fun i => t (x i)
    have central (P : (ι → V) →ₗ[A] (ι → V)) (x : ι → V) : T (P x) = P (T x) := by
      let u := LinearMap.single A (fun _ : ι => V)
      have expand (y : ι → V) : ∑ j, u j (y j) = y := by
        funext i
        simp [u,Finset.sum_apply,Pi.single_apply]
      funext i
      change t (P x i) = P (T x) i
      have decomp (y : ι → V) : P y i = ∑ j, P (u j (y j)) i := by
        rw [← Finset.sum_apply, ← map_sum, expand]
      rw [decomp x,decomp (T x)]
      simp only [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      let E := (LinearMap.proj i : (ι → V) →ₗ[A] V).comp (P.comp (u j))
      have he : E.restrictScalars K ∈ comm (A : Set (Module.End K V)) := by
        intro a ha v
        exact E.map_smul (⟨a,ha⟩ : A) v
      exact ht _ he (x j)
    obtain ⟨a,ha⟩ := orbit (R := A) T central b
    have e : a.val = t := b.ext fun i => congrFun ha i
    exact e ▸ a.property
  · intro ht p hp x
    exact (hp t ht x).symm

end
end Arche.Lessons.NoncommutativeRings.DoubleCentraliser
