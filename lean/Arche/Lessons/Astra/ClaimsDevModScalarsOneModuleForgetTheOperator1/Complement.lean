import Arche.Lessons.Astra.ClaimsDevModScalarsOneModuleForgetTheOperator1.Shared

namespace Arche.Lessons.Astra.ClaimsDevModScalarsOneModuleForgetTheOperator1.Complement

open Module Polynomial Shared
open Arche.Lessons.First.L2Annihilate.Vector (VectorMinimal)
open Arche.Lessons.Next.N9Scalars.DoubleCommutant (C_stable summand)
open scoped Polynomial

/-- Claim m4. The complement is specified by all the moment equations. -/
theorem certificate {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (T : End K V) (k : ℕ) (hk : k = (minpoly K T).natDegree)
    (hk0 : 1 ≤ k) (v : V)
    (hv : ∀ p : K[X], p.natDegree < k → aeval T p v = 0 → p = 0)
    (φ : V →ₗ[K] K) (hφ : ∀ i < k, φ ((T ^ i) v) = if i = k - 1 then 1 else 0) :
    ∃ C : Submodule K V, (∀ x, x ∈ C ↔ ∀ i : ℕ, φ ((T ^ i) x) = 0) ∧
      (∀ x ∈ C, T x ∈ C) ∧
      IsCompl C (Submodule.span K (Set.range fun i : ℕ => (T ^ i) v)) := by
  subst k
  have hm := (minimal T).1
  have hv' : VectorMinimal T v (minpoly K T) := by
    refine ⟨hm, by rw [minpoly.aeval, LinearMap.zero_apply], ?_⟩
    intro p hp mon
    exact le_of_not_gt fun h => mon.ne_zero (hv p h hp)
  refine ⟨Arche.Lessons.Next.N9Scalars.DoubleCommutant.C T φ, fun _ => Iff.rfl,
    fun _ hx => C_stable T φ hx, ?_⟩
  rw [span_powers]
  exact (summand hm (minpoly.aeval K T) hk0 hv' hφ).symm

end Arche.Lessons.Astra.ClaimsDevModScalarsOneModuleForgetTheOperator1.Complement
