import Mathlib
import Arche.Lessons.Next.N9Scalars.DoubleCommutant

namespace Arche.Lessons.Astra.ClaimsDevModScalarsOneModuleForgetTheOperator1.Shared

open Module Polynomial
open Arche.Lessons.First.L2Annihilate.Equation (IsMinimal)
open Arche.Lessons.First.L2Annihilate.Vector (VectorMinimal vector)
open Arche.Lessons.Next.N9Scalars.DoubleCommutant (W)

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

lemma span_powers (T : End K V) (v : V) :
    Submodule.span K (Set.range fun i : ℕ => (T ^ i) v) = W T v := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    exact ⟨X ^ i, by simp⟩
  · rintro _ ⟨g,rfl⟩
    change aeval T g v ∈ _
    rw [aeval_def, eval₂_eq_sum, sum_def, LinearMap.sum_apply]
    apply Submodule.sum_mem
    intro i _
    rw [mul_apply_eq_comp, Module.algebraMap_end_apply]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))

variable [FiniteDimensional K V] (T : End K V)

lemma minimal : IsMinimal T (minpoly K T) := by
  refine ⟨minpoly.monic (IsIntegral.of_finite K T), fun p => ⟨minpoly.dvd K T, ?_⟩⟩
  rintro ⟨q,rfl⟩
  rw [map_mul, minpoly.aeval, zero_mul]

lemma full_vector : ∃ v, VectorMinimal T v (minpoly K T) :=
  ((vector _ rfl T).2.2.2 _ (minimal T)).2.2.1

end Arche.Lessons.Astra.ClaimsDevModScalarsOneModuleForgetTheOperator1.Shared
