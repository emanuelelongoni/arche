import Mathlib.LinearAlgebra.TensorProduct.Basic

set_option autoImplicit false

namespace Arche.Developments.PlaceForPairs.Claim3

/-!
Certificate for the claim `m3` of `dev.lin.tensors.universal.place-for-pairs`, stated in the section
"Every bilinear map becomes linear".

The tensor product is Mathlib's `U ⊗[K] V`. Mathlib's `IsBilinearMap K g` says that `g u v` is
additive and homogeneous in `u` and in `v`.
-/

open scoped TensorProduct

/-- The claim `m3`. -/
theorem certificate {K U V W : Type*} [Field K] [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] :
    -- a map that is not bilinear does not come from a linear map on the tensor product
    (∀ g : U → V → W, ¬ IsBilinearMap K g →
      ¬ ∃ σ : U ⊗[K] V →ₗ[K] W, ∀ u v, σ (u ⊗ₜ[K] v) = g u v) ∧
    -- in particular the sum of two vectors does not, if `U` is not `0`
    ((∃ u : U, u ≠ 0) →
      ¬ ∃ σ : U ⊗[K] U →ₗ[K] U, ∀ u u' : U, σ (u ⊗ₜ[K] u') = u + u') := by
  constructor
  · rintro g hg ⟨σ, hσ⟩
    refine hg ⟨fun u u' v => ?_, fun c u v => ?_, fun u v v' => ?_, fun c u v => ?_⟩
    · simp only [← hσ, TensorProduct.add_tmul, map_add]
    · rw [← hσ, ← hσ, ← map_smul, TensorProduct.smul_tmul']
    · simp only [← hσ, TensorProduct.tmul_add, map_add]
    · rw [← hσ, ← hσ, ← map_smul, TensorProduct.tmul_smul]
  · rintro ⟨u, hu⟩ ⟨σ, hσ⟩
    have h := hσ u 0
    rw [TensorProduct.tmul_zero, map_zero, add_zero] at h
    exact hu h.symm

end Arche.Developments.PlaceForPairs.Claim3
