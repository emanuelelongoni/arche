import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Isomorphisms

set_option autoImplicit false

namespace Arche.Developments.FromWhatYouKnow.Claim2

/-!
Certificate for the claim `m2` of `dev.lin.rank.factor.from-what-you-know`, stated in
the pause on cleverer functions.
-/

/-- The claim `m2`: if any function `φ` finds `S v` from `T v`, then a linear map does. -/
theorem certificate {K V Y Z : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup Y] [Module K Y] [AddCommGroup Z] [Module K Z]
    (T : V →ₗ[K] Y) (S : V →ₗ[K] Z) (h : ∃ φ : Y → Z, ∀ v, S v = φ (T v)) :
    ∃ R : Y →ₗ[K] Z, ∀ v, S v = R (T v) := by
  obtain ⟨φ, hφ⟩ := h
  have hk : LinearMap.ker T ≤ LinearMap.ker S := by
    intro v hv
    rw [LinearMap.mem_ker] at hv ⊢
    rw [hφ, hv, ← map_zero T, ← hφ, map_zero]
  obtain ⟨R, hR⟩ := LinearMap.exists_extend
    (((LinearMap.ker T).liftQ S hk) ∘ₗ T.quotKerEquivRange.symm.toLinearMap)
  refine ⟨R, fun v => ?_⟩
  have h1 := LinearMap.congr_fun hR (T.quotKerEquivRange (Submodule.Quotient.mk v))
  simpa using h1.symm

end Arche.Developments.FromWhatYouKnow.Claim2
