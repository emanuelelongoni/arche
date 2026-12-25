import Arche.Lessons.First.W5Linearise.Determinant

set_option autoImplicit false

namespace Arche.Developments.PercentsAdd.Claim3

/-!
Certificate for the claim `m3` of `dev.ana.linearise.determinant.percents-add`, stated in the section
"From one place to every place". `𝕜` is the field of the real or of the complex numbers. `det` and `tr`
are Mathlib's determinant and trace of a linear map, taken for bounded linear maps.
-/

open Arche.Lessons.First.W5Linearise.Determinant

/-- The claim `m3`, for an invertible map `A` with the inverse `A⁻¹`. -/
theorem certificate {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    [FiniteDimensional 𝕜 V] (A : (V →L[𝕜] V)ˣ) :
    (∀ H : V →L[𝕜] V, det ((A : V →L[𝕜] V) + H) =
      det (A : V →L[𝕜] V) * det (1 + ((A⁻¹ : (V →L[𝕜] V)ˣ) : V →L[𝕜] V) * H)) ∧
    ∃ L : (V →L[𝕜] V) →L[𝕜] 𝕜, HasFDerivAt det L (A : V →L[𝕜] V) ∧
      ∀ H, L H = det (A : V →L[𝕜] V) * tr (((A⁻¹ : (V →L[𝕜] V)ˣ) : V →L[𝕜] V) * H) := by
  refine ⟨fun H => ?_, _, at_invertible A.mul_inv A.inv_mul, fun H => rfl⟩
  rw [← det_mul (Module.finBasis 𝕜 V), mul_add, mul_one, ← mul_assoc, A.mul_inv, one_mul]

end Arche.Developments.PercentsAdd.Claim3
