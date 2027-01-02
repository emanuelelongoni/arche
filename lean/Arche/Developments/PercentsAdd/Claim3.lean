import Arche.Developments.PercentsAdd.Claim2

set_option autoImplicit false

namespace Arche.Developments.PercentsAdd.Claim3

/-!
Certificate for the claim `m3` of `dev.ana.linearise.determinant.percents-add`, stated in the section
"From one place to every place". `𝕜` is the field of the real or of the complex numbers. `det` and `tr`
are Mathlib's determinant and trace of a linear map, taken for bounded linear maps. `Claim2.r f b K` is
the sum `r(K)` of the exercise before it: the terms of `det(1 + K)` with at least two changed edges.
-/

open Arche.Lessons.First.W5Linearise.Determinant

/-- The claim `m3`, for an invertible map `A` with the inverse `A⁻¹`. -/
theorem certificate {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    [FiniteDimensional 𝕜 V] (A : (V →L[𝕜] V)ˣ) :
    (∀ H : V →L[𝕜] V, det ((A : V →L[𝕜] V) + H) =
      det (A : V →L[𝕜] V) * det (1 + ((A⁻¹ : (V →L[𝕜] V)ˣ) : V →L[𝕜] V) * H)) ∧
    (∃ L : (V →L[𝕜] V) →L[𝕜] 𝕜, HasFDerivAt det L (A : V →L[𝕜] V) ∧
      ∀ H, L H = det (A : V →L[𝕜] V) * tr (((A⁻¹ : (V →L[𝕜] V)ˣ) : V →L[𝕜] V) * H)) ∧
    -- the rest is `det A · r(A⁻¹H)`, for every basis `b` and the volume `f` with `f(b) = 1`
    (∀ (n : ℕ) (b : Module.Basis (Fin n) 𝕜 V) (f : V [⋀^Fin n]→ₗ[𝕜] 𝕜), f b = 1 →
      ∀ H : V →L[𝕜] V, det ((A : V →L[𝕜] V) + H) - det (A : V →L[𝕜] V) -
          det (A : V →L[𝕜] V) * tr (((A⁻¹ : (V →L[𝕜] V)ˣ) : V →L[𝕜] V) * H) =
        det (A : V →L[𝕜] V) * Claim2.r f b (((A⁻¹ : (V →L[𝕜] V)ˣ) : V →L[𝕜] V) * H)) ∧
    -- and it is at most a constant times `‖H‖²` for small `H`
    ∃ C : ℝ, ∃ ρ > 0, ∀ H : V →L[𝕜] V, ‖H‖ ≤ ρ →
      ‖det ((A : V →L[𝕜] V) + H) - det (A : V →L[𝕜] V) -
        det (A : V →L[𝕜] V) * tr (((A⁻¹ : (V →L[𝕜] V)ˣ) : V →L[𝕜] V) * H)‖ ≤ C * ‖H‖ ^ 2 := by
  set B : V →L[𝕜] V := ((A⁻¹ : (V →L[𝕜] V)ˣ) : V →L[𝕜] V)
  have factor (H : V →L[𝕜] V) :
      det ((A : V →L[𝕜] V) + H) = det (A : V →L[𝕜] V) * det (1 + B * H) := by
    rw [← det_mul (Module.finBasis 𝕜 V), mul_add, mul_one, ← mul_assoc, A.mul_inv, one_mul]
  have rest (H : V →L[𝕜] V) : det ((A : V →L[𝕜] V) + H) - det (A : V →L[𝕜] V) -
      det (A : V →L[𝕜] V) * tr (B * H) =
        det (A : V →L[𝕜] V) * (det (1 + B * H) - 1 - tr (B * H)) := by
    rw [factor]
    ring
  refine ⟨factor, ⟨_, at_invertible A.mul_inv A.inv_mul, fun H => rfl⟩, fun n b f hf H => ?_, ?_⟩
  · rw [rest, (Claim2.certificate b f hf).1 (B * H)]
    ring
  · obtain ⟨C, h⟩ := second_order (Module.finBasis 𝕜 V)
    refine ⟨‖det (A : V →L[𝕜] V)‖ * (|C| * ‖B‖ ^ 2), 1 / (‖B‖ + 1), by positivity, fun H hH => ?_⟩
    have le : ‖B * H‖ ≤ ‖B‖ * ‖H‖ := norm_mul_le _ _
    have small : ‖B * H‖ ≤ 1 := by
      rw [le_div_iff₀ (by positivity)] at hH
      nlinarith [norm_nonneg H]
    rw [rest, norm_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    calc _ ≤ C * ‖B * H‖ ^ 2 := h _ small
      _ ≤ |C| * (‖B‖ * ‖H‖) ^ 2 := by
          gcongr
          exact le_abs_self C
      _ = |C| * ‖B‖ ^ 2 * ‖H‖ ^ 2 := by ring

end Arche.Developments.PercentsAdd.Claim3
