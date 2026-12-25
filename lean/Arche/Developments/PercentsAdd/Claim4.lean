import Arche.Developments.PercentsAdd.Basic

set_option autoImplicit false

namespace Arche.Developments.PercentsAdd.Claim4

/-!
Certificate for the claim `m4` of `dev.ana.linearise.determinant.percents-add`, stated in the exercise
"A law for one number". `𝕜` is the field of the real or of the complex numbers, and `t` is real.
`NormedSpace.exp` is the exponential, of maps and of numbers. `det` and `tr` are Mathlib's determinant
and trace of a linear map, taken for bounded linear maps.
-/

open Arche.Lessons.First.W5Linearise.Determinant (det tr derivative_along det_mul)
open NormedSpace (exp)

variable {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]

/-- The factor `u(t) = det(e^{tA})`. -/
noncomputable def u (A : V →L[𝕜] V) (t : ℝ) : 𝕜 := det (exp ((t : 𝕜) • A))

/-- The claim `m4`. -/
theorem certificate [FiniteDimensional 𝕜 V] (A : V →L[𝕜] V) :
    u A 0 = 1 ∧
    (∀ t s : ℝ, u A (t + s) = u A t * u A s) ∧
    (∀ t : ℝ, HasDerivAt (u A) (tr A * u A t) t) ∧
    (∀ t s : ℝ, u A t * exp (-((t : 𝕜) * tr A)) = u A s * exp (-((s : 𝕜) * tr A))) ∧
    (∀ t : ℝ, u A t = exp ((t : 𝕜) * tr A)) ∧
    det (exp A) = exp (tr A) ∧
    (tr A = 0 → ∀ t : ℝ, det (exp ((t : 𝕜) • A)) = 1) := by
  have : CompleteSpace V := FiniteDimensional.completeSpace 𝕜 V
  let _ : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ 𝕜 V
  have : IsScalarTower ℝ 𝕜 V := .of_algebraMap_smul fun _ _ => rfl
  have formula (t : ℝ) : u A t = exp ((t : 𝕜) * tr A) := by
    rw [u, det_exp]
    congr 1
    simp [tr, RCLike.real_smul_eq_coe_mul]
  have one (t : ℝ) : u A t * exp (-((t : 𝕜) * tr A)) = 1 := by
    rw [formula, ← NormedSpace.exp_add_of_commute (Commute.all _ _), add_neg_cancel,
      NormedSpace.exp_zero]
  refine ⟨by simp [formula], fun t s => ?_, fun t => ?_, fun t s => by rw [one, one], formula,
    det_exp A, fun h t => ?_⟩
  · -- `e^{(t+s)A} = e^{tA} e^{sA}`
    have h : exp (((t + s : ℝ) : 𝕜) • A) = exp ((t : 𝕜) • A) * exp ((s : 𝕜) • A) := by
      simp only [← exp_eq]
      rw [← Arche.Lessons.First.W5Operators.Exponential.exp_add
        (((Commute.refl A).smul_left _).smul_right _), ← add_smul, RCLike.ofReal_add]
    rw [u, h, det_mul (Module.finBasis 𝕜 V)]
    rfl
  · have h := derivative_along A t
    simp only [exp_eq] at h
    rw [mul_comm]
    exact h
  · have := formula t
    rwa [h, mul_zero, NormedSpace.exp_zero] at this

end Arche.Developments.PercentsAdd.Claim4
