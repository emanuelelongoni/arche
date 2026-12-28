import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevLinNumericOrthogonalErrorCarriedBack1.TwoSteps

open Matrix

theorem certificate {𝕜 ι κ : Type*} [CommRing 𝕜] [Fintype ι] [DecidableEq ι]
    (G₁ G₂ : Matrix ι ι 𝕜) (h₁ : IsUnit G₁.det) (h₂ : IsUnit G₂.det)
    (A A₁ A₂ F₁ F₂ : Matrix ι κ 𝕜)
    (e₁ : A₁ = G₁ * A + F₁) (e₂ : A₂ = G₂ * A₁ + F₂) (E : Matrix ι κ 𝕜) :
    G₂ * G₁ * (A + E) = A₂ ↔ E = G₁⁻¹ * F₁ + G₁⁻¹ * G₂⁻¹ * F₂ := by
  subst A₂ A₁
  constructor
  · intro h
    have e := congrArg (fun B => G₁⁻¹ * (G₂⁻¹ * B)) h
    simp only [Matrix.mul_add, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ h₂,
      Matrix.nonsing_inv_mul _ h₁, Matrix.one_mul] at e
    rw [add_assoc] at e
    exact add_left_cancel e
  · rintro rfl
    simp only [Matrix.mul_add, Matrix.mul_assoc]
    simp only [← Matrix.mul_assoc G₁ G₁⁻¹, Matrix.mul_nonsing_inv _ h₁, Matrix.one_mul,
      ← Matrix.mul_assoc G₂ G₂⁻¹, Matrix.mul_nonsing_inv _ h₂]
    abel

end Arche.Lessons.Astra.ClaimsDevLinNumericOrthogonalErrorCarriedBack1.TwoSteps
