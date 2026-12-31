import Arche.Lessons.ModularForms.Poisson

namespace Arche.Lessons.Astra.AnaTransform1.Dual

open MeasureTheory Matrix Complex Arche.Lessons.ModularForms.Poisson
open scoped Real
noncomputable section

variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}

def ft (f : (Fin n → ℝ) → ℂ) (u : Fin n → ℝ) :=
  ∫ x, cexp (-(2*π*I) * ↑(u ⬝ᵥ x)) * f x

theorem changeVars (hA : A.det ≠ 0) (f : (Fin n → ℝ) → ℂ) (k : Fin n → ℤ) :
    (∫ s, cexp (-(2*π*I) * ∑ i, (k i : ℂ) * s i) * f (A *ᵥ s)) =
      (↑|A.det| : ℂ)⁻¹ * ft f (y A k) := by
  let g (x : Fin n → ℝ) := cexp (-(2*π*I) * ↑(y A k ⬝ᵥ x)) * f x
  have e (s : Fin n → ℝ) :
      cexp (-(2*π*I) * ∑ i, (k i : ℂ) * s i) * f (A *ᵥ s) = g (A *ᵥ s) := by
    unfold g
    rw [← pair hA]
    push_cast
    rfl
  simp_rw [e]
  have he : MeasurableEmbedding A.mulVecLin := embA hA
  change (∫ s, g (A.mulVecLin s)) = _
  rw [← he.integral_map g, Real.map_matrix_volume_pi_eq_smul_volume_pi hA,
    integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), abs_inv,
    Complex.real_smul, ofReal_inv]
  rfl

theorem dual (hA : A.det ≠ 0) (u : Fin n → ℝ) :
    (∀ m : Fin n → ℤ, ∃ a : ℤ, u ⬝ᵥ (A *ᵥ r m) = a) ↔ ∃ k, u = y A k := by
  constructor
  · intro h
    have hc (i : Fin n) : ∃ a : ℤ, (Aᵀ *ᵥ u) i = a := by
      obtain ⟨a, ha⟩ := h (Pi.single i 1)
      refine ⟨a, ?_⟩
      rw [dotProduct_mulVec, ← mulVec_transpose] at ha
      simpa [dotProduct, r, Pi.single_apply] using ha
    choose k hk using hc
    have he : Aᵀ *ᵥ u = r k := funext hk
    refine ⟨k, ?_⟩
    rw [y, ← he, mulVec_mulVec, nonsing_inv_mul _ (by rw [det_transpose]; exact isUnit_iff_ne_zero.mpr hA),
      one_mulVec]
  · rintro ⟨k, rfl⟩ m
    refine ⟨∑ i, k i * m i, ?_⟩
    rw [← pair hA]
    simp [r]

end
end Arche.Lessons.Astra.AnaTransform1.Dual
