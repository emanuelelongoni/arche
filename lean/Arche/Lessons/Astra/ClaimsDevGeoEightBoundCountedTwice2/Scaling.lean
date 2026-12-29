import Mathlib

open Complex MeasureTheory
open scoped FourierTransform

namespace Arche.Lessons.Astra.ClaimsDevGeoEightBoundCountedTwice2.Scaling

noncomputable section

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

def transform {n : ℕ} (f : Space n → ℝ) : Space n → ℂ :=
  𝓕 (fun x => (f x : ℂ))

def input {n : ℕ} (r : ℝ) (f : Space n → ℝ) : Prop :=
  Continuous f ∧
  (∃ C : ℝ, ∀ x, |f x| ≤ C*(1+‖x‖)^(-(n : ℤ)-1) ∧
    ‖transform f x‖ ≤ C*(1+‖x‖)^(-(n : ℤ)-1)) ∧
  (∀ x, r ≤ ‖x‖ → f x ≤ 0) ∧
  (∀ y, (transform f y).im = 0 ∧ 0 ≤ (transform f y).re) ∧
  0 < (transform f 0).re

def bound {n : ℕ} (r : ℝ) (f : Space n → ℝ) : ℝ :=
  (volume (Metric.ball (0 : Space n) 1)).toReal * (r/2)^n * (f 0/(transform f 0).re)

private theorem transformed {n : ℕ} (f : Space n → ℝ) (y : Space n) :
    transform (fun x => 5*f x) y = 5*transform f y := by
  unfold transform
  have he : (fun x => ((5*f x : ℝ) : ℂ)) = (5 : ℂ) • (fun x => (f x : ℂ)) := by
    ext x
    simp [Pi.smul_apply, smul_eq_mul]
  rw [he]
  have h := congrFun (VectorFourier.fourierIntegral_const_smul Real.fourierChar volume
    (innerₗ (Space n)) (fun x => (f x : ℂ)) (5 : ℂ)) y
  exact h

theorem five_times {n : ℕ} (r : ℝ) (_hr : 0 < r) (f : Space n → ℝ) (h : input r f) :
    input r (fun x => 5*f x) ∧ bound r (fun x => 5*f x) = bound r f := by
  rcases h with ⟨hc, ⟨C,hC⟩, hf, hF, h0⟩
  refine ⟨⟨continuous_const.mul hc, ⟨5*C, ?_⟩, ?_, ?_, ?_⟩, ?_⟩
  · intro x
    obtain ⟨h₁,h₂⟩ := hC x
    rw [transformed, abs_mul, norm_mul]
    norm_num
    constructor <;> linarith
  · intro x hx
    exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (hf x hx)
  · intro y
    rw [transformed, Complex.mul_im, Complex.mul_re]
    obtain ⟨hi,he⟩ := hF y
    simp [hi, he]
  · rw [transformed, Complex.mul_re]
    simpa using h0
  · unfold bound
    rw [transformed, Complex.mul_re]
    norm_num
    field_simp [ne_of_gt h0]
    simp

end

end Arche.Lessons.Astra.ClaimsDevGeoEightBoundCountedTwice2.Scaling
