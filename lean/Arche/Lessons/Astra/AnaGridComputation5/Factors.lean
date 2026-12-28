import Mathlib

namespace Arche.Lessons.Astra.AnaGridComputation5.Factors
open Complex
open scoped Real
noncomputable section

def A (r θ : ℝ) : ℂ := 1 - (r:ℂ) + r * cexp (-I*θ)
def B (r θ : ℝ) : ℂ := 1 - I*r*Real.sin θ
def C (r θ : ℝ) : ℂ := (Real.cos θ : ℂ) - I*r*Real.sin θ
def D (r θ : ℝ) : ℂ := 1 - I*r*Real.sin θ - (r:ℂ)^2 * (1 - (Real.cos θ:ℂ))

private lemma forward (θ : ℝ) :
    cexp (I*θ) = (Real.cos θ:ℂ) + I * Real.sin θ := by
  apply Complex.ext <;> simp [-Complex.ofReal_sin, -Complex.ofReal_cos, Complex.exp_re, Complex.exp_im]

private lemma backward (θ : ℝ) :
    cexp (-I*θ) = (Real.cos θ:ℂ) - I * Real.sin θ := by
  apply Complex.ext <;> simp [-Complex.ofReal_sin, -Complex.ofReal_cos, Complex.exp_re, Complex.exp_im]

lemma sqA (r θ : ℝ) : ‖A r θ‖^2 = 1 - 2*r*(1-r)*(1-Real.cos θ) := by
  rw [A, backward, Complex.sq_norm, normSq_apply]
  simp [-Complex.ofReal_sin, -Complex.ofReal_cos]
  linear_combination r^2 * Real.sin_sq_add_cos_sq θ

lemma sqB (r θ : ℝ) : ‖B r θ‖^2 = 1 + r^2*Real.sin θ^2 := by
  simp [-Complex.ofReal_sin, -Complex.ofReal_cos, B, Complex.sq_norm, normSq_apply]
  ring

lemma sqC (r θ : ℝ) : ‖C r θ‖^2 = 1 - (1-r^2)*Real.sin θ^2 := by
  simp [-Complex.ofReal_sin, -Complex.ofReal_cos, C, Complex.sq_norm, normSq_apply]
  linear_combination Real.sin_sq_add_cos_sq θ

lemma sqD (r θ : ℝ) : ‖D r θ‖^2 = 1 - r^2*(1-r^2)*(1-Real.cos θ)^2 := by
  rw [D, Complex.sq_norm, normSq_apply]
  simp [-Complex.ofReal_sin, -Complex.ofReal_cos, sq]
  linear_combination r^2 * Real.sin_sq_add_cos_sq θ

lemma leA (r θ : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) : ‖A r θ‖ ≤ 1 := by
  have h := Real.cos_le_one θ
  nlinarith only [sqA r θ, show 0 ≤ 2*r*(1-r)*(1-Real.cos θ) from
    mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hr1)) (sub_nonneg.mpr h)]

lemma leC (r θ : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) : ‖C r θ‖ ≤ 1 := by
  have h : 0 ≤ 1-r^2 := by nlinarith
  nlinarith only [sqC r θ, mul_nonneg h (sq_nonneg (Real.sin θ))]

lemma leD (r θ : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) : ‖D r θ‖ ≤ 1 := by
  have h : 0 ≤ 1-r^2 := by nlinarith
  nlinarith only [sqD r θ, mul_nonneg (mul_nonneg (sq_nonneg r) h) (sq_nonneg (1-Real.cos θ))]

/-- The wave has arbitrary complex value z at the centre.
The neighbouring phases differ from its phase by −θ and θ. -/
def Claims (r θ : ℝ) : Prop :=
  (∀ z : ℂ,
    let l := z * cexp (-I*θ)
    let u := z * cexp (I*θ)
    (1-(r:ℂ))*z+r*l = A r θ*z ∧
    z-(r:ℂ)/2*(u-l) = B r θ*z ∧
    (1+(r:ℂ))/2*l+(1-(r:ℂ))/2*u = C r θ*z ∧
    z-(r:ℂ)/2*(u-l)+(r:ℂ)^2/2*(u-2*z+l) = D r θ*z) ∧
  ‖A r θ‖^2 = 1 - 2*r*(1-r)*(1-Real.cos θ) ∧ ‖A r θ‖^2 ≤ 1 ∧
  ‖B r θ‖^2 = 1 + r^2*Real.sin θ^2 ∧
  ((¬ ∃ m : ℤ, (m:ℝ)*π = θ) → 1 < ‖B r θ‖^2) ∧
  ‖C r θ‖^2 = 1 - (1-r^2)*Real.sin θ^2 ∧ ‖C r θ‖^2 ≤ 1 ∧
  ‖D r θ‖^2 = 1 - r^2*(1-r^2)*(1-Real.cos θ)^2 ∧ ‖D r θ‖^2 ≤ 1

theorem factors (r θ : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) : Claims r θ := by
  refine ⟨?_,sqA r θ, pow_le_one₀ (norm_nonneg _) (leA r θ hr hr1),
    sqB r θ, ?_,sqC r θ, pow_le_one₀ (norm_nonneg _) (leC r θ hr hr1),
    sqD r θ, pow_le_one₀ (norm_nonneg _) (leD r θ hr hr1)⟩
  · intro z
    dsimp only [A,B,C,D]
    rw [forward, backward]
    constructor
    · ring
    constructor
    · ring
    constructor <;> ring
  · intro h
    have hn : Real.sin θ ≠ 0 := mt Real.sin_eq_zero_iff.mp h
    rw [sqB]
    exact lt_add_of_pos_right _ (mul_pos (sq_pos_of_pos hr) (sq_pos_of_ne_zero hn))

end
end Arche.Lessons.Astra.AnaGridComputation5.Factors
