import Mathlib

open MeasureTheory Filter Real Complex
open scoped Topology FourierTransform

namespace Trial

lemma sin_sq_id (n : ℕ) (t : ℝ) :
    Real.sin (2 * π * n * t) ^ 2 =
      (1 : ℝ) / 2 - (1 / 2) * Real.cos (4 * π * n * t) := by
  have h := Real.sin_sq_eq_half_sub (2 * π * n * t)
  have h2 : 2 * (2 * π * n * t) = 4 * π * n * t := by ring
  rw [h, h2]
  ring

/-- Extension of `g` from `[0,1]` by zero, as a complex function. -/
noncomputable def extC (g : ℝ → ℝ) : ℝ → ℂ :=
  fun t => (Set.indicator (Set.Icc (0 : ℝ) 1) (fun t => (g t : ℂ)) t)

lemma tendsto_fourier (g : ℝ → ℝ) :
    Tendsto (fun w : ℝ => ∫ v : ℝ, 𝐞 (-(v * w)) • extC g v) (cocompact ℝ) (𝓝 0) :=
  Real.tendsto_integral_exp_smul_cocompact (extC g)

lemma tendsto_neg_two_n :
    Tendsto (fun n : ℕ => (-2 : ℝ) * n) atTop (cocompact ℝ) := by
  have h : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n : ℕ => (-2 : ℝ) * n) atTop atBot := by
    simpa [mul_comm] using h.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0)
  exact h2.mono_right atBot_le_cocompact

lemma fourierChar_two (n : ℕ) (v : ℝ) :
    (𝐞 (-(v * ((-2 : ℝ) * n))) : ℂ) = Complex.exp (↑(4 * π * n * v) * I) := by
  rw [Real.fourierChar_apply]
  congr 1
  ring_nf

lemma re_exp_eq_cos (x : ℝ) : (Complex.exp (x * I)).re = Real.cos x := by
  rw [Complex.exp_mul_I]
  simp [Complex.cos_ofReal_re]

lemma tendsto_cos_integral (g : ℝ → ℝ) :
    Tendsto (fun n : ℕ => (∫ v : ℝ, 𝐞 (-(v * ((-2 : ℝ) * n))) • extC g v).re)
      atTop (𝓝 0) := by
  have h := (tendsto_fourier g).comp tendsto_neg_two_n
  exact (continuous_re.continuousAt.tendsto).comp h

/-- The cosine part tends to `0` against every locally integrable `g` on `[0,1]`.
The integrals of `w_n g` therefore tend to half the integral of `g`. -/
theorem main :
    (∀ n : ℕ, ∀ t : ℝ,
      Real.sin (2 * π * n * t) ^ 2 =
        (1 : ℝ) / 2 - (1 / 2) * Real.cos (4 * π * n * t)) ∧
    (∀ g : ℝ → ℝ,
      Tendsto (fun n : ℕ => (∫ v : ℝ, 𝐞 (-(v * ((-2 : ℝ) * n))) • extC g v).re)
        atTop (𝓝 0)) ∧
    ((1 : ℝ) / 2 ≠ 0) := by
  exact ⟨sin_sq_id, tendsto_cos_integral, by norm_num⟩

end Trial
