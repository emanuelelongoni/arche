import Mathlib
open Filter Topology
namespace Arche.Lessons.Astra.ClaimsDevAnaComplexRemovableMendedByASquare1.Sine

open Real
noncomputable def f (x : ℝ) := x^2 * Real.sin (1/x)

theorem certificate :
    (¬ ∃ L : ℝ, Tendsto (fun x : ℝ => sin (1/x)) (𝓝[≠] 0) (𝓝 L)) ∧
    f 0 = 0 ∧ Differentiable ℝ f ∧ HasDerivAt f 0 0 ∧
    ∀ y : ℝ, 0 < y → ‖Complex.sin (1/(Complex.I*y))‖ =
      (Real.exp (1/y) - Real.exp (-1/y))/2 := by
  have d : HasDerivAt f 0 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    apply squeeze_zero_norm' _ (show Tendsto (fun x : ℝ => ‖x‖) (𝓝[≠] 0) (𝓝 0) by
      simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℝ)) (s := {0}ᶜ))).norm)
    filter_upwards [self_mem_nhdsWithin] with x hx
    have h : x ≠ 0 := hx
    simp only [f, zero_add, zero_pow (by decide : 2 ≠ 0), zero_mul, sub_zero, smul_eq_mul]
    rw [← mul_assoc, sq, inv_mul_cancel_left₀ h, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (abs_sin_le_one _)
  refine ⟨?_, by simp [f], ?_, d, ?_⟩
  · rintro ⟨L,h⟩
    have eq (t : ℝ) : sin t = L := by
      have ht : Tendsto (fun n : ℕ => t + n * (2 * π)) atTop atTop :=
        tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity))
      have hi := (tendsto_inv_atTop_nhdsGT_zero.comp ht).mono_right (nhdsGT_le_nhdsNE _)
      have hl := h.comp hi
      simp only [Function.comp_def, one_div, inv_inv, sin_add_nat_mul_two_pi] at hl
      exact tendsto_nhds_unique tendsto_const_nhds hl
    have := (eq 0).trans (eq (π/2)).symm
    simp at this
  · intro x
    by_cases h : x = 0
    · subst x; exact d.differentiableAt
    unfold f
    fun_prop
  · intro y hy
    have e : 1 / (Complex.I*y) * Complex.I = ((1/y:ℝ):ℂ) := by
      push_cast
      field_simp
    rw [Complex.sin, e]
    simp only [neg_mul, e, norm_div, Complex.norm_I, norm_mul, mul_one]
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_exp, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have h : 0 < 1/y := by positivity
    rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr (neg_le_self h.le))), neg_sub]
    simp [neg_div]

end Arche.Lessons.Astra.ClaimsDevAnaComplexRemovableMendedByASquare1.Sine
