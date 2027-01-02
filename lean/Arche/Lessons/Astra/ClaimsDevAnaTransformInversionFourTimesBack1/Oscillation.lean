import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaTransformInversionFourTimesBack1.Oscillation
open Real Filter Topology
noncomputable section

def kernel (s R : ℝ) : ℂ :=
  ∫ x : ℝ in -R..R, Complex.exp (2 * π * Complex.I * x * s)

lemma formula (s R : ℝ) (hs : s ≠ 0) :
    kernel s R = ↑(sin (2*π*R*s) / (π*s)) := by
  let c : ℂ := 2 * π * s * Complex.I
  have hc : c ≠ 0 := by
    unfold c
    exact mul_ne_zero (mul_ne_zero
      (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr pi_ne_zero))
      (Complex.ofReal_ne_zero.mpr hs)) Complex.I_ne_zero
  have e : (fun x : ℝ => Complex.exp (2 * π * Complex.I * x * s)) =
      fun x : ℝ => Complex.exp (c*x) := by
    funext x
    unfold c
    congr 1
    ring
  unfold kernel
  rw [e, integral_exp_mul_complex hc, Complex.ofReal_div, Complex.ofReal_sin,
      Complex.sin, div_eq_iff hc]
  unfold c
  push_cast
  have h := Complex.ofReal_ne_zero.mpr hs
  have hp := Complex.ofReal_ne_zero.mpr pi_ne_zero
  field_simp
  ring_nf
  simp [Complex.I_sq]
  ring

theorem certificate (s : ℝ) (hs : s ≠ 0) :
    (∀ R : ℝ, 0 < R → kernel s R = ↑(sin (2*π*R*s) / (π*s))) ∧
    ¬ ∃ L, Tendsto (kernel s) atTop (𝓝 L) := by
  refine ⟨fun R _ => formula s R hs, ?_⟩
  rintro ⟨L,hL⟩
  have h (x : ℝ) : L = (↑(sin x / (π*|s|)) : ℂ) := by
    have hp := abs_pos.mpr hs
    let r (n : ℕ) := ((n : ℝ) + x/(2*π))/|s|
    have ht : Tendsto r atTop atTop :=
      (tendsto_atTop_add_const_right atTop _ tendsto_natCast_atTop_atTop).atTop_div_const hp
    apply tendsto_nhds_unique (hL.comp ht)
    have ee : kernel s ∘ r = fun _ => (↑(sin x / (π*|s|)) : ℂ) := by
      funext n
      rw [Function.comp_apply,formula s _ hs]
      have a : 2*π*r n*|s| = x + n*(2*π) := by unfold r; field_simp; ring
      rw [← sin_add_nat_mul_two_pi x n, ← a]
      rcases lt_or_gt_of_ne hs with hn|hn
      · rw [abs_of_neg hn, mul_neg, sin_neg, mul_neg, neg_div_neg_eq]
      · rw [abs_of_pos hn]
    rw [ee]
    exact tendsto_const_nhds
  have eq := (h 0).symm.trans (h (π/2))
  have hp := abs_pos.mpr hs
  simp [pi_ne_zero,hp.ne'] at eq

end
end Arche.Lessons.Astra.ClaimsDevAnaTransformInversionFourTimesBack1.Oscillation

