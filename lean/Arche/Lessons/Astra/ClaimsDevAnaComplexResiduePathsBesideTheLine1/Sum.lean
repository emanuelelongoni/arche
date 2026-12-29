import Arche.Lessons.Astra.ClaimsDevAnaTransformPoissonAlmostTen1.Corner

namespace Arche.Lessons.Astra.ClaimsDevAnaComplexResiduePathsBesideTheLine1.Sum

open Filter Complex
open scoped Topology Real
open Arche.Lessons.Astra.ClaimsDevAnaTransformPoissonAlmostTen1

/-- Simple principal part with a holomorphic remainder, including when f vanishes. -/
lemma residue (n : ℤ) (f : ℂ → ℂ) (hf : AnalyticAt ℂ f n) :
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H n ∧ ∀ᶠ z in 𝓝[≠] (n : ℂ),
      f z * π * cot (π * z) = f n * (z - n)⁻¹ + H z := by
  let g : ℂ → ℂ := fun z => sin (π * z)
  have hg : AnalyticAt ℂ g n := by unfold g; fun_prop
  have h0 : g n = 0 := by unfold g; rw [mul_comm, sin_int_mul_pi]
  have hcos : cos (π * (n : ℂ)) ≠ 0 := by
    intro h
    have h' := cos_sq_add_sin_sq (π * (n : ℂ))
    unfold g at h0
    simp [h, h0] at h'
  have hd : dslope g n n = cos (π * (n : ℂ)) * π := by
    rw [dslope_same]
    simpa [g] using (((hasDerivAt_id' (n : ℂ)).const_mul (π : ℂ)).csin.deriv)
  have hn : dslope g n n ≠ 0 := by rw [hd]; exact mul_ne_zero hcos (by exact_mod_cast Real.pi_ne_zero)
  let F : ℂ → ℂ := fun z => f z * π * cos (π * z) / dslope g n z
  have hF : AnalyticAt ℂ F n :=
    ((hf.mul analyticAt_const).mul (by fun_prop)).div (hg.dslope n) hn
  have hn' : F n = f n := by
    unfold F
    rw [hd]
    have hp : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp
  refine ⟨dslope F n, hF.dslope _, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hzn := sub_ne_zero.mpr (show z ≠ (n : ℂ) from hz)
  have eq := sub_smul_dslope g n z
  rw [smul_eq_mul, h0, sub_zero] at eq
  have key := sub_smul_dslope F n z
  rw [smul_eq_mul, hn'] at key
  rw [cot_eq_cos_div_sin]
  change f z * π * (cos (π * z) / g z) = _
  rw [← eq, mul_comm (z - n) (dslope g n z), div_mul_eq_div_div, ← mul_div_assoc, ← mul_div_assoc]
  change F z / (z - n) = _
  rw [← sub_add_cancel (F z) (f n), ← key]
  field_simp
  ring

theorem certificate :
    (∀ (n : ℤ) (f : ℂ → ℂ), AnalyticAt ℂ f n →
      ∃ H : ℂ → ℂ, AnalyticAt ℂ H n ∧ ∀ᶠ z in 𝓝[≠] (n : ℂ),
        f z * π * cot (π * z) = f n * (z - n)⁻¹ + H z) ∧
    HasSum (fun n : ℤ => 1 / ((n : ℝ)^2 + 1))
      (π * (Real.exp π + Real.exp (-π)) / (Real.exp π - Real.exp (-π))) := by
  refine ⟨residue, ?_⟩
  have h := (Corner.certificate.1 1 zero_lt_one).2.2
  simp only [one_pow, div_one, mul_one, Corner.coth, Real.cosh_eq, Real.sinh_eq] at h
  rw [mul_div_assoc, ← div_div_div_cancel_right₀ (two_ne_zero : (2 : ℝ) ≠ 0)]
  exact h

end Arche.Lessons.Astra.ClaimsDevAnaComplexResiduePathsBesideTheLine1.Sum
