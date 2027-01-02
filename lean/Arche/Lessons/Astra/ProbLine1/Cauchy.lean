import Arche.Lessons.Astra.ProbLine1.Shared

open MeasureTheory Real
namespace Arche.Lessons.Astra.ProbLine1.Cauchy

noncomputable def pdf (k : ℕ) (t : ℝ) : ℝ :=
  Real.Gamma (((k:ℝ)+1)/2) / (Real.sqrt (Real.pi*k) * Real.Gamma ((k:ℝ)/2)) *
    (1+t^2/(k:ℝ)) ^ (-(((k:ℝ)+1)/2))

/-- The first absolute moment already diverges on t > 1, by comparison with 1/t. -/
theorem cauchy (h : Shared.student 1 = volume.withDensity (fun t => ENNReal.ofReal (pdf 1 t))) :
    (∀ t, pdf 1 t = 1/(Real.pi*(1+t^2))) ∧ ¬ Integrable id (Shared.student 1) := by
  have eq (t : ℝ) : pdf 1 t = 1/(Real.pi*(1+t^2)) := by
    rw [pdf, Nat.cast_one, show ((1:ℝ)+1)/2 = 1 by norm_num,
      Real.Gamma_one, mul_one, Real.Gamma_one_half_eq, Real.mul_self_sqrt Real.pi_pos.le,
      div_one, Real.rpow_neg_one]
    simp [mul_comm]
  refine ⟨eq, ?_⟩
  simp_rw [h, eq]
  rw [integrable_withDensity_iff (by fun_prop)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  intro hi
  apply not_integrableOn_Ioi_inv (a := 1)
  apply ((hi.const_mul (2 * Real.pi)).restrict).mono' (by fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  change 1 < t at ht
  have ht' : 0 < t := by linarith
  rw [Real.norm_eq_abs, abs_of_pos (by positivity), id_eq,
    ENNReal.toReal_ofReal (by positivity)]
  field_simp
  nlinarith

end Arche.Lessons.Astra.ProbLine1.Cauchy
