import Arche.Lessons.Astra.NtOscillation1.Landau

namespace Arche.Lessons.Astra.NtOscillation1.Mellin

open MeasureTheory Set Filter Complex ArithmeticFunction
noncomputable section

def err (a u : ℝ) := (Chebyshev.psi (Real.exp u) - Real.exp u) * Real.exp (-a*u)

private def mainTerm (s : ℂ) (u : ℝ) := (Chebyshev.psi (Real.exp u) : ℂ) * exp (-s*u)

private lemma integral {s : ℂ} (hs : 1 < s.re) :
    (∫ u in Ioi (0:ℝ), mainTerm s u) = -deriv riemannZeta s / (s*riemannZeta s) := by
  have inter (n : ℕ) : Finset.Icc 1 n = Finset.Ioc 0 n :=
    Finset.Icc_add_one_left_eq_Ioc 0 n
  have h := LSeries_eq_mul_integral_of_nonneg vonMangoldt zero_le_one hs (by
    refine Asymptotics.IsBigO.of_bound (Real.log 4 + 4) (.of_forall fun n => ?_)
    have eq : ∑ k ∈ Finset.Icc 1 n, vonMangoldt k = Chebyshev.psi n := by
      rw [Chebyshev.psi, Nat.floor_natCast, inter]
    rw [eq, Real.norm_eq_abs, abs_of_nonneg (Chebyshev.psi_nonneg _), Real.rpow_one,
      Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    exact Chebyshev.psi_le_const_mul_self (by positivity)) (fun _ => vonMangoldt_nonneg)
  have eq := LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs
  have s0 : s ≠ 0 := by rintro rfl; simp at hs; linarith
  rw [mul_comm s, ← div_div, ← eq, h, mul_div_cancel_left₀ _ s0]
  nth_rw 1 [← Real.exp_zero] -- lower endpoint of second integral
  rw [← integral_comp_exp_Ioi]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u _
  dsimp only
  rw [Complex.cpow_def_of_ne_zero (show (Real.exp u : ℂ) ≠ 0 by exact_mod_cast (Real.exp_pos u).ne'), ← ofReal_log (Real.exp_pos u).le,
    Real.log_exp, real_smul, ofReal_exp, inter]
  simp only [mainTerm, Chebyshev.psi, ofReal_sum]
  rw [mul_left_comm, ← exp_add]
  ring_nf

private lemma absolutely {s : ℂ} (hs : 1 < s.re) : IntegrableOn (mainTerm s) (Ioi 0) := by
  have hm := (Chebyshev.psi_mono.comp Real.exp_monotone).measurable
  refine ((integrableOn_exp_mul_Ioi (a := 1-s.re) (by linarith) 0).const_mul
    (Real.log 4 + 4)).mono' ?_ (.of_forall fun u => ?_)
  · unfold mainTerm
    exact ((Complex.measurable_ofReal.comp hm).aestronglyMeasurable).mul (by fun_prop)
  simp only [mainTerm, norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg
    (Chebyshev.psi_nonneg _), norm_exp, mul_re, neg_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
  rw [show (1-s.re)*u = u + -s.re*u by ring, Real.exp_add, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (Chebyshev.psi_le_const_mul_self (by positivity)) (by positivity)

theorem transform {a : ℝ} {z : ℂ} (hz : 1-a < z.re) :
    IntegrableOn (Landau.kernel (err a) z) (Ici 0) ∧
    Landau.laplace (err a) z =
      -deriv riemannZeta (z+a) / ((z+a)*riemannZeta (z+a)) - 1 / (z+a-1) := by
  have hs : 1 < (z+a).re := by simp; linarith
  have hn : (-((z+a)-1)).re < 0 := by simp at *; linarith
  have h := integrableOn_exp_mul_complex_Ioi hn 0
  have eq : Landau.kernel (err a) z =
      fun u => mainTerm (z+a) u - exp (-((z+a)-1)*u) := by
    funext u
    simp only [Landau.kernel, err, mainTerm, ofReal_mul, ofReal_sub, ofReal_exp, ofReal_neg]
    rw [mul_assoc, ← exp_add, sub_mul, ← exp_add]
    ring_nf
  unfold Landau.laplace
  rw [eq, IntegrableOn, Measure.restrict_congr_set Ioi_ae_eq_Ici.symm,
    integral_sub (absolutely hs) h, integral hs,
    integral_exp_mul_complex_Ioi hn]
  exact ⟨(absolutely hs).sub h, by rw [ofReal_zero, mul_zero, exp_zero, neg_div_neg_eq]⟩

end
end Arche.Lessons.Astra.NtOscillation1.Mellin
