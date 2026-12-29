import Arche.Lessons.Astra.ProbLine1.Chi
import Arche.Lessons.Astra.ProbLine1.Cauchy

open ProbabilityTheory Real
namespace Arche.Lessons.Astra.ProbLine1.Kernel

/-- Step 2. At a positive square length q, extract the Student density.
The remaining q dependence is a normalized gamma density. -/
theorem factor (k : ℕ) (hk : 0 < k) (t q : ℝ) (hq : 0 < q) :
    gammaPDF ((k:ℝ)/2) (1/2) q *
      (ENNReal.ofReal (Real.sqrt (q/k)) * gaussianPDF 0 1 (Real.sqrt (q/k)*t)) =
    ENNReal.ofReal (Cauchy.pdf k t) * gammaPDF (((k:ℝ)+1)/2) ((1+t^2/k)/2) q := by
  have kn : 0 < (k : ℝ) := by exact_mod_cast hk
  have hg := Real.Gamma_pos_of_pos (by positivity : 0 < (k:ℝ)/2)
  have hg' := Real.Gamma_pos_of_pos (by positivity : 0 < ((k:ℝ)+1)/2)
  have ha : 0 < 1 + t^2/(k:ℝ) := by positivity
  rw [gammaPDF_of_nonneg hq.le,gammaPDF_of_nonneg hq.le,gaussianPDF,Cauchy.pdf,
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ Real.sqrt (q/k)),
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have qp : q ^ (((k:ℝ)+1)/2 - 1) = q ^ ((k:ℝ)/2 - 1) * Real.sqrt q := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_add hq]
    ring_nf
  have cp : ((1+t^2/(k:ℝ))/2)^(((k:ℝ)+1)/2) =
      (1+t^2/(k:ℝ))^(((k:ℝ)+1)/2) * (1/2:ℝ)^((k:ℝ)/2) / Real.sqrt 2 := by
    rw [Real.div_rpow ha.le (by norm_num),Real.div_rpow (by norm_num : (0:ℝ) ≤ 1) (by norm_num),
      Real.one_rpow, show ((k:ℝ)+1)/2 = (k:ℝ)/2 + 1/2 by ring,
      Real.rpow_add (by norm_num : (0:ℝ)<2),← Real.sqrt_eq_rpow]
    ring
  simp only [gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero]
  rw [mul_pow,Real.sq_sqrt (by positivity),qp,cp,Real.rpow_neg ha.le,
    Real.sqrt_div hq.le,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_mul Real.pi_pos.le,
    show -((1+t^2/(k:ℝ))/2*q) = -(1/2*q) + -(q/k*t^2)/2 by ring,Real.exp_add]
  field_simp

end Arche.Lessons.Astra.ProbLine1.Kernel
