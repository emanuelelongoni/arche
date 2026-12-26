import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

namespace Arche.Lessons.Astra.AnaIntegrateAnalysis3.Quarter

open MeasureTheory Set Real
open scoped ENNReal

noncomputable def f (x y : ℝ) := (x ^ 2 - y ^ 2) / (x ^ 2 + y ^ 2) ^ 2

#check integral_one_div_one_add_sq
#check integral_integral_swap
#check intervalIntegrable_inv_iff
#check intervalIntegrable_iff_integrableOn_Ioc_of_le
#check lintegral_lintegral
#check HasFiniteIntegral
#check Real.enorm_eq_ofReal
#check ofReal_norm_eq_enorm
#check setIntegral_congr_fun
#check setLIntegral_const
#check setLIntegral_mono_set
#check Integrable.const_mul
#check arctan_one
#check intervalIntegral.integral_of_le
#check HasDerivAt.div
#check HasDerivAt.pow
