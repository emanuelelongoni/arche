import Arche.Lessons.Astra.ProbLine1.Shared

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal
namespace Arche.Lessons.Astra.ProbLine1.Chi
open Shared
noncomputable section

#check map_pi_eq_stdGaussian
#check measurePreserving_piFinSuccAbove
#check Measure.map_prod_map
#check Measure.prod_map_map
#check measurePreserving_eval
#check Measure.conv
#check Measure.conv_dirac_zero
#check Measure.ext_of_lintegral
#check Measure.map_const
#check Measure.ext_of_integral_eq
#check lintegral_neg_eq_self
#check setLIntegral_neg_eq_self
#check lintegral_comp_neg
#check restrict_Ici_eq_restrict_Ioi
#check restrict_Iic_eq_restrict_Iio
#check Real.Gamma_one_half_eq
#check Real.rpow_neg
#check Real.sqrt_eq_rpow
#check Real.sqrt_sq_eq_abs
#check Real.sqrt_div
#check Real.sq_sqrt
#check withDensity_smul
#check withDensity_congr_ae
#check lconvolution_def
#check MeasurableEquiv.piFinSuccAbove_apply
#check measurePreserving_neg
#check lintegral_indicator
#check lintegral_withDensity_eq_lintegral_mul
#check lintegral_add_compl
#check integrable_map_measure
#check MeasurePreserving.integral_comp
