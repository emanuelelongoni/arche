import Arche.Lessons.Astra.ClaimsDevGeoEightPerfectNothingLost1.Shared
import Arche.Lessons.ModularForms.E8
open MeasureTheory Matrix Complex UnitAddTorus Set
open scoped FourierTransform Real RealInnerProductSpace
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevGeoEightPerfectNothingLost1.Poisson
open Shared
open Arche.Lessons.ModularForms
open Arche.Lessons.ModularForms.Poisson
set_option autoImplicit false
variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {C : ℝ} {f : E n → ℂ}

#check Real.fourier_eq'
#check Real.rpow_le_rpow
#check Real.mul_rpow
#check Real.rpow_neg
#check integral_const
#check PiLp.volume_preserving_toLp
#check PiLp.inner_apply
#check PiLp.continuous_toLp
#check Integrable.comp_measurePreserving
#check Matrix.mulVec_sub
#check Matrix.mulVec_add
#check Real.volume_pi_Ioc
#check hasSum_integral_iUnion
#check MeasurePreserving.integral_comp
#check presA
#check cube_bound
#check UnitAddTorus.mFourierCoeff_eq_integral
#check Complex.norm_exp_ofReal_mul_I
#check Real.fourierIntegral_convergent_iff
#check MeasurableEmbedding.comp
#check integrable_one_add_norm
#check continuousOn_tsum
#check summable_of_nonneg_of_le
#check Summable.of_norm_bounded
#check Summable.of_nonneg_of_le
#check Matrix.det_nonsing_inv
#check Torus.series

