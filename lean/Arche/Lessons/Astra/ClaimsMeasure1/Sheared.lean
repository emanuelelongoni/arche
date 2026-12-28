import Mathlib
set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsMeasure1.Sheared
open Set MeasureTheory Metric Real
noncomputable section

#check WithLp.linearEquiv
#check PiLp.continuousLinearEquiv
#check PiLp.volume_preserving_toLp
#check InnerProductSpace.volume_closedBall_of_dim_even
#check EuclideanSpace.norm_sq_eq
#check EuclideanSpace.norm_eq
#check PiLp.norm_sq_eq_of_L2
#check MeasurePreserving.measure_preimage
#check Homeomorph.isCompact_preimage
#check LinearMap.det_coe_toLinearMap
#check LinearEquiv.isUnit_det
#check LinearEquiv.det_coe_symm_mul_det
#check Matrix.mulVecLin_apply
#check Matrix.mulVec
