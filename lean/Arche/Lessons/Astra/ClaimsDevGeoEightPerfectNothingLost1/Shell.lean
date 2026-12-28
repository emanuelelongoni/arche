import Arche.Lessons.Astra.ClaimsDevGeoEightPerfectNothingLost1.Mean
import Arche.Lessons.ModularForms.E8

set_option autoImplicit false
namespace Arche.Lessons.Astra.ClaimsDevGeoEightPerfectNothingLost1.Shell
noncomputable section

open Shared Matrix Filter Topology
open Arche.Lessons.ModularForms (E8.e8)
open Arche.Lessons.ModularForms.Poisson (r y)
open Arche.Lessons.ModularForms.ThetaInversion
open scoped FourierTransform RealInnerProductSpace
abbrev I := Fin 8
abbrev Z := I → ℤ

#check Complex.reCLM.hasSum
#check Complex.re_tsum
#check Summable.tsum_pos
#check Summable.le_tsum
#check IsLocalMax.hasDerivAt_eq_zero
#check IsLocalMin.hasDerivAt_eq_zero
#check Matrix.nonsing_inv_mul
#check Matrix.mul_nonsing_inv
#check ArithmeticFunction.sigma_pos
#check Real.sqrt_lt_sqrt
#check WithLp.toLp_eq_zero
#check PiLp.norm_sq_eq_of_L2
#check Real.sq_sqrt

end
end Arche.Lessons.Astra.ClaimsDevGeoEightPerfectNothingLost1.Shell
