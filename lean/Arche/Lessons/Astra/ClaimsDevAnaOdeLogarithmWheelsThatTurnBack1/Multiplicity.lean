import Arche.Lessons.Astra.ClaimsDevAnaOdeLogarithmWheelsThatTurnBack1.ComplexLog
import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevAnaOdeLogarithmWheelsThatTurnBack1.Multiplicity

open NormedSpace
open scoped Matrix.Norms.Operator
open Arche.Lessons.Operator.Diagonal (Diag)
abbrev M := Matrix (Fin 2) (Fin 2) ℝ
#check NormedSpace.exp_add_of_commute
#check NormedSpace.exp_mul_exp_neg_self
#check NormedSpace.exp_neg_mul_exp_self
#check NormedSpace.exp_units_conj
#check Commute.exp
#check Commute.exp_left
#check Commute.exp_right
#check Commute.smul_left
#check Commute.smul_right
#check Commute.nsmul_right
#check hasDerivAt_exp_smul_const
#check Set.Finite.isDiscrete
#check isPreconnected_range
#check NormedSpace.exp_zero
#check Set.infinite_range_of_injective
#check smul_left_injective
#check IsPreconnected.isDiscrete_iff_subsingleton
#check NormedSpace.exp_nsmul
#check NormedSpace.exp_continuous
#check NormedSpace.continuous_exp
