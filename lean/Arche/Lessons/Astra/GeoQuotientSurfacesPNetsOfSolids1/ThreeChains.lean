import Mathlib

set_option autoImplicit false
noncomputable section

namespace Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.ThreeChains

open Filter Topology Polynomial
#check Polynomial.funext
#check Polynomial.eq_of_infinite_eval_eq
#check Polynomial.eq_zero_of_infinite_isRoot
#check Polynomial.finsetSum_coeff
#check Polynomial.coeff_C_mul_X_pow
#check Polynomial.coeff_sum
#check Set.infinite_of_mem_nhds
#check IsPrimitiveRoot.pow_inj
#check IsPrimitiveRoot.pow_eq_pow_iff_modEq
#check IsPrimitiveRoot.pow
#check IsPrimitiveRoot.pow_of_dvd
#check IsProperMap.isQuotientMap
#check isProperMap_iff_isCompact_preimage
#check Metric.isBounded_iff_subset_closedBall
#check Metric.isBounded_iff_forall_norm_le
#check IsClosed.isCompact_of_isBounded
#check Complex.sq_sqrt
#check IsOpenMap.prodMap
#check Polynomial.isOpenMap
#check Complex.isOpenMap_pow
#check tendsto_nhds_unique
#check eventually_nhds_prod_iff
#check IsGreatest

