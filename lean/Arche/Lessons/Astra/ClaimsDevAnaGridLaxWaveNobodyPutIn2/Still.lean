import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaGridLaxWaveNobodyPutIn2.Still

open MeasureTheory Set Filter Topology
open scoped Real
noncomputable section

abbrev R := AddCircle (2*π)
local instance : Fact (0 < 2*π) := ⟨by positivity⟩
abbrev μ : Measure R := AddCircle.haarAddCircle
abbrev X := Lp ℂ 2 μ

def E (t : ℝ) : X →L[ℂ] X :=
  (Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_add_right μ (-(t : R)))).toContinuousLinearMap

def S (_ : ℝ) : X →L[ℂ] X := 1

#check Lp.compMeasurePreserving_comp_apply
#check Lp.compMeasurePreserving_id_apply
#check Lp.toLp_compMeasurePreserving
#check ContinuousMap.toLp_injective
#check ContinuousMap.coeFn_toLp
#check Continuous.ae_eq_iff_eq
#check Dense.equalizer
#check dist_le_range_sum_dist
#check tendsto_const_div_atTop_nhds_zero_nat
#check Continuous.compMeasurePreservingLp
#check AddCircle.norm_coe_eq_abs_iff
