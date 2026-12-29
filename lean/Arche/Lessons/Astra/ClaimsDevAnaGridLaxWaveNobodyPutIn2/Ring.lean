import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevAnaGridLaxWaveNobodyPutIn2.Ring
open MeasureTheory Set Real Filter Topology
noncomputable section

def v : Fin 4 → ℝ := ![1,0,-1,0]
def w (j : Fin 4) := v j - (1/2)*(v (j+1)-v (j-1))

theorem certificate : w = ![1,1,-1,-1] ∧ (∑ j, v j ^ 2) = 2 ∧ (∑ j, w j ^ 2) = 4 := by
  have e : w = ![1,1,-1,-1] := by
    funext j
    fin_cases j <;> norm_num [w,v,Fin.reduceFinMk]
  rw [e]
  norm_num [v, Fin.sum_univ_succ]

end
end Arche.Lessons.Astra.ClaimsDevAnaGridLaxWaveNobodyPutIn2.Ring
