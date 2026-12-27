import Mathlib
open Filter Topology
namespace Arche.Lessons.Astra.ClaimsDevAnaLaplaceAbelHillFromTimes1.Height
open Real
theorem certificate :
    1.9 < 2*9.8/π^2 ∧ 2*9.8/π^2 < 2.1 := by
  rw [lt_div_iff₀ (by positivity),div_lt_iff₀ (by positivity)]
  constructor <;> nlinarith [pi_gt_d2,pi_lt_d2,pi_pos]
end Arche.Lessons.Astra.ClaimsDevAnaLaplaceAbelHillFromTimes1.Height
