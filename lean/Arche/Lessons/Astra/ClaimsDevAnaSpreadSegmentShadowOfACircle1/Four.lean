import Mathlib
open Filter Topology
namespace Arche.Lessons.Astra.ClaimsDevAnaSpreadSegmentShadowOfACircle1.Four
open Real
theorem certificate {x : ℝ} (h : 0 < x) (u : x < 1) :
    1/(1+x) + 1/(2*x) - 1/(1-x) = 0 ↔ x = 1/√5 := by
  have p := sub_pos.mpr u
  have r : 0 < √5 := by positivity
  have q : (1/√5)^2 = (1:ℝ)/5 := by rw [div_pow,Real.sq_sqrt (by norm_num),one_pow]
  rw [← sq_eq_sq₀ h.le (by positivity : 0 ≤ 1/√5),q]
  field_simp
  constructor <;> intro e <;> nlinarith
end Arche.Lessons.Astra.ClaimsDevAnaSpreadSegmentShadowOfACircle1.Four
