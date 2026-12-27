import Mathlib
open Filter Topology
namespace Arche.Lessons.Astra.ClaimsDevAnaSpreadSegmentShadowOfACircle1.Shadow
open Complex
open scoped ComplexConjugate
theorem certificate (a t : ℝ) :
    let z := exp (a*I)
    let w := exp (t*I)
    ‖z-w‖ * ‖z-conj w‖ = 2 * |Real.cos t - Real.cos a| := by
  intro z w
  have eq : (z-w)*(z-conj w) = z * ((2*(Real.cos a - Real.cos t) : ℝ) : ℂ) := by
    have az : z + conj z = ((2*Real.cos a : ℝ) : ℂ) := by rw [add_conj];simp [z]
    have aw : w + conj w = ((2*Real.cos t : ℝ) : ℂ) := by rw [add_conj];simp [w]
    have u : z*conj z = 1 := by rw [mul_conj'];simp [z]
    have v : w*conj w = 1 := by rw [mul_conj'];simp [w]
    rw [mul_sub (2:ℝ),ofReal_sub,← az,← aw]
    linear_combination v - u
  rw [← norm_mul,eq,norm_mul,show ‖z‖ = 1 from norm_exp_ofReal_mul_I a,one_mul,
    norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),abs_sub_comm]
end Arche.Lessons.Astra.ClaimsDevAnaSpreadSegmentShadowOfACircle1.Shadow
