import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevAnaPiecesBestRopeWithOneCorner2.Cea
open MeasureTheory Set Real Filter Topology
noncomputable section

theorem certificate {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (a : H →ₗ[ℝ] H →ₗ[ℝ] ℝ)
    (lo : ∀ x, 2*‖x‖^2 ≤ a x x)
    (hi : ∀ x y, |a x y| ≤ 8*‖x‖*‖y‖)
    (V : Submodule ℝ H) (u w v : H) (hw : w ∈ V) (hv : v ∈ V)
    (orth : ∀ x ∈ V, a (u-w) x = 0) (d : ‖u-v‖ = 0.1) :
    ‖u-w‖ ≤ 0.4 ∧ ((∀ x y, a x y = a y x) → ‖u-w‖ ≤ 0.2) := by
  have h := orth (v-w) (V.sub_mem hv hw)
  have e : a (u-w) (u-v) = a (u-w) (u-w) := by
    rw [show u-v = (u-w)-(v-w) by abel, map_sub, h, sub_zero]
  constructor
  · have b := (le_abs_self _).trans (hi (u-w) (u-v))
    rw [e,d] at b
    nlinarith [lo (u-w)]
  · intro symm
    have b := (le_abs_self _).trans (hi (u-v) (u-v))
    rw [d, show u-v = (u-w)-(v-w) by abel, map_sub a, LinearMap.sub_apply,
      map_sub (a (u-w)), map_sub (a (v-w)), symm (v-w) (u-w), h] at b
    nlinarith [lo (u-w),lo (v-w)]

end
end Arche.Lessons.Astra.ClaimsDevAnaPiecesBestRopeWithOneCorner2.Cea
