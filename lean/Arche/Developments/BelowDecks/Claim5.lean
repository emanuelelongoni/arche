import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Geometry.Euclidean.Angle.Unoriented.RightAngle
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.BelowDecks.Claim5

open InnerProductGeometry
open scoped RealInnerProductSpace

/-- The angle with the tangent `5/49` lies between `5.8` and `5.9` degrees. -/
theorem arctan_bounds :
    5.8 * (Real.pi / 180) < Real.arctan (5 / 49) ∧ Real.arctan (5 / 49) < 5.9 * (Real.pi / 180) := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  constructor
  · set y := 5.8 * (Real.pi / 180) with hy
    have y0 : 0 < y := by positivity
    have y1 : y < 0.10123 := by rw [hy]; linarith
    have hs := Real.sin_lt y0
    have hc := Real.one_sub_sq_div_two_le_cos (x := y)
    have hc' : 0.9948 < Real.cos y := by nlinarith
    rw [← Real.arctan_tan (x := y) (by linarith) (by linarith)]
    refine Real.arctan_strictMono ?_
    rw [Real.tan_eq_sin_div_cos, div_lt_iff₀ (by linarith)]
    linarith
  · have h := Real.arctan_lt_self (x := 5 / 49) (by norm_num)
    linarith

/-- Claim m5. In any real vector space the ball minus the hand is `t² (c - q/2)`, and `s(t) = t² c'` with
`v(t) = 2 t c'` satisfies the equation of the fall that begins again, where `c' = c - q/2`. In any real
space with a scalar product, so in the plane, let `c` and `q`
be orthogonal with `|c| = 4.9` and `|q| = 1`. The tangent of the angle between `c` and `c'` is `5/49`,
`c'` is longer than `c`, and the angle lies between `5.8` and `5.9` degrees (`π/180` is one degree). -/
theorem certificate :
    (∀ {V : Type*} [AddCommGroup V] [Module ℝ V] (w c q : V),
      (∀ t : ℝ, (t • w + t ^ 2 • c) - (t • w + (t ^ 2 / 2) • q) = t ^ 2 • (c - (1 / 2 : ℝ) • q)) ∧
      ∀ (c' : V) (s v : ℝ → V), c' = c - (1 / 2 : ℝ) • q → (∀ t, s t = t ^ 2 • c') →
        (∀ t, v t = (2 * t) • c') → ∀ t h : ℝ, s (t + h) = s t + h • v t + s h) ∧
    (∀ {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (c q c' : V),
      ⟪c, q⟫ = 0 → ‖c‖ = 4.9 → ‖q‖ = 1 → c' = c - (1 / 2 : ℝ) • q →
        Real.tan (angle c c') = 5 / 49 ∧ ‖c‖ < ‖c'‖ ∧
          5.8 * (Real.pi / 180) < angle c c' ∧ angle c c' < 5.9 * (Real.pi / 180)) := by
  refine ⟨fun w c q => ⟨fun t => by module, ?_⟩, ?_⟩
  · intro c' s v _ hs hv t h
    rw [hs, hs, hs, hv]; module
  · rintro V _ _ c q _ h hc hq rfl
    have h' : ⟪c, (1 / 2 : ℝ) • q⟫ = 0 := by rw [real_inner_smul_right, h, mul_zero]
    have hn : ‖(1 / 2 : ℝ) • q‖ = 1 / 2 := by rw [norm_smul, hq]; norm_num
    have c0 : c ≠ 0 := by rw [← norm_pos_iff, hc]; norm_num
    have ha : angle c (c - (1 / 2 : ℝ) • q) = Real.arctan (5 / 49) := by
      rw [angle_sub_eq_arctan_of_inner_eq_zero h' c0, hn, hc]; norm_num
    rw [ha]
    refine ⟨Real.tan_arctan _, ?_, arctan_bounds⟩
    have e := norm_sub_sq_real c ((1 / 2 : ℝ) • q)
    rw [h', hn] at e
    refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
    rw [e]; norm_num

end Arche.Developments.BelowDecks.Claim5
