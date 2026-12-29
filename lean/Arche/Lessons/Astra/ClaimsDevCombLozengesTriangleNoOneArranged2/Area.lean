import Mathlib

open MeasureTheory Real Set
open scoped BigOperators

namespace Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged2.Area

noncomputable section

def corner (r : ℝ) : Fin 6 → ℝ × ℝ :=
  ![(r,r/sqrt 3), (0,2*r/sqrt 3), (-r,r/sqrt 3),
    (-r,-r/sqrt 3), (0,-2*r/sqrt 3), (r,-r/sqrt 3)]

def twiceTriangle (p q : ℝ × ℝ) : ℝ := p.1*q.2 - p.2*q.1

def hexArea (r : ℝ) : ℝ :=
  (∑ i : Fin 6, twiceTriangle (corner r i) (corner r (i+1))) / 2

def diskArea (r : ℝ) : ℝ := (volume (Metric.closedBall (0 : ℂ) r)).toReal

private theorem hex_area (r : ℝ) : hexArea r = 2*sqrt 3*r^2 := by
  have hp : (0 : ℝ) < sqrt 3 := by positivity
  have hsq : (sqrt (3 : ℝ))^2 = 3 := sq_sqrt (by norm_num)
  unfold hexArea
  rw [Fin.sum_univ_six]
  norm_num [corner, twiceTriangle, Fin.reduceAdd]
  field_simp [ne_of_gt hp]
  nlinarith [congrArg (fun x : ℝ => x * r^2) hsq]

private theorem disk_area (r : ℝ) (hr : 0 < r) : diskArea r = π*r^2 := by
  rw [diskArea, Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr.le]
  change r^2 * π = π * r^2
  exact mul_comm _ _

theorem how_much_is_quiet (r : ℝ) (hr : 0 < r) :
    hexArea r = 2*sqrt 3*r^2 ∧ diskArea r = π*r^2 ∧
    round (100 * ((hexArea r - diskArea r) / hexArea r)) = 9 := by
  refine ⟨hex_area r, disk_area r hr, ?_⟩
  have hp : (0 : ℝ) < sqrt 3 := by positivity
  have e : (2*sqrt 3*r^2-π*r^2)/(2*sqrt 3*r^2) = 1 - π/(2*sqrt 3) := by
    field_simp [ne_of_gt hr, ne_of_gt hp]
  rw [hex_area, disk_area r hr, e, round_eq_iff]
  have hs : (sqrt (3 : ℝ))^2 = 3 := sq_sqrt (by norm_num)
  have hlo : (1.732 : ℝ) < sqrt 3 := by
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show (0 : ℝ) ≤ 1.732 + sqrt 3 by positivity)]
  have hhi : sqrt (3 : ℝ) < 1.733 := by
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show (0 : ℝ) ≤ sqrt 3 + 1.733 by positivity)]
  have hd : (0 : ℝ) < 2*sqrt 3 := by positivity
  have h₁ : π/(2*sqrt 3) < 0.915 := (div_lt_iff₀ hd).mpr (by linarith [pi_lt_d4])
  have h₂ : (0.905 : ℝ) < π/(2*sqrt 3) := (lt_div_iff₀ hd).mpr (by linarith [pi_gt_d4])
  constructor <;> norm_num <;> linarith

end

end Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged2.Area
