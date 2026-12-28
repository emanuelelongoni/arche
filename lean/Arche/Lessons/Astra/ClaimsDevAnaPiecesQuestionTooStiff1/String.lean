import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaPiecesQuestionTooStiff1.String
open MeasureTheory Set Filter
open scoped Topology
noncomputable section

-- By ana.pieces.string-exact (a), the calculated polygon is the chord
-- interpolant of the true solution on each of the four intervals.
def line (u : ℝ → ℝ) (a b x : ℝ) :=
  4 * (u b - u a) * (x - a) + u a

def polygon (u : ℝ → ℝ) (x : ℝ) :=
  if x < 1/4 then line u 0 (1/4) x
  else if x < 1/2 then line u (1/4) (1/2) x
  else if x < 3/4 then line u (1/2) (3/4) x
  else line u (3/4) 1 x

def evenLoad (x : ℝ) := (x - x^2) / 2

lemma slope (u : ℝ → ℝ) :
    (∫ x in (1/4 : ℝ)..1/2, deriv (polygon u) x) = u (1/2) - u (1/4) := by
  have he : EqOn (deriv (polygon u)) (fun _ => 4 * (u (1/2) - u (1/4))) (Ioo (1/4) (1/2)) := by
    intro x hx
    have hg : polygon u =ᶠ[𝓝 x] line u (1/4) (1/2) := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      simp only [polygon, ite_true, ite_false, not_lt.mpr hy.1.le, hy.2]
    rw [hg.deriv_eq]
    unfold line
    simp
  rw [intervalIntegral.integral_congr_Ioo_of_le (by norm_num) he,
    intervalIntegral.integral_const, smul_eq_mul]
  ring

private lemma piece (a b m d : ℝ) (hab : a < b)
    (h : EqOn (polygon evenLoad) (fun x => m*x+d) (Ioo a b)) :
    IntervalIntegrable (polygon evenLoad) volume a b ∧
    (∫ x in a..b, polygon evenLoad x) = m * ((b^2-a^2)/2) + (b-a)*d := by
  constructor
  · rw [← intervalIntegrable_congr_uIoo (g := polygon evenLoad) (f := fun x => m*x+d)
        (by rw [uIoo_of_lt hab]; exact h.symm)]
    exact (by fun_prop : Continuous (fun x : ℝ => m*x+d)).intervalIntegrable _ _
  · rw [intervalIntegral.integral_congr_Ioo_of_le hab.le h,
      intervalIntegral.integral_add ((by fun_prop : Continuous (fun x : ℝ => m*x)).intervalIntegrable a b)
        intervalIntegrable_const, intervalIntegral.integral_const_mul,
      integral_id, intervalIntegral.integral_const, smul_eq_mul]

lemma area : (∫ x in (0:ℝ)..1, polygon evenLoad x) = 5/64 := by
  obtain ⟨i₁, e₁⟩ := piece 0 (1/4) (3/8) 0 (by norm_num) (by
    intro x hx; simp only [polygon, ite_true, hx.2, line, evenLoad]; ring)
  obtain ⟨i₂, e₂⟩ := piece (1/4) (1/2) (1/8) (1/16) (by norm_num) (by
    intro x hx; simp only [polygon, ite_true, ite_false, not_lt.mpr hx.1.le, hx.2, line, evenLoad]; ring)
  obtain ⟨i₃, e₃⟩ := piece (1/2) (3/4) (-1/8) (3/16) (by norm_num) (by
    intro x hx
    simp only [polygon, ite_true, ite_false, show ¬ x < 1/4 by linarith [hx.1], not_lt.mpr hx.1.le, hx.2, line, evenLoad]
    ring)
  obtain ⟨i₄, e₄⟩ := piece (3/4) 1 (-3/8) (3/8) (by norm_num) (by
    intro x hx
    simp only [polygon, ite_false, show ¬ x < 1/4 by linarith [hx.1], show ¬ x < 1/2 by linarith [hx.1],
      not_lt.mpr hx.1.le, line, evenLoad]
    ring)
  rw [← intervalIntegral.integral_add_adjacent_intervals (i₁.trans i₂) (i₃.trans i₄),
    ← intervalIntegral.integral_add_adjacent_intervals i₁ i₂,
    ← intervalIntegral.integral_add_adjacent_intervals i₃ i₄, e₁, e₂, e₃, e₄]
  norm_num

theorem certificate :
    (∀ u : ℝ → ℝ, AbsolutelyContinuousOnInterval u 0 1 →
      polygon u (1/2) = u (1/2) ∧
      polygon u (1/4) + polygon u (3/4) = u (1/4) + u (3/4) ∧
      (∫ x in (1/4 : ℝ)..1/2, deriv (polygon u) x) = ∫ x in (1/4 : ℝ)..1/2, deriv u x) ∧
    (evenLoad 0 = 0 ∧ evenLoad 1 = 0 ∧ ∀ x, -deriv (deriv evenLoad) x = 1) ∧
    polygon evenLoad (1/3) ≠ evenLoad (1/3) ∧
    (∫ x in (0:ℝ)..1, polygon evenLoad x) ≠ (∫ x in (0:ℝ)..1, evenLoad x) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u hu
    have ha : AbsolutelyContinuousOnInterval u (1/4) (1/2) := hu.mono (by
      rw [uIcc_of_le (by norm_num : (1:ℝ)/4 ≤ 1/2), uIcc_of_le zero_le_one]
      exact Icc_subset_Icc (by norm_num) (by norm_num))
    rw [slope, ha.integral_deriv_eq_sub]
    norm_num [polygon, line]
  · have h : deriv evenLoad = fun x => (1 - 2*x)/2 := by
      ext x
      unfold evenLoad
      simp
    rw [h]
    norm_num [evenLoad]
  · norm_num [polygon, line, evenLoad]
  · rw [area]
    unfold evenLoad
    rw [intervalIntegral.integral_div, intervalIntegral.integral_sub
      ((show Continuous (fun x : ℝ => x) by fun_prop).intervalIntegrable 0 1)
      ((show Continuous (fun x : ℝ => x^2) by fun_prop).intervalIntegrable 0 1),
      integral_id, integral_pow]
    norm_num

end
end Arche.Lessons.Astra.ClaimsDevAnaPiecesQuestionTooStiff1.String
