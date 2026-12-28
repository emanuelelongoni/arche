import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

namespace Arche.Lessons.Astra.ClaimsDevProbLineNestedFivePoints1.Fisher
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

def pdf13 (x : ℝ) := 2 / (π * √(3*x) * (1+x/3)^2)
def pdf26 (x : ℝ) := (1+x/3)⁻¹ ^ 4

private def cdf13 (x : ℝ) := 2 / π * (arctan (√(x/3)) + √(x/3) / (1+x/3))

private lemma deriv13 (x : ℝ) (hx : 0 < x) : HasDerivAt cdf13 (pdf13 x) x := by
  have t : HasDerivAt (fun y : ℝ => y/3) (1/3) x := (hasDerivAt_id' x).div_const 3
  have r := t.sqrt (by dsimp; positivity)
  have e : √(3*x) = 3 * √(x/3) := by
    rw [sqrt_eq_iff_eq_sq (by positivity) (by positivity), mul_pow, sq_sqrt (by positivity)]
    ring
  unfold cdf13
  convert (r.arctan.add (r.div (t.const_add 1) (by dsimp; positivity))).const_mul (2/π) using 1
  dsimp [pdf13]
  rw [e, sq_sqrt (by positivity)]
  field_simp
  nlinarith [sq_sqrt (show 0 ≤ x/3 by positivity)]

private lemma scaled : Tendsto (fun x : ℝ => x/3) atTop atTop :=
  tendsto_id.atTop_div_const (by norm_num)

private lemma limit13 : Tendsto cdf13 atTop (𝓝 1) := by
  have r : Tendsto (fun x : ℝ => √(x/3)) atTop atTop := tendsto_sqrt_atTop.comp scaled
  have a := (tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atTop).comp r
  have b : Tendsto (fun x : ℝ => √(x/3)/(1+x/3)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_inv_atTop_zero.comp r) ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with x hx
      positivity
    · filter_upwards [eventually_gt_atTop 0] with x hx
      change √(x/3)/(1+x/3) ≤ (√(x/3))⁻¹
      rw [← one_div, div_le_div_iff₀ (by positivity) (by positivity),
        mul_self_sqrt (by positivity)]
      linarith
  have h := (a.add b).const_mul (2/π)
  rw [add_zero, show 2 / π * (π / 2) = 1 by field_simp] at h
  exact h

theorem tail13 (x : ℝ) (hx : 0 < x) :
    (∫ t in Set.Ioi x, pdf13 t) =
      1 - 2 / π * (arctan (√(x/3)) + √(x/3) / (1+x/3)) := by
  apply integral_Ioi_of_hasDerivAt_of_nonneg' (g := cdf13) _ _ limit13
  · exact fun t ht => deriv13 t (hx.trans_le ht)
  · intro t ht
    have := hx.trans ht
    unfold pdf13
    positivity

private lemma deriv26 (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => -((1+t/3)⁻¹ ^ 3)) (pdf26 x) x := by
  have t : HasDerivAt (fun y : ℝ => y/3) (1/3) x := (hasDerivAt_id' x).div_const 3
  convert (((t.const_add 1).inv (by dsimp; positivity)).pow 3).neg using 1
  dsimp [pdf26]
  field_simp

theorem tail26 (x : ℝ) (hx : 0 < x) :
    (∫ t in Set.Ioi x, pdf26 t) = (1+x/3)⁻¹ ^ 3 := by
  have u : Tendsto (fun y : ℝ => 1+y/3) atTop atTop :=
    tendsto_atTop_add_const_left _ _ scaled
  have lim : Tendsto (fun t : ℝ => -((1+t/3)⁻¹ ^ 3)) atTop (𝓝 0) := by
    simpa using ((tendsto_inv_atTop_zero.comp u).pow 3).neg
  have h := integral_Ioi_of_hasDerivAt_of_nonneg' (a := x) (g' := pdf26)
    (fun t ht => deriv26 t (hx.trans_le ht)) (fun t _ => by unfold pdf26; positivity) lim
  simpa using h

end
end Arche.Lessons.Astra.ClaimsDevProbLineNestedFivePoints1.Fisher
