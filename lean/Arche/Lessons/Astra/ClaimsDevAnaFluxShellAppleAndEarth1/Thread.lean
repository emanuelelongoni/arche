import Mathlib

noncomputable section
open Real
namespace Arche.Lessons.Astra.ClaimsDevAnaFluxShellAppleAndEarth1.Thread
set_option autoImplicit false

open Set Filter MeasureTheory
open scoped Topology

private def primitive (r z : ℝ) := z / √(r^2 + z^2) / r

private theorem limit (r : ℝ) :
    Tendsto (primitive r) atTop (𝓝 (1/r)) := by
  have h : Tendsto (fun z : ℝ => (r/z)^2 + 1) atTop (𝓝 1) := by
    simpa using (((tendsto_const_nhds (x := r)).div_atTop tendsto_id).pow 2).add_const 1
  have h' : Tendsto (fun z : ℝ => 1 / √((r/z)^2 + 1) / r) atTop (𝓝 (1/r)) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ)) |>.div h.sqrt (by simp)).div_const r
  apply h'.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with z hz
  dsimp [primitive]
  rw [show (r/z)^2 + 1 = (r^2 + z^2) / z^2 by field_simp,
    sqrt_div (by positivity), sqrt_sq hz.le, div_div_eq_mul_div, one_mul]

theorem certificate (L r : ℝ) (hr : 0 < r) :
    L * (∫ z : ℝ, r / (r^2 + z^2)^(3/2 : ℝ)) = 2*L/r := by
  let f := fun z : ℝ => r / (r^2 + z^2)^(3/2 : ℝ)
  have der (z : ℝ) (_ : z ∈ Ici 0) : HasDerivAt (primitive r) (f z) z := by
    have hz : 0 < r^2 + z^2 := by positivity
    have hd := ((hasDerivAt_id' z).div
      ((((hasDerivAt_id' z).pow 2).const_add (r^2)).sqrt hz.ne')
      (sqrt_pos_of_pos hz).ne').div_const r
    convert hd using 1
    all_goals try rfl
    have p : (r^2+z^2)^(3/2 : ℝ) = √(r^2+z^2)^3 := by
      rw [sqrt_eq_rpow, ← rpow_mul_natCast hz.le]
      norm_num
    simp only [f, p, Pi.pow_apply]
    have := sqrt_pos_of_pos hz
    field_simp
    norm_num
    nlinarith [sq_sqrt hz.le]
  have hi := integral_Ioi_of_hasDerivAt_of_nonneg' der
    (by intro z _; unfold f; positivity) (limit r)
  have eq := integral_comp_abs (f := f)
  rw [hi] at eq
  simp only [f, sq_abs, primitive, zero_div, sub_zero] at eq
  rw [eq]
  ring

end Arche.Lessons.Astra.ClaimsDevAnaFluxShellAppleAndEarth1.Thread
