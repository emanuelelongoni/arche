import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Tactic

/-! The derivative and the limit of the hyperbolic tangent, and the derivative of its inverse. -/

open Filter Topology Real

namespace Arche.Lessons.Mechanics.Tanh

lemma one_sub_sq (t : ℝ) : 1 - tanh t ^ 2 = (1 / cosh t) ^ 2 := by
  have := (cosh_pos t).ne'
  rw [tanh_eq_sinh_div_cosh]
  field_simp
  linarith [cosh_sq t]

lemma hasDerivAt (t : ℝ) : HasDerivAt tanh (1 - tanh t ^ 2) t := by
  have h := (hasDerivAt_sinh t).div (hasDerivAt_cosh t) (cosh_pos t).ne'
  have e : (fun s => sinh s / cosh s) = tanh := funext fun s => (tanh_eq_sinh_div_cosh s).symm
  have h' : HasDerivAt (fun s => sinh s / cosh s) _ t := h
  rw [e] at h'
  refine h'.congr_deriv ?_
  have := (cosh_pos t).ne'
  rw [tanh_eq_sinh_div_cosh]
  field_simp

lemma tendsto_atTop : Tendsto tanh atTop (𝓝 1) := by
  have h : Tendsto (fun t => 1 - exp (-t)) atTop (𝓝 1) := by
    simpa using (tendsto_exp_neg_atTop_nhds_zero).const_sub 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds (fun t => ?_)
    fun t => (tanh_lt_one t).le
  have c := cosh_pos t
  rw [tanh_eq_sinh_div_cosh, le_div_iff₀ c, ← cosh_sub_sinh]
  have : 0 < cosh t - sinh t := by rw [cosh_sub_sinh]; exact exp_pos _
  nlinarith [one_le_cosh t]

/-- The inverse function has the derivative `1/(1 - x²)`. -/
lemma hasDerivAt_artanh {x : ℝ} (hx : x ∈ Set.Ioo (-1) 1) :
    HasDerivAt artanh (1 / (1 - x ^ 2)) x := by
  have h1 : 0 < 1 + x := by linarith [hx.1]
  have h2 : 0 < 1 - x := by linarith [hx.2]
  have d := ((((hasDerivAt_id' x).const_add 1).fun_div ((hasDerivAt_id' x).const_sub 1)
    h2.ne').log (div_pos h1 h2).ne').const_mul (1 / 2)
  have e : (fun x => 1 / 2 * log ((1 + x) / (1 - x))) =ᶠ[𝓝 x] artanh := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact (artanh_eq_half_log ⟨hy.1.le, hy.2.le⟩).symm
  refine (d.congr_of_eventuallyEq e.symm).congr_deriv ?_
  rw [show 1 - x ^ 2 = (1 + x) * (1 - x) by ring]
  field_simp
  ring

end Arche.Lessons.Mechanics.Tanh
