import Mathlib
import Arche.Lessons.Control.Continuation
import Arche.Lessons.Mechanics.Tanh

namespace Arche.Lessons.Astra.ClaimsDevPhysForceDragFourAgainstOne2.Length

open Real Filter Set Arche.Lessons.Control.Continuation
open scoped Topology
noncomputable section

def rate (v : ℝ) := 10 * (1 - v^2 / 20^2)
def speed (t : ℝ) := 20 * tanh (t / 2)
def way (t : ℝ) := 40 * log (cosh (t / 2))

lemma equilibrium (T : ℝ) : Sol rate 20 T (fun _ => 20) := by
  refine ⟨rfl, fun t _ => ?_⟩
  simpa [rate] using (hasDerivAt_const t (20 : ℝ)).hasDerivWithinAt (s := Icc 0 T)

lemma rest (T : ℝ) : Sol rate 0 T speed := by
  refine ⟨by simp [speed], fun t _ => ?_⟩
  have d := ((Arche.Lessons.Mechanics.Tanh.hasDerivAt (t/2)).comp t
    ((hasDerivAt_id' t).div_const 2)).const_mul 20
  refine (d.congr_deriv ?_).hasDerivWithinAt
  unfold speed rate
  ring

lemma distance (t : ℝ) : HasDerivAt way (speed t) t := by
  have d := (((hasDerivAt_cosh (t/2)).comp t ((hasDerivAt_id' t).div_const 2)).log
    (cosh_pos (t/2)).ne').const_mul 40
  refine d.congr_deriv ?_
  simp only [Function.comp_apply, speed, tanh_eq_sinh_div_cosh]
  ring

lemma delay : Tendsto (fun t => way t - 20 * (t - 2 * log 2)) atTop (𝓝 0) := by
  have h : Tendsto (fun t => 1 + exp (-t)) atTop (𝓝 1) := by
    simpa using tendsto_exp_neg_atTop_nhds_zero.const_add 1
  have lim := (h.log one_ne_zero).const_mul 40
  rw [log_one, mul_zero] at lim
  refine lim.congr' (.of_forall fun t => ?_)
  have eq : cosh (t / 2) = exp (t / 2) * (1 + exp (-t)) / 2 := by
    rw [cosh_eq, mul_add, mul_one, ← exp_add, show t/2 + -t = -(t/2) by ring]
  change 40 * log (1 + exp (-t)) = way t - 20 * (t - 2 * log 2)
  rw [way, eq, Real.log_div (by positivity) (by norm_num),
    Real.log_mul (by positivity) (by positivity), Real.log_exp]
  ring

theorem certificate :
    (20 : ℝ) / 10 = 2 ∧ (20 : ℝ)^2 / 10 = 40 ∧
    (∀ T, Sol rate 20 T (fun _ => 20)) ∧
    (∀ T v, Sol rate 20 T v → EqOn v (fun _ => 20) (Icc 0 T)) ∧
    (∀ v, Sol rate 20 3 v → v 3 = 20) ∧
    (∀ T, Sol rate 0 T speed) ∧
    (∀ T v, Sol rate 0 T v → ∀ t ∈ Icc 0 T, v t < 20) ∧
    way 0 = 0 ∧ (∀ t, HasDerivAt way (speed t) t) ∧
    Tendsto (fun t => way t - 20 * (t - 2 * log 2)) atTop (𝓝 0) := by
  have smooth : ContDiff ℝ 1 rate := by unfold rate; fun_prop
  have eq (T : ℝ) (v : ℝ → ℝ) (h : Sol rate 20 T v) :=
    Arche.Lessons.Control.Continuation.unique smooth h (equilibrium T)
  refine ⟨by norm_num, by norm_num, equilibrium, eq, fun v h => eq 3 v h (by norm_num),
    rest, ?_, by simp [way], distance, delay⟩
  intro T v hv t ht
  rw [Arche.Lessons.Control.Continuation.unique smooth hv (rest T) ht, speed]
  linarith [tanh_lt_one (t/2)]

end
end Arche.Lessons.Astra.ClaimsDevPhysForceDragFourAgainstOne2.Length
