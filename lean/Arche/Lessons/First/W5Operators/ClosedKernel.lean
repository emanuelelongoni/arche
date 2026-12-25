import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Tactic

/-!
# A functional is continuous when its kernel is closed

Certificate for `ana.operators.closed-kernel.proof`. The function `f` is linear, with no assumption
of continuity. It is bounded if `‖f x‖ ≤ C ‖x‖` for some number `C ≥ 0`.
-/

open Filter Topology Metric

namespace Arche.Lessons.First.W5Operators.ClosedKernel

variable {𝕜 : Type*} [RCLike 𝕜] {V : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V]

/-- `f` is bounded. -/
def Bounded (f : V →ₗ[𝕜] 𝕜) : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖f x‖ ≤ C * ‖x‖

/-- The kernel `H`. -/
def H (f : V →ₗ[𝕜] 𝕜) : Set V := {x | f x = 0}

/-- Step 1. If the ball with the centre `x` and the radius `r` contains no point of `H`, then
`|f y| ≤ (|f x| / r) ‖y‖` for all `y`. The open ball is the weaker assumption. -/
theorem bound_of_ball (f : V →ₗ[𝕜] 𝕜) {x : V} {r : ℝ} (hr : 0 < r)
    (h : ∀ z ∈ ball x r, z ∉ H f) (y : V) : ‖f y‖ ≤ ‖f x‖ / r * ‖y‖ := by
  by_cases hy : f y = 0
  · rw [hy, norm_zero]; positivity
  -- the point `x - (f x / f y) y` is in `H`
  have mem : x - (f x / f y) • y ∈ H f := by
    change f (x - (f x / f y) • y) = 0
    rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hy, sub_self]
  -- so its distance from `x` is at least `r`
  have far : r ≤ ‖f x‖ / ‖f y‖ * ‖y‖ := by
    by_contra hlt
    refine h _ ?_ mem
    rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, norm_div]
    exact not_le.1 hlt
  have pos : 0 < ‖f y‖ := norm_pos_iff.2 hy
  rw [div_mul_eq_mul_div, le_div_iff₀ hr]
  rw [div_mul_eq_mul_div, le_div_iff₀ pos] at far
  linarith

/-- Step 2, part (b). If `f` is not bounded, every ball of positive radius meets `H`. -/
theorem meets_ball {f : V →ₗ[𝕜] 𝕜} (hf : ¬ Bounded f) (x : V) {r : ℝ} (hr : 0 < r) :
    ∃ z ∈ ball x r, z ∈ H f := by
  by_contra h
  push Not at h
  exact hf ⟨‖f x‖ / r, by positivity, bound_of_ball f hr h⟩

/-- Step 2. If `f` is not bounded, `H` is not closed. -/
theorem not_closed {f : V →ₗ[𝕜] 𝕜} (hf : ¬ Bounded f) : ¬ IsClosed (H f) := by
  intro hc
  -- a closed set that meets every ball is all of `V`
  have all (x : V) : f x = 0 := by
    refine hc.closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
    obtain ⟨z, hz, hzH⟩ := meets_ball hf x hε
    exact ⟨z, hzH, by rwa [dist_comm]⟩
  -- but `f ≠ 0`
  exact hf ⟨0, le_rfl, fun x => by simp [all x]⟩

/-- Step 2. If `f` is bounded, it is continuous, and the limit of points of `H` is in `H`. -/
theorem closed_of_bounded {f : V →ₗ[𝕜] 𝕜} (hf : Bounded f) : IsClosed (H f) := by
  obtain ⟨C, -, hC⟩ := hf
  have cont : Continuous f := (f.mkContinuous C hC).continuous
  refine isClosed_of_closure_subset fun x hx => ?_
  obtain ⟨u, hu, hux⟩ := mem_closure_iff_seq_limit.1 hx
  have lim : Tendsto (fun n => f (u n)) atTop (𝓝 (f x)) := (cont.tendsto x).comp hux
  have zero : (fun n => f (u n)) = fun _ => 0 := funext hu
  rw [zero] at lim
  exact tendsto_nhds_unique lim tendsto_const_nhds

/-- `ana.operators.closed-kernel.proof`. (a) `f` is bounded if and only if `H` is closed. (b) If `f`
is not bounded, every ball of positive radius contains a point of `H`, so `H` is dense. -/
theorem closed_kernel (f : V →ₗ[𝕜] 𝕜) :
    (Bounded f ↔ IsClosed (H f)) ∧
    (¬ Bounded f → (∀ x : V, ∀ r > 0, ∃ z ∈ ball x r, z ∈ H f) ∧ Dense (H f)) := by
  refine ⟨⟨closed_of_bounded, fun hc => by_contra fun hf => not_closed hf hc⟩, fun hf =>
    ⟨fun x r hr => meets_ball hf x hr, fun x => Metric.mem_closure_iff.2 fun ε hε => ?_⟩⟩
  obtain ⟨z, hz, hzH⟩ := meets_ball hf x hε
  exact ⟨z, hzH, by rwa [dist_comm]⟩

end Arche.Lessons.First.W5Operators.ClosedKernel
