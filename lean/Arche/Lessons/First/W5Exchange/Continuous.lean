import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Tactic

/-!
# Uniform limits of continuous maps

Certifies `ana.exchange.continuous.proof`. Mathlib supplies the definitions, which are unfolded to
`ε`, `δ` and `N`; its theorems on uniform limits are not used. Sequences are indexed from `0`.
-/

namespace Arche.Lessons.First.W5Exchange.Continuous

open Filter Topology

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] {f : ℕ → X → Y} {g : X → Y}

omit [MetricSpace X] in
/-- Step 1. One late map carries the estimate from one point to the other:
`d(g(x),g(x')) < 2ε + d(fₙ(x),fₙ(x'))` for one `n` and all `x`, `x'`. -/
theorem three_errors (hf : TendstoUniformly f g atTop) {ε : ℝ} (hε : 0 < ε) :
    ∃ n, ∀ x x', dist (g x) (g x') < 2 * ε + dist (f n x) (f n x') := by
  obtain ⟨n, hn⟩ := (Metric.tendstoUniformly_iff.1 hf ε hε).exists
  refine ⟨n, fun x x' => ?_⟩
  have h1 := hn x
  have h2 := hn x'
  have h3 := dist_triangle4 (g x) (f n x) (f n x') (g x')
  rw [dist_comm (f n x') (g x')] at h3
  linarith

/-- Step 2. If all `fₙ` are continuous at `a`, so is the uniform limit. -/
theorem continuousAt_limit (hf : TendstoUniformly f g atTop) {a : X}
    (hc : ∀ n, ContinuousAt (f n) a) : ContinuousAt g a := by
  refine Metric.continuousAt_iff.2 fun ε hε => ?_
  obtain ⟨n, hn⟩ := three_errors hf (ε := ε / 3) (by positivity)
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.1 (hc n) (ε / 3) (by positivity)
  exact ⟨δ, hδ, fun x hx => by linarith [hn x a, h hx]⟩

/-- Step 3. If all `fₙ` are uniformly continuous, one `δ` serves for all pairs of points. -/
theorem uniformContinuous_limit (hf : TendstoUniformly f g atTop)
    (hc : ∀ n, UniformContinuous (f n)) : UniformContinuous g := by
  refine Metric.uniformContinuous_iff.2 fun ε hε => ?_
  obtain ⟨n, hn⟩ := three_errors hf (ε := ε / 3) (by positivity)
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.1 (hc n) (ε / 3) (by positivity)
  exact ⟨δ, hδ, fun x x' hx => by linarith [hn x x', h hx]⟩

/-- `ana.exchange.continuous.proof`: parts (a) and (b) of `ana.exchange.continuous`. The space `Y`
need not be complete. -/
theorem uniform_limit (X Y : Type*) [MetricSpace X] [MetricSpace Y] (f : ℕ → X → Y) (g : X → Y)
    (hf : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ x, dist (f n x) (g x) < ε) :
    (∀ a, (∀ n, ContinuousAt (f n) a) → ContinuousAt g a) ∧
    ((∀ n, UniformContinuous (f n)) → UniformContinuous g) := by
  have hf' : TendstoUniformly f g atTop := Metric.tendstoUniformly_iff.2 fun ε hε => by
    obtain ⟨N, hN⟩ := hf ε hε
    exact eventually_atTop.2 ⟨N, fun n hn x => by rw [dist_comm]; exact hN n hn x⟩
  exact ⟨fun a => continuousAt_limit hf', uniformContinuous_limit hf'⟩

end Arche.Lessons.First.W5Exchange.Continuous
