import Arche.Lessons.Next.N14Orbits.FiniteLimitSet
import Arche.Lessons.Next.N14Orbits.FalseSmallSteps

/-! An orbit with steps that tend to zero converges, if the map has only finitely many fixed points. -/

namespace Arche.Lessons.Next.N14Orbits.ShortSteps

open Filter Topology Arche.Lessons.Next.N14Orbits.Shared
open Arche.Lessons.Next.N14Orbits

variable {X : Type*} [MetricSpace X] {T : X → X} {x : X}

/-- Step 1. Every point of the limit set is a fixed point. -/
theorem fixed_of_mem_limitSet (hT : Continuous T)
    (hstep : Tendsto (fun n => dist (T^[n] x) (T^[n + 1] x)) atTop (𝓝 0)) {p : X}
    (hp : p ∈ limitSet T x) : T p = p := by
  obtain ⟨φ, hφ, h⟩ := LimitSetBasics.mem_limitSet_iff_seq.1 hp
  have h1 : Tendsto (fun k => T^[φ k + 1] x) atTop (𝓝 (T p)) := by
    simpa only [Function.iterate_succ_apply', Function.comp_def] using (hT.tendsto p).comp h
  -- `d(p, T p)` is the limit of the steps at the times `φ k`, which is `0`
  have h2 : Tendsto (fun k => dist (T^[φ k] x) (T^[φ k + 1] x)) atTop (𝓝 (dist p (T p))) :=
    h.dist h1
  have h3 : dist p (T p) = 0 := tendsto_nhds_unique h2 (hstep.comp hφ.tendsto_atTop)
  exact (dist_eq_zero.1 h3).symm

/-- Step 2. The orbit converges to a fixed point. -/
theorem converges [CompactSpace X] (hT : Continuous T) (hfix : {p | T p = p}.Finite)
    (hstep : Tendsto (fun n => dist (T^[n] x) (T^[n + 1] x)) atTop (𝓝 0)) :
    ∃ p, T p = p ∧ Tendsto (fun n => T^[n] x) atTop (𝓝 p) := by
  have hfin : (limitSet T x).Finite := hfix.subset fun _ hp => fixed_of_mem_limitSet hT hstep hp
  obtain ⟨-, hcycle, ⟨q, hq, -⟩, hone⟩ := FiniteLimitSet.finite_limit_set hT x hfin
  -- the cycle contains the fixed point `q`, so it has only one point
  have hsingle : limitSet T x = {q} := by
    rw [(hcycle q hq).1]
    simp only [Function.iterate_fixed (fixed_of_mem_limitSet hT hstep hq), Set.range_const]
  exact ⟨q, hone q hsingle⟩

/-- Part (b): the fixed points of the map on the cylinder are exactly the points of the rim. -/
theorem fixed_eq_rim : {p | FalseSmallSteps.T p = p} = {p | (p.1 : ℝ) = 0} := by
  refine Set.Subset.antisymm (fun p hp => ?_) fun p hp => FalseSmallSteps.rim_fixed p hp
  have h : (p.1 : ℝ) / (1 + p.1) = p.1 := congrArg (fun q : FalseSmallSteps.Cyl => (q.1 : ℝ)) hp
  have h0 := p.1.2.1
  rw [div_eq_iff (by linarith)] at h
  have : (p.1 : ℝ) * p.1 = 0 := by linarith
  exact mul_self_eq_zero.1 this

/-- Part (b): the rim is infinite. -/
theorem rim_infinite : {p : FalseSmallSteps.Cyl | (p.1 : ℝ) = 0}.Infinite := by
  have : Infinite UnitAddCircle :=
    (AddCircle.equivIco (1 : ℝ) 0).infinite_iff.2 (Set.Ico_infinite (by norm_num)).to_subtype
  refine (Set.infinite_range_of_injective
    (f := fun θ : UnitAddCircle => ((⟨0, le_rfl, zero_le_one⟩, θ) : FalseSmallSteps.Cyl))
    fun a b h => congrArg Prod.snd h).mono ?_
  rintro _ ⟨θ, rfl⟩
  rfl

/-- Certifies `x.top.orbits.short-steps.solution`. (a) For a continuous map of a compact metric space
with finitely many fixed points, an orbit whose steps tend to zero converges, and the limit is a
fixed point. (b) For the map on the cylinder of `top.orbits.false-small-steps` the space is compact,
the map is continuous and the steps of the orbit of `(1, 0)` tend to zero, but the orbit does not
converge; the hypothesis that fails is the finiteness: the fixed points are exactly the points of
the rim, and these are infinitely many. -/
theorem short_steps :
    (∀ (X : Type*) [MetricSpace X] [CompactSpace X] (T : X → X) (x : X), Continuous T →
      {p | T p = p}.Finite → Tendsto (fun n => dist (T^[n] x) (T^[n + 1] x)) atTop (𝓝 0) →
      ∃ p, T p = p ∧ Tendsto (fun n => T^[n] x) atTop (𝓝 p)) ∧
    (CompactSpace FalseSmallSteps.Cyl ∧ Continuous FalseSmallSteps.T ∧
      Tendsto (fun n => dist (FalseSmallSteps.T^[n] FalseSmallSteps.start)
        (FalseSmallSteps.T^[n + 1] FalseSmallSteps.start)) atTop (𝓝 0) ∧
      (¬ ∃ p, Tendsto (fun n => FalseSmallSteps.T^[n] FalseSmallSteps.start) atTop (𝓝 p)) ∧
      {p | FalseSmallSteps.T p = p} = {p | (p.1 : ℝ) = 0} ∧
      {p | FalseSmallSteps.T p = p}.Infinite) :=
  ⟨fun _ _ _ _ _ hT hfix hstep => converges hT hfix hstep,
    inferInstance, FalseSmallSteps.continuous_T, FalseSmallSteps.steps_tendsto,
    FalseSmallSteps.not_convergent, fixed_eq_rim, fixed_eq_rim ▸ rim_infinite⟩

end Arche.Lessons.Next.N14Orbits.ShortSteps
