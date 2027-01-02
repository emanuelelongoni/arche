import Arche.Lessons.Next.N14Orbits.FiniteLimitSet
import Mathlib.Topology.Order.MonotoneConvergence

/-! A quantity that never grows is constant on each limit set. -/

namespace Arche.Lessons.Next.N14Orbits.WatchedQuantity

open Filter Topology Arche.Lessons.Next.N14Orbits.Shared
open Arche.Lessons.Next.N14Orbits.LimitSetBasics Arche.Lessons.Next.N14Orbits.FiniteLimitSet

variable {X : Type*} [MetricSpace X] {T : X → X} {V : X → ℝ}

/-- Step 1: along the orbit the quantity converges to its value at any point of the limit set. -/
theorem tendsto_value (hV : Continuous V) (hle : ∀ y, V (T y) ≤ V y) {x q : X}
    (hq : q ∈ limitSet T x) : Tendsto (fun n => V (T^[n] x)) atTop (𝓝 (V q)) := by
  have hanti : Antitone fun n => V (T^[n] x) := antitone_nat_of_succ_le fun n => by
    rw [Function.iterate_succ_apply']
    exact hle _
  obtain ⟨φ, hφ, h⟩ := mem_limitSet_iff_seq.1 hq
  exact (tendsto_iff_tendsto_subseq_of_antitone hanti hφ.tendsto_atTop).2 ((hV.tendsto q).comp h)

/-- Certifies `top.orbits.watched-quantity.proof`: `.1` is part (a) and `.2` is part (b) of
`top.orbits.watched-quantity`. -/
theorem watched_quantity {X : Type*} [MetricSpace X] {T : X → X} (hT : Continuous T)
    {V : X → ℝ} (hV : Continuous V) (hle : ∀ y, V (T y) ≤ V y) (x : X) :
    ((∃ c, ∀ q ∈ limitSet T x, V q = c) ∧ ∀ q ∈ limitSet T x, V (T q) = V q) ∧
    (CompactSpace X → (∀ y, T y ≠ y → V (T y) < V y) →
      (∀ c : ℝ, {y | T y = y ∧ V y = c}.Finite) →
      ∃ p, T p = p ∧ Tendsto (fun n => T^[n] x) atTop (𝓝 p)) := by
  -- Step 1
  have hsame : ∀ q ∈ limitSet T x, ∀ q' ∈ limitSet T x, V q = V q' := fun q hq q' hq' =>
    tendsto_nhds_unique (tendsto_value hV hle hq) (tendsto_value hV hle hq')
  have hconst : ∃ c, ∀ q ∈ limitSet T x, V q = c := by
    rcases (limitSet T x).eq_empty_or_nonempty with h | ⟨q', hq'⟩
    · exact ⟨0, fun q hq => by simp [h] at hq⟩
    · exact ⟨V q', fun q hq => hsame q hq q' hq'⟩
  have hinv : ∀ q ∈ limitSet T x, V (T q) = V q := fun q hq =>
    hsame _ (map_mem_limitSet hT hq) _ hq
  refine ⟨⟨hconst, hinv⟩, fun _ hlt hlevel => ?_⟩
  -- Step 2
  have hfix : ∀ q ∈ limitSet T x, T q = q := fun q hq => by
    by_contra hne
    exact (hlt q hne).ne (hinv q hq)
  -- Step 3
  obtain ⟨c, hc⟩ := hconst
  have hfin : (limitSet T x).Finite := (hlevel c).subset fun q hq => ⟨hfix q hq, hc q hq⟩
  obtain ⟨-, hcycle, ⟨q, hq, -⟩, hone⟩ := finite_limit_set hT x hfin
  have hsingle : limitSet T x = {q} := by
    rw [(hcycle q hq).1]
    simp only [Function.iterate_fixed (hfix q hq), Set.range_const]
  exact ⟨q, hone q hsingle⟩

end Arche.Lessons.Next.N14Orbits.WatchedQuantity
