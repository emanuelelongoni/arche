import Arche.Lessons.Next.N14Fixed.Shared
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Tactic

/-! An attracting fixed point is stable if and only if the points near it arrive within a common
time; the second direction needs a compact ball. -/

namespace Arche.Lessons.Next.N14Fixed.CommonTime

open Filter Topology Shared

variable {X : Type*} [MetricSpace X] {T : X → X} {p : X}

/-- The statement (U): all points near `p` arrive within a common time. -/
def ArriveTogether (T : X → X) (p : X) : Prop :=
  ∃ δ > 0, ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ x, dist x p < δ → dist (T^[n] x) p < ε

/-- Step 1. For the first `N` steps continuity is enough. -/
theorem step1 (hT : Continuous T) (hp : T p = p) (hU : ArriveTogether T p) :
    Stable T p ∧ Attracting T p := by
  obtain ⟨δ, hδ, h⟩ := hU
  refine ⟨fun ε hε => ?_, δ, hδ, fun x hx => Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  · obtain ⟨N, hN⟩ := h ε hε
    have hfirst : ∀ᶠ x in 𝓝 p, ∀ n ∈ Finset.range N, dist (T^[n] x) p < ε := by
      rw [Filter.eventually_all_finset]
      intro n _
      have h1 : Tendsto (T^[n]) (𝓝 p) (𝓝 p) := by
        have := (hT.iterate n).tendsto p
        rwa [Function.iterate_fixed hp] at this
      exact h1.eventually (Metric.ball_mem_nhds p hε)
    obtain ⟨δ', hδ', h'⟩ := Metric.eventually_nhds_iff.1 hfirst
    refine ⟨min δ' δ, lt_min hδ' hδ, fun x hx n => ?_⟩
    rcases lt_or_ge n N with hn | hn
    · exact h' (hx.trans_le (min_le_left _ _)) n (Finset.mem_range.2 hn)
    · exact hN n hn x (hx.trans_le (min_le_right _ _))
  · obtain ⟨N, hN⟩ := h ε hε
    exact ⟨N, fun n hn => hN n hn x hx⟩

/-- Step 2. In a compact ball finitely many starts decide for all. -/
theorem step2 (hT : Continuous T) (hs : Stable T p) (ha : Attracting T p) {r : ℝ} (hr : 0 < r)
    (hK : IsCompact (Metric.closedBall p r)) : ArriveTogether T p := by
  obtain ⟨a, ha0, ha⟩ := ha
  -- a smaller closed ball, compact, all of whose points tend to `p`
  set δ := min r (a / 2)
  have hδ : 0 < δ := lt_min hr (half_pos ha0)
  have hKδ : IsCompact (Metric.closedBall p δ) :=
    hK.of_isClosed_subset Metric.isClosed_closedBall
      (Metric.closedBall_subset_closedBall (min_le_left _ _))
  have hlim : ∀ x ∈ Metric.closedBall p δ, Tendsto (fun n : ℕ => T^[n] x) atTop (𝓝 p) :=
    fun x hx => ha x <| by
      have h1 : dist x p ≤ δ := hx
      have h2 : δ ≤ a / 2 := min_le_right _ _
      linarith
  refine ⟨δ, hδ, fun ε hε => ?_⟩
  obtain ⟨δ', hδ', hstay⟩ := hs ε hε
  -- each point has a time at which it is closer than `δ'`
  have htime : ∀ x ∈ Metric.closedBall p δ, ∃ n : ℕ, dist (T^[n] x) p < δ' := fun x hx =>
    ((hlim x hx).eventually (Metric.ball_mem_nhds p hδ')).exists
  choose! time htime using htime
  -- the same time serves an open set around the point, and finitely many of these sets suffice
  obtain ⟨s, hsK, hcover⟩ := hKδ.elim_nhds_subcover
    (fun x => {y | dist (T^[time x] y) p < δ'}) fun x hx =>
      (isOpen_lt ((hT.iterate (time x)).dist continuous_const) continuous_const).mem_nhds
        (htime x hx)
  refine ⟨s.sup time, fun n hn y hy => ?_⟩
  obtain ⟨x, hxs, hyx⟩ := Set.mem_iUnion₂.1 (hcover (Metric.mem_closedBall.2 hy.le))
  have hle : time x ≤ n := (Finset.le_sup hxs).trans hn
  have h1 := hstay (T^[time x] y) hyx (n - time x)
  rwa [← Function.iterate_add_apply, Nat.sub_add_cancel hle] at h1

/-- `top.fixed.common-time.proof`. -/
theorem common_time (hT : Continuous T) (hp : T p = p) :
    (ArriveTogether T p → Stable T p ∧ Attracting T p) ∧
    (Stable T p ∧ Attracting T p → (∃ r > 0, IsCompact {x | dist x p ≤ r}) →
      ArriveTogether T p) :=
  ⟨step1 hT hp, fun h ⟨_, hr, hK⟩ => step2 hT h.1 h.2 hr hK⟩

end Arche.Lessons.Next.N14Fixed.CommonTime
