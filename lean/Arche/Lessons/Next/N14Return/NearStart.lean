import Arche.Lessons.MeasureTheory.Recurrence

/-! Almost every point comes back near itself (`ana.recurrence.near-start`). -/

open MeasureTheory Set Filter Metric TopologicalSpace
open scoped Topology

namespace Arche.Lessons.Next.N14Return.NearStart

variable {X : Type*} [MetricSpace X] {T : X → X}

/-- Step 1. Outside one set of measure `0`, each point returns infinitely often to every ball with
a centre in the sequence and a rational radius that contains it. -/
theorem step1 [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    (h : MeasurePreserving T μ μ) (c : ℕ → X) :
    ∀ᵐ x ∂μ, ∀ (i : ℕ) (q : ℚ), x ∈ ball (c i) q → ∀ N : ℕ, ∃ n > N, T^[n] x ∈ ball (c i) q :=
  ae_all_iff.2 fun i => ae_all_iff.2 fun q =>
    Arche.Lessons.MeasureTheory.Recurrence.returns h (measurableSet_ball (x := c i) (ε := (q : ℝ)))

/-- Step 2, one time: after each `N` there is a time at which the point is as near as one likes. -/
theorem step2 {c : ℕ → X} (hc : DenseRange c) {x : X}
    (hx : ∀ (i : ℕ) (q : ℚ), x ∈ ball (c i) q → ∀ N : ℕ, ∃ n > N, T^[n] x ∈ ball (c i) q)
    (k N : ℕ) : ∃ n > N, dist (T^[n] x) x < 1 / ((k : ℝ) + 1) := by
  have hk : (0 : ℝ) < 1 / (2 * ((k : ℝ) + 1)) := by positivity
  obtain ⟨i, hi⟩ := hc.exists_dist_lt x hk
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hi
  obtain ⟨n, hn, hT⟩ := hx i q (mem_ball.2 hq1) N
  refine ⟨n, hn, ?_⟩
  calc dist (T^[n] x) x ≤ dist (T^[n] x) (c i) + dist x (c i) := dist_triangle_right _ _ _
    _ < q + q := add_lt_add (mem_ball.1 hT) hq1
    _ < 1 / (2 * ((k : ℝ) + 1)) + 1 / (2 * ((k : ℝ) + 1)) := add_lt_add hq2 hq2
    _ = 1 / ((k : ℝ) + 1) := by field_simp; norm_num

/-- `ana.recurrence.near-start.proof`. The times `n₁ < n₂ < ⋯` are `n 0 < n 1 < ⋯`. -/
theorem near_start [SeparableSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] (h : MeasurePreserving T μ μ) :
    ∀ᵐ x ∂μ, ∃ n : ℕ → ℕ, 1 ≤ n 0 ∧ StrictMono n ∧
      Tendsto (fun k => T^[n k] x) atTop (𝓝 x) := by
  rcases isEmpty_or_nonempty X with he | he
  · exact Eventually.of_forall fun x => (he.false x).elim
  filter_upwards [step1 h (denseSeq X)] with x hx
  choose g hg hd using fun k N => step2 (denseRange_denseSeq X) hx k N
  -- each time is chosen larger than the one before
  let n : ℕ → ℕ := Nat.rec (g 0 0) fun k m => g (k + 1) m
  have hn : ∀ k, dist (T^[n k] x) x < 1 / ((k : ℝ) + 1) := by
    intro k
    cases k with
    | zero => exact hd 0 0
    | succ k => exact hd (k + 1) (n k)
  refine ⟨n, hg 0 0, strictMono_nat_of_lt_succ fun k => hg (k + 1) (n k), ?_⟩
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun _ => dist_nonneg) (fun k => (hn k).le)
    tendsto_one_div_add_atTop_nhds_zero_nat

end Arche.Lessons.Next.N14Return.NearStart
