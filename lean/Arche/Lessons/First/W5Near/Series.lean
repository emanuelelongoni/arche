import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic

/-!
# Completeness and absolutely convergent series

Certificate for `ana.near.absolute-series.proof`. The vectors are numbered from `0`, so the `n`-th
partial sum is the sum of the first `n` vectors. The scalars play no role in the proof.
-/

namespace Arche.Lessons.First.W5Near.Series

open Filter Topology Finset

variable {V : Type*} [NormedAddCommGroup V]

/-- The series `∑ vₙ` converges to `s`: its partial sums converge to `s`. -/
def ConvergesTo (v : ℕ → V) (s : V) : Prop :=
  Tendsto (fun n => ∑ i ∈ range n, v i) atTop (𝓝 s)

/-- The series of the lengths converges. -/
def ConvergesAbsolutely (v : ℕ → V) : Prop :=
  ∃ L : ℝ, Tendsto (fun n => ∑ i ∈ range n, ‖v i‖) atTop (𝓝 L)

/-- A step from `s_n` to `s_m` is at most as long as the sum of the lengths between. -/
theorem step_le (v : ℕ → V) {n m : ℕ} (h : n ≤ m) :
    ‖∑ i ∈ range m, v i - ∑ i ∈ range n, v i‖
      ≤ ∑ i ∈ range m, ‖v i‖ - ∑ i ∈ range n, ‖v i‖ := by
  rw [← sum_Ico_eq_sub _ h, ← sum_Ico_eq_sub _ h]
  exact norm_sum_le _ _

/-- Step 1. The partial sums of an absolutely convergent series form a Cauchy sequence. -/
theorem cauchy_partial {v : ℕ → V} (h : ConvergesAbsolutely v) :
    CauchySeq (fun n => ∑ i ∈ range n, v i) := by
  obtain ⟨L, hL⟩ := h
  rw [Metric.cauchySeq_iff']
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 hL.cauchySeq ε hε
  refine ⟨N, fun m hm => ?_⟩
  rw [dist_eq_norm]
  refine (step_le v hm).trans_lt ((le_abs_self _).trans_lt ?_)
  simpa [Real.dist_eq] using hN m hm

/-- Step 1. In a complete space every absolutely convergent series converges. -/
theorem converges [CompleteSpace V] {v : ℕ → V} (h : ConvergesAbsolutely v) :
    ∃ s, ConvergesTo v s :=
  cauchySeq_tendsto_of_complete (cauchy_partial h)

/-- Step 2. The sum is at most as long as the sum `L` of the lengths. -/
theorem norm_sum_le_sum {v : ℕ → V} {s : V} {L : ℝ} (hs : ConvergesTo v s)
    (hL : Tendsto (fun n => ∑ i ∈ range n, ‖v i‖) atTop (𝓝 L)) : ‖s‖ ≤ L := by
  have hmono : Monotone fun n => ∑ i ∈ range n, ‖v i‖ := by
    refine monotone_nat_of_le_succ fun n => ?_
    rw [sum_range_succ]
    exact le_add_of_nonneg_right (norm_nonneg _)
  have hbound : ∀ n, ‖∑ i ∈ range n, v i‖ ≤ L := fun n =>
    (norm_sum_le _ _).trans (hmono.ge_of_tendsto hL n)
  have hdist : Tendsto (fun n => dist (∑ i ∈ range n, v i) 0) atTop (𝓝 (dist s 0)) :=
    Tendsto.dist hs tendsto_const_nhds
  simp only [dist_zero_right] at hdist
  exact le_of_tendsto' hdist hbound

/-- Step 3. A Cauchy sequence has a subsequence with short steps. -/
theorem fast {x : ℕ → V} (hx : CauchySeq x) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ k, ∀ m ≥ φ k, ∀ n ≥ φ k, ‖x m - x n‖ ≤ (1 / 2 : ℝ) ^ k := by
  refine extraction_forall_of_eventually
    (P := fun k a => ∀ m ≥ a, ∀ n ≥ a, ‖x m - x n‖ ≤ (1 / 2 : ℝ) ^ k) fun k => ?_
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hx ((1 / 2 : ℝ) ^ k) (by positivity)
  filter_upwards [eventually_ge_atTop N] with a ha m hm n hn
  rw [← dist_eq_norm]
  exact (hN m (ha.trans hm) n (ha.trans hn)).le

/-- Step 3. The first member of the sequence `y`, followed by its steps. -/
def steps (y : ℕ → V) : ℕ → V
  | 0 => y 0
  | k + 1 => y (k + 1) - y k

/-- Step 3. The sum of the first `k + 1` entries of `steps y`, of which the first is `y 0`, is `y k`. -/
theorem sum_steps (y : ℕ → V) (k : ℕ) : ∑ i ∈ range (k + 1), steps y i = y k := by
  induction k with
  | zero => simp [steps]
  | succ k ih => rw [sum_range_succ, ih, steps]; abel

/-- Step 3. If every absolutely convergent series converges, the space is complete. -/
theorem complete (h : ∀ v : ℕ → V, ConvergesAbsolutely v → ∃ s, ConvergesTo v s) :
    CompleteSpace V := by
  refine Metric.complete_of_cauchySeq_tendsto fun x hx => ?_
  obtain ⟨φ, hφ, hshort⟩ := fast hx
  -- after the first member, the lengths of the steps are at most the powers of one half
  have hle : ∀ k, ‖steps (x ∘ φ) (k + 1)‖ ≤ (1 / 2 : ℝ) ^ k := fun k =>
    hshort k _ (hφ.monotone (Nat.le_succ k)) _ le_rfl
  have habs : ConvergesAbsolutely (steps (x ∘ φ)) := by
    have h1 : Summable fun k => ‖steps (x ∘ φ) (k + 1)‖ :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle
        (summable_geometric_of_lt_one (by norm_num) (by norm_num))
    exact ⟨_, ((summable_nat_add_iff 1).1 h1).hasSum.tendsto_sum_nat⟩
  obtain ⟨p, hp⟩ := h _ habs
  -- the partial sums with at least one term are a subsequence of `x`
  have hsub : Tendsto (x ∘ φ) atTop (𝓝 p) := by
    have := hp.comp (tendsto_add_atTop_nat 1)
    refine this.congr fun k => ?_
    exact sum_steps (x ∘ φ) k
  exact ⟨p, tendsto_nhds_of_cauchySeq_of_subseq hx hφ.tendsto_atTop hsub⟩

/-- `ana.near.absolute-series.proof`. A normed space is complete if and only if every absolutely
convergent series in it converges, and `‖s‖ ≤ ∑ ‖vₙ‖` for the sum `s` of such a series. -/
theorem absolute_series :
    (CompleteSpace V ↔ ∀ v : ℕ → V, ConvergesAbsolutely v → ∃ s, ConvergesTo v s) ∧
    ∀ (v : ℕ → V) (s : V) (L : ℝ), ConvergesTo v s →
      Tendsto (fun n => ∑ i ∈ range n, ‖v i‖) atTop (𝓝 L) → ‖s‖ ≤ L :=
  ⟨⟨fun _ _ h => converges h, complete⟩, fun _ _ _ hs hL => norm_sum_le_sum hs hL⟩

end Arche.Lessons.First.W5Near.Series
