import Arche.Lessons.First.W5Near.Series

/-!
# Two facts about series used by several files of this folder

Convergence and absolute convergence of a series of vectors are the notions of
`Arche.Lessons.First.W5Near.Series`: the partial sums converge. The terms are numbered from `0`.
-/

namespace Arche.Lessons.First.W5Exchange.Shared

open Filter Topology Finset
open Arche.Lessons.First.W5Near.Series

variable {V : Type*} [NormedAddCommGroup V]

/-- If the partial sums of the lengths are at most `M`, the series converges absolutely, and the sum
of the lengths is at most `M`. -/
theorem lengths_of_bounded {v : ℕ → V} {M : ℝ} (h : ∀ n, ∑ i ∈ range n, ‖v i‖ ≤ M) :
    ∃ L ≤ M, Tendsto (fun n => ∑ i ∈ range n, ‖v i‖) atTop (𝓝 L) := by
  have hmono : Monotone fun n => ∑ i ∈ range n, ‖v i‖ := by
    refine monotone_nat_of_le_succ fun n => ?_
    rw [sum_range_succ]
    exact le_add_of_nonneg_right (norm_nonneg _)
  have hlim := tendsto_atTop_ciSup hmono ⟨M, by rintro _ ⟨n, rfl⟩; exact h n⟩
  exact ⟨_, le_of_tendsto' hlim h, hlim⟩

/-- If the partial sums of the lengths are bounded, the series converges absolutely. -/
theorem absolutely_of_bounded {v : ℕ → V} {M : ℝ} (h : ∀ n, ∑ i ∈ range n, ‖v i‖ ≤ M) :
    ConvergesAbsolutely v :=
  let ⟨L, _, hL⟩ := lengths_of_bounded h
  ⟨L, hL⟩

/-- Without its first `n` terms a series with the sum `s` has the sum `s - (v₀ + ⋯ + vₙ₋₁)`. -/
theorem tail {v : ℕ → V} {s : V} (h : ConvergesTo v s) (n : ℕ) :
    ConvergesTo (fun k => v (n + k)) (s - ∑ i ∈ range n, v i) := by
  have h1 : Tendsto (fun m => ∑ i ∈ range (n + m), v i) atTop (𝓝 s) :=
    h.comp (tendsto_atTop_mono (fun m => Nat.le_add_left m n) tendsto_id)
  refine (h1.sub_const (∑ i ∈ range n, v i)).congr fun m => ?_
  rw [sum_range_add, add_sub_cancel_left]

end Arche.Lessons.First.W5Exchange.Shared
