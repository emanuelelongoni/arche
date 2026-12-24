import Mathlib.Analysis.RCLike.Basic
import Mathlib.Tactic

namespace Arche.Lessons.Hypergeometric.WZ
open Finset Filter Topology

variable {𝕜 : Type*} [RCLike 𝕜] {F G : ℕ → ℕ → 𝕜}

/-- Step 1. The common difference is added over a rectangle by rows and by columns. -/
theorem rectangle (pair : ∀ n k, F (n + 1) k - F n k = G n (k + 1) - G n k) (N L : ℕ) :
    ∑ k ∈ range L, F N k - ∑ k ∈ range L, F 0 k =
      ∑ n ∈ range N, G n L - ∑ n ∈ range N, G n 0 := by
  have rows : ∀ k, ∑ n ∈ range N, (F (n + 1) k - F n k) = F N k - F 0 k :=
    fun k => sum_range_sub (fun n => F n k) N
  have columns : ∀ n, ∑ k ∈ range L, (G n (k + 1) - G n k) = G n L - G n 0 :=
    fun n => sum_range_sub (G n) L
  calc _ = ∑ k ∈ range L, ∑ n ∈ range N, (F (n + 1) k - F n k) := by
        rw [← sum_sub_distrib]; exact sum_congr rfl fun k _ => (rows k).symm
    _ = ∑ n ∈ range N, ∑ k ∈ range L, (G n (k + 1) - G n k) := by
        rw [sum_comm]
        exact sum_congr rfl fun n _ => sum_congr rfl fun k _ => pair n k
    _ = _ := by
        rw [← sum_sub_distrib]; exact sum_congr rfl fun n _ => columns n

/-- Step 2. `L → ∞` with `N` fixed. -/
theorem constant (pair : ∀ n k, F (n + 1) k - F n k = G n (k + 1) - G n k)
    (zero : ∀ n, G n 0 = 0) (edge : ∀ n, Tendsto (G n) atTop (𝓝 0)) {s : 𝕜}
    (start : Tendsto (fun L => ∑ k ∈ range L, F 0 k) atTop (𝓝 s)) (N : ℕ) :
    Tendsto (fun L => ∑ k ∈ range L, F N k) atTop (𝓝 s) := by
  have right : Tendsto (fun L => ∑ n ∈ range N, G n L) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (range N) fun n _ => edge n
  have eq : ∀ L, ∑ k ∈ range L, F N k = ∑ k ∈ range L, F 0 k + ∑ n ∈ range N, G n L := by
    intro L
    have := rectangle pair N L
    simp only [zero, sum_const_zero, sub_zero] at this
    rw [← this]; ring
  simpa [eq] using start.add right

/-- Step 3. `N → ∞` with `L` fixed. -/
theorem companion (pair : ∀ n k, F (n + 1) k - F n k = G n (k + 1) - G n k)
    (zero : ∀ n, G n 0 = 0) {f : ℕ → 𝕜}
    (limits : ∀ k, Tendsto (fun n => F n k) atTop (𝓝 (f k))) (L : ℕ) :
    Tendsto (fun N => ∑ n ∈ range N, G n L) atTop (𝓝 (∑ k ∈ range L, (f k - F 0 k))) := by
  have left : Tendsto (fun N => ∑ k ∈ range L, (F N k - F 0 k)) atTop
      (𝓝 (∑ k ∈ range L, (f k - F 0 k))) :=
    tendsto_finsetSum _ fun k _ => (limits k).sub_const _
  refine left.congr fun N => ?_
  have := rectangle pair N L
  simp only [zero, sum_const_zero, sub_zero] at this
  rw [← this, sum_sub_distrib]

/-- comb.hypergeometric.wz.proof: (a), (b) and (c). Convergence of a series means convergence of
its partial sums, as in the text; `𝕜` is the real or the complex field. -/
theorem certificate (F G : ℕ → ℕ → 𝕜)
    (pair : ∀ n k, F (n + 1) k - F n k = G n (k + 1) - G n k) :
    (∀ N L, ∑ k ∈ range L, F N k - ∑ k ∈ range L, F 0 k =
      ∑ n ∈ range N, G n L - ∑ n ∈ range N, G n 0) ∧
    ((∀ n, G n 0 = 0) → (∀ n, Tendsto (G n) atTop (𝓝 0)) →
      (∃ s, Tendsto (fun L => ∑ k ∈ range L, F 0 k) atTop (𝓝 s)) →
      ∃ s, ∀ n, Tendsto (fun L => ∑ k ∈ range L, F n k) atTop (𝓝 s)) ∧
    ((∀ n, G n 0 = 0) → ∀ f : ℕ → 𝕜, (∀ k, Tendsto (fun n => F n k) atTop (𝓝 (f k))) →
      ∀ L, Tendsto (fun N => ∑ n ∈ range N, G n L) atTop
        (𝓝 (∑ k ∈ range L, (f k - F 0 k)))) :=
  ⟨rectangle pair, fun zero edge ⟨s, hs⟩ => ⟨s, constant pair zero edge hs⟩,
    fun zero _ limits => companion pair zero limits⟩

end Arche.Lessons.Hypergeometric.WZ
