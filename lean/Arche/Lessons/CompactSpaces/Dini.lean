import Mathlib

open Set Filter Topology Metric

namespace Arche.Lessons.CompactSpaces.Dini

/-- top.compact.dini.proof -/
theorem uniformError {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (g : ℕ → X → ℝ) (f : X → ℝ) (hg : ∀ n, Continuous (g n))
    (hm : Monotone g) (ht : ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (f x)))
    (hf : Continuous f) (ε : ℝ) (he : 0 < ε) :
    ∃ N, ∀ n ≥ N, ∀ x, f x - g n x < ε := by
  let U := fun n => {x | f x - g n x < ε}
  have ho : ∀ n, IsOpen (U n) := fun n => isOpen_lt (hf.sub (hg n)) continuous_const
  have inc : Monotone U := fun _ _ h x hx =>
    lt_of_le_of_lt (sub_le_sub_left (hm h x) _) hx
  have cov : univ ⊆ ⋃ n, U n := by
    intro x _
    obtain ⟨n, hn⟩ := ((ht x).eventually (lt_mem_nhds (sub_lt_self (f x) he))).exists
    exact mem_iUnion.mpr ⟨n, show f x - g n x < ε by linarith⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U ho cov
  refine ⟨s.sup id, fun n hn x => ?_⟩
  obtain ⟨k, hk, hx⟩ := mem_iUnion₂.mp (hs (mem_univ x))
  exact inc (le_trans (Finset.le_sup (f := id) hk) hn) hx


end Arche.Lessons.CompactSpaces.Dini
