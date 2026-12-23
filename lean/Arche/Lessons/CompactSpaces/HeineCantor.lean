import Mathlib

open Set Filter Topology Metric

namespace Arche.Lessons.CompactSpaces.HeineCantor

/-- top.compact.heine-cantor.proof -/
theorem uniform {X Y : Type*} [MetricSpace X] [CompactSpace X] [MetricSpace Y]
    (f : X → Y) (hf : Continuous f) (ε : ℝ) (he : 0 < ε) :
    ∃ δ > 0, ∀ x x', dist x x' < δ → dist (f x) (f x') < ε := by
  let U := fun y => f ⁻¹' ball y (ε / 2)
  have ho : ∀ y, IsOpen (U y) := fun _ => isOpen_ball.preimage hf
  have hc : univ ⊆ ⋃ y, U y := fun x _ =>
    mem_iUnion.mpr ⟨f x, mem_ball_self (half_pos he)⟩
  obtain ⟨δ, hd, h⟩ := lebesgue_number_lemma_of_metric isCompact_univ ho hc
  refine ⟨δ, hd, fun x z hx => ?_⟩
  obtain ⟨y, hy⟩ := h z trivial
  have h₁ : dist (f x) y < ε / 2 := hy (mem_ball.mpr hx)
  have h₂ : dist (f z) y < ε / 2 := hy (mem_ball_self hd)
  linarith [dist_triangle_right (f x) (f z) y]


end Arche.Lessons.CompactSpaces.HeineCantor
