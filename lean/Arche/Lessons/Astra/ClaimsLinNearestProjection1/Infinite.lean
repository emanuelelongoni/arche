import Arche.Lessons.First.L2Nearest.NoNearest
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

namespace Arche.Lessons.Astra.ClaimsLinNearestProjection1.Infinite

open Arche.Lessons.First.L2Nearest

/-- Orthogonality characterizes a minimum without any assumption of existence. -/
private theorem orthogonal {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] (U : Submodule 𝕜 V) (v p : V) (hp : p ∈ U)
    (h : ∀ u ∈ U, ‖v - p‖ ≤ ‖v - u‖) : v - p ∈ Projection.perp U := by
  have minimum : ‖v - p‖ = ⨅ w : U, ‖v - (w : V)‖ := by
    refine le_antisymm (le_ciInf fun w => h w w.property) ?_
    exact ciInf_le (f := fun w : U => ‖v - (w : V)‖)
      ⟨0, by rintro _ ⟨w,rfl⟩; exact norm_nonneg _⟩ ⟨p,hp⟩
  intro u hu
  exact inner_eq_zero_symm.mp ((U.norm_eq_iInf_iff_inner_eq_zero hp).mp minimum u hu)

/-- Options 0, 2 and 3 hold over both real and complex scalars. Option 1 fails
for the finite sequences and the geometric sequence (1, 1/2, 1/4, ...). -/
theorem certificate :
    (∀ (𝕜 V : Type*) [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
        (U : Submodule 𝕜 V) (v : V),
      (∀ p ∈ U, (∀ u ∈ U, inner 𝕜 u (v-p) = 0) ↔
        (∀ u ∈ U, ‖v-p‖ ≤ ‖v-u‖)) ∧
      (∀ p ∈ U, ∀ q ∈ U, (∀ u ∈ U, ‖v-p‖ ≤ ‖v-u‖) →
        (∀ u ∈ U, ‖v-q‖ ≤ ‖v-u‖) → p = q)) ∧
    (∀ m, NoNearest.cut m ∈ NoNearest.U ∧ ‖NoNearest.x - NoNearest.cut m‖ ^ 2 =
      4 / 3 * (1 / 4 : ℝ) ^ m) ∧
    (¬ ∃ p ∈ NoNearest.U, ∀ u ∈ NoNearest.U,
      ‖NoNearest.x - p‖ ≤ ‖NoNearest.x - u‖) := by
  refine ⟨?_, fun m => ⟨NoNearest.cut_mem m, NoNearest.dist_cut m⟩, NoNearest.no_nearest⟩
  intro 𝕜 V _ _ _ U v
  constructor
  · intro p hp
    exact ⟨fun h => (Projection.foot_nearest (v := v) hp h).1,
      orthogonal U v p hp⟩
  · intro p hp q hq hmin hmin'
    exact (Projection.foot_nearest hq (orthogonal U v q hq hmin')).2 p hp (hmin q hq)

end Arche.Lessons.Astra.ClaimsLinNearestProjection1.Infinite
