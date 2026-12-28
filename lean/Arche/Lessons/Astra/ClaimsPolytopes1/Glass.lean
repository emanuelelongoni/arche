import Mathlib

open Real MeasureTheory Set Filter Topology Finset
noncomputable section
namespace Arche.Lessons.Astra.ClaimsPolytopes1.Glass

theorem glass {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s : Finset E) (p x : E) :
    (∀ y ∈ s, dist x p ≤ dist x y) ↔
    ∀ y ∈ s, 2 * inner ℝ y x - ‖y‖^2 ≤ 2 * inner ℝ p x - ‖p‖^2 := by
  have eq (y : E) : 2 * inner ℝ y x - ‖y‖^2 = ‖x‖^2 - dist x y ^ 2 := by
    rw [dist_comm, dist_eq_norm, norm_sub_sq_real]
    ring
  simp_rw [eq, sub_le_sub_iff_left, sq_le_sq₀ dist_nonneg dist_nonneg]

end Arche.Lessons.Astra.ClaimsPolytopes1.Glass
