import Mathlib

namespace Arche.Lessons.Astra.ClaimsCatBidualDual2.Arrow

open Matrix

/-- Rows and columns have the same underlying coordinate type. The side
of matrix multiplication distinguishes them. -/
theorem certificate {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM : IsUnit M.det) :
    ((∀ a : Fin n → ℝ, a ᵥ* M⁻¹ = M *ᵥ a) ↔ Mᵀ * M = 1) ∧
    (Mᵀ * M = 1 ↔ ∀ x y : Fin n → ℝ, (M *ᵥ x) ⬝ᵥ (M *ᵥ y) = x ⬝ᵥ y) := by
  have adj (x y : Fin n → ℝ) :
      (M *ᵥ x) ⬝ᵥ (M *ᵥ y) = x ⬝ᵥ ((Mᵀ * M) *ᵥ y) := by
    rw [← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose]
  refine ⟨⟨fun h => ?_, fun h a => ?_⟩, ⟨fun h x y => ?_, fun h => ?_⟩⟩
  · have eq : M⁻¹ = Mᵀ := Matrix.vecMul_injective (funext fun a =>
      (h a).trans (vecMul_transpose M a).symm)
    rw [← eq, nonsing_inv_mul M hM]
  · rw [Matrix.inv_eq_left_inv h, vecMul_transpose]
  · rw [adj, h, one_mulVec]
  · apply Matrix.mulVec_injective
    funext y i
    have eq := h (Pi.single i 1) y
    rw [adj, single_dotProduct, single_dotProduct, one_mul, one_mul] at eq
    rw [one_mulVec]
    exact eq

end Arche.Lessons.Astra.ClaimsCatBidualDual2.Arrow
