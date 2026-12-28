import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevLinNumericOrthogonalErrorCarriedBack1.Home

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Steps are indexed from 0, so step i sends a i to a (i+1) before its error. -/
def steps (G : ℕ → E →ₗᵢ[ℝ] E) : ℕ → E →ₗᵢ[ℝ] E
  | 0 => LinearIsometry.id
  | i+1 => (G i).comp (steps G i)

theorem certificate (k : ℕ) (η : ℝ) (G : ℕ → E →ₗᵢ[ℝ] E) (a f : ℕ → E)
    (ha : ∀ i < k, a (i+1) = G i (a i) + f i)
    (hf : ∀ i < k, ‖f i‖ ≤ η * ‖a i‖) :
    ∃ e, a k = steps G k (a 0 + e) ∧ ‖e‖ ≤ ((1 + η)^k - 1) * ‖a 0‖ := by
  by_cases hz : a 0 = 0
  · have zero (i : ℕ) (hi : i ≤ k) : a i = 0 := by
      induction i with
      | zero => exact hz
      | succ i ih =>
        have h := ih (by omega)
        have z : f i = 0 := norm_le_zero_iff.mp (by simpa [h] using hf i hi)
        simp [ha i hi, h, z]
    exact ⟨0, by simp [zero k le_rfl, hz], by simp [hz]⟩
  induction k with
  | zero => exact ⟨0, by simp [steps], by simp⟩
  | succ k ih =>
    have hη : 0 ≤ η := nonneg_of_mul_nonneg_left
      ((norm_nonneg _).trans (hf 0 (Nat.zero_lt_succ k))) (norm_pos_iff.mpr hz)
    obtain ⟨e, he, be⟩ := ih (fun i h => ha i (by omega)) (fun i h => hf i (by omega))
    have bs : ‖a k‖ ≤ (1 + η)^k * ‖a 0‖ := by
      rw [he, LinearIsometry.norm_map]
      exact (norm_add_le _ _).trans (by linarith)
    have onto : Function.Surjective (steps G (k+1)).toLinearMap :=
      LinearMap.injective_iff_surjective.mp (steps G (k+1)).injective
    obtain ⟨u, hu⟩ := onto (f k)
    change steps G (k+1) u = f k at hu
    refine ⟨e + u, ?_, ?_⟩
    · rw [← add_assoc, map_add, hu, ha k (by omega), he]
      rfl
    · refine (norm_add_le _ _).trans ?_
      have bu : ‖u‖ ≤ η * ((1+η)^k * ‖a 0‖) := by
        rw [← (steps G (k+1)).norm_map u, hu]
        exact (hf k (by omega)).trans (mul_le_mul_of_nonneg_left bs hη)
      exact (add_le_add be bu).trans (by rw [pow_succ]; right; ring)

end Arche.Lessons.Astra.ClaimsDevLinNumericOrthogonalErrorCarriedBack1.Home
