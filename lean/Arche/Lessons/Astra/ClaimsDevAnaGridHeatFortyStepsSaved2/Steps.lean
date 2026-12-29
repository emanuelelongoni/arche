import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaGridHeatFortyStepsSaved2.Steps

/-- Even varying time steps must each satisfy the stability bound. -/
def feasible (pieces n : ℕ) := ∃ k : Fin n → ℝ,
  (∀ i, 0 < k i ∧ k i / (1 / (pieces : ℝ))^2 ≤ 1/2) ∧ ∑ i, k i = 1/5

lemma least {pieces n : ℕ} {d : ℝ} (pos : 0 < d)
    (bound : (1 / (pieces : ℝ))^2 / 2 = d) (duration : n * d = 1/5) :
    IsLeast {j | feasible pieces j} n := by
  have hp : 0 < (1 / (pieces : ℝ))^2 := by linarith
  refine ⟨⟨fun _ => d,fun _ => ⟨pos,(div_le_iff₀ hp).mpr (by linarith)⟩,
    by simpa using duration⟩,?_⟩
  rintro j ⟨k,hk,he⟩
  have hi : ∑ i, k i ≤ ∑ _ : Fin j, d := Finset.sum_le_sum fun i _ => by
    have := (div_le_iff₀ hp).mp (hk i).2
    linarith
  rw [he,← duration,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hi
  exact_mod_cast (le_of_mul_le_mul_right hi pos)

theorem certificate :
    (1 / (50:ℝ))^2 = 1/2500 ∧ (1 / (100:ℝ))^2 = (1 / (50:ℝ))^2 / 4 ∧
    IsLeast {j | feasible 50 j} 1000 ∧ IsLeast {j | feasible 100 j} (4*1000) ∧
    100 * (4*1000) = 8 * (50*1000 : ℕ) := by
  exact ⟨by norm_num,by norm_num,least (d := 1/5000) (by norm_num) (by norm_num) (by norm_num),
    least (d := 1/20000) (by norm_num) (by norm_num) (by norm_num),by decide⟩

end Arche.Lessons.Astra.ClaimsDevAnaGridHeatFortyStepsSaved2.Steps
