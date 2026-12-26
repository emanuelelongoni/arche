import Arche.Lessons.Astra.AnaStepsComputation1.Shared

namespace Arche.Lessons.Astra.AnaStepsComputation1.Growth

open Finset Set Shared

/-- Subtract one computed step from an exact step with a local defect.
Each old error enters with its own weight and one factor of the step size. -/
theorem rhs_bound {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {m N i : ℕ} (b : ℕ → ℝ) {T L R : ℝ} (ht : 0 < T) (hn : 0 < N) (hl : 0 ≤ L)
    (hi : i + m ≤ N) (f : ℝ → V → V)
    (lip : ∀ t ∈ Icc 0 T, ∀ x w, ‖f t x - f t w‖ ≤ L * ‖x-w‖)
    (y z : ℕ → V) (close : ∀ j < m, ‖y (i+j) - z (i+j)‖ ≤ R)
    (a : ℕ → ℝ) (δ : ℝ)
    (localErr : ‖lhs m a y i - rhs m b f T N y i‖ ≤ T / N * δ)
    (step : lhs m a z i = rhs m b f T N z i) :
    ‖lhs m a (fun k => y k - z k) i‖ ≤
      T / N * δ + T / N * L * (∑ j ∈ range m, |b j|) * R := by
  have hdiff : lhs m a (fun k => y k - z k) i =
      (lhs m a y i - rhs m b f T N y i) + (rhs m b f T N y i - rhs m b f T N z i) := by
    rw [← step, sub_add_sub_cancel]
    simp only [lhs, smul_sub, Finset.sum_sub_distrib]
  rw [hdiff]
  apply (norm_add_le _ _).trans
  apply add_le_add localErr
  have hs : 0 ≤ T / N := by positivity
  unfold rhs
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg hs, ← Finset.sum_sub_distrib,
    show T / N * L * (∑ j ∈ range m, |b j|) * R =
      T / N * ((∑ j ∈ range m, |b j|) * (L * R)) by ring]
  apply mul_le_mul_of_nonneg_left _ hs
  apply (norm_sum_le _ _).trans
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j hj
  have hjm := mem_range.mp hj
  have htj : time T N (i+j) ∈ Icc 0 T := by
    refine ⟨mul_nonneg (Nat.cast_nonneg _) hs, ?_⟩
    rw [time, ← mul_div_assoc, div_le_iff₀ (by positivity), mul_comm T]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show i+j ≤ N by omega)) ht.le
  rw [← smul_sub, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left
    ((lip _ htj _ _).trans (mul_le_mul_of_nonneg_left (close j hjm) hl)) (abs_nonneg _)

end Arche.Lessons.Astra.AnaStepsComputation1.Growth
