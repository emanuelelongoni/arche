import Arche.Lessons.Astra.AnaGridComputation2.Waves
import Arche.Lessons.Astra.AnaGridComputation2.Stability

namespace Arche.Lessons.Astra.AnaGridComputation2.Test
open Waves

theorem certificate :
    PartA ∧
    ∀ (r : ℝ → Rule) (T : ℝ), 0 < T →
      ((∃ K k₁ : ℝ, 0 < k₁ ∧ ∀ k : ℝ, 0 < k → k ≤ T → k ≤ k₁ →
        ∀ n : ℕ, n*k ≤ T → ‖S (r k) ^ n‖ ≤ K) ↔
      ∃ C k₁ : ℝ, 0 ≤ C ∧ 0 < k₁ ∧ ∀ k : ℝ, 0 < k → k ≤ T → k ≤ k₁ →
        ∀ j : ℤ, ‖g (r k) (j * (r k).h)‖ ≤ 1+C*k) := by
  refine ⟨Waves.certificate, ?_⟩
  intro r T hT
  exact Stability.test (fun k n => ‖S (r k) ^ n‖)
    (fun k j => ‖g (r k) (j * (r k).h)‖) (fun _ _ => norm_nonneg _)
    (fun k n => norm_lub (r k) n) T hT

end Arche.Lessons.Astra.AnaGridComputation2.Test
