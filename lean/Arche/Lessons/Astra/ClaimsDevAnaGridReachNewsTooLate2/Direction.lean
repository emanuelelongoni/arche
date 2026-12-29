import Arche.Lessons.Astra.ClaimsDevAnaGridReachNewsTooLate2.Left
import Arche.Lessons.Astra.ClaimsDevAnaGridReachNewsTooLate2.Blast

open Filter Topology
open scoped Real ContDiff
namespace Arche.Lessons.Astra.ClaimsDevAnaGridReachNewsTooLate2.Direction
open _root_.Arche.Lessons.Astra.ClaimsDevAnaGridReachNewsTooLate2.Left

theorem certificate :
    (∀ (f : ℝ → ℝ) (M : ℝ), Regular f M → ∀ d : ℝ,
      Tendsto (fun h => M*d*h/2) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
      ∀ h : ℝ, 0 < h → ∀ n : ℕ, n*h/2 = d → ∀ x : ℝ,
        |(up h)^[n] f x - f (x+d)| ≤ M*d*h/2) ∧
    (∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∃ M, Regular f M) ∧
      ∀ n : ℕ, 0 < n → ∀ h : ℝ, 0 < h → n*h/2 = 1 →
        |(down h)^[n] f 0 - f 1| = 1 ∧ |(away h)^[n] f 0 - f 1| = 1) ∧
    (∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ Function.Periodic f (2*π) ∧
      (∃ M, ∀ x, |deriv (deriv f) x| ≤ M) ∧ ∀ B : ℝ, ∀ N : ℕ, ∃ n : ℕ, N < n ∧
      ∃ j : ℕ, j < 4*n ∧
        let h := 2*π/(4*(n:ℝ))
        B < |(Blast.rule h)^[n] f (j*h) - f (j*h + π/4)|) :=
  ⟨fun _ _ hf => good hf,fail,Blast.sampled⟩

end Arche.Lessons.Astra.ClaimsDevAnaGridReachNewsTooLate2.Direction
