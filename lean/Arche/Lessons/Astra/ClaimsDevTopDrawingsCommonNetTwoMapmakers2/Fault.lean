import Arche.Lessons.Astra.ClaimsDevTopDrawingsCommonNetTwoMapmakers2.Rolle
import Arche.Lessons.Astra.ClaimsDevTopDrawingsCommonNetTwoMapmakers2.Wave
namespace Arche.Lessons.Astra.ClaimsDevTopDrawingsCommonNetTwoMapmakers2.Fault
noncomputable section
open Filter Set
open scoped Topology ContDiff
theorem certificate :
    (∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → {x ∈ Icc (0:ℝ) 1 | f x = 0}.Infinite →
      ∃ p ∈ Icc (0:ℝ) 1, (∃ x : ℕ → ℝ, Function.Injective x ∧
        (∀ n, x n ∈ Icc (0:ℝ) 1 ∧ f (x n) = 0) ∧ Tendsto x atTop (𝓝 p)) ∧
        (∀ k : ℕ, iteratedDeriv k f p = 0)) ∧
    Wave.wave 0 = 0 ∧ ContDiff ℝ ∞ Wave.wave ∧
    (∀ n, iteratedDeriv n Wave.wave 0 = 0) ∧
    {x ∈ Icc (0:ℝ) 1 | Wave.wave x = 0}.Infinite ∧
    (∀ a b : ℝ, a < b → ∃ x ∈ Ioo a b, Wave.wave x ≠ 0) ∧
    ¬ (Wave.wave =ᶠ[𝓝 0] fun _ => 0) :=
  ⟨Rolle.certificate, Wave.certificate⟩
end
end Arche.Lessons.Astra.ClaimsDevTopDrawingsCommonNetTwoMapmakers2.Fault
