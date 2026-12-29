import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevAnaGridLaxWaveNobodyPutIn2.Alternating
open MeasureTheory Set Real Filter Topology
noncomputable section

def step (r : ℝ) (u : ℤ → ℝ) (j : ℤ) := (1-r)*u j + r*u (j-1)

theorem certificate (u : ℤ → ℝ) (h : ∀ j, u (j-1) = -u j) (j : ℤ) :
    (∀ r, step r u j = (1-2*r)*u j) ∧
    step (1/2) u j = 0 ∧ step 1 u j = -u j ∧ step (3/2) u j = -2*u j := by
  unfold step
  rw [h]
  refine ⟨fun r => ?_, ?_, ?_, ?_⟩ <;> ring

end
end Arche.Lessons.Astra.ClaimsDevAnaGridLaxWaveNobodyPutIn2.Alternating
