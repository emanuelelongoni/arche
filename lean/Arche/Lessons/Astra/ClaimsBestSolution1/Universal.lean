import Mathlib

set_option autoImplicit false
namespace Arche.Lessons.Astra.ClaimsBestSolution1.Universal
noncomputable section

theorem walk {X : Type*} (base : X) (step : X → X) :
    ∃! f : ℕ → X, f 0 = base ∧ ∀ n, f (n+1) = step (f n) := by
  refine ⟨fun n => step^[n] base, ⟨rfl, fun n => Function.iterate_succ_apply' step n base⟩, ?_⟩
  rintro f ⟨h0,hs⟩
  funext n
  induction n with
  | zero => exact h0
  | succ n ih => rw [hs, ih, Function.iterate_succ_apply']

end
end Arche.Lessons.Astra.ClaimsBestSolution1.Universal
