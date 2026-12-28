import Mathlib

set_option autoImplicit false
namespace Arche.Lessons.Astra.ClaimsDevGeoEightPerfectNothingLost1.Shared
noncomputable section

open MeasureTheory
open scoped FourierTransform
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
variable {n : ℕ}

def lift (f : E n → ℝ) : E n → ℂ := fun x => f x

def Decay (C : ℝ) (g : E n → ℂ) : Prop :=
  ∀ x, ‖g x‖ ≤ C * (1 + ‖x‖) ^ (-(n + 1 : ℝ))

def Radial {α : Type*} (f : E n → α) : Prop :=
  ∀ x y, ‖x‖ = ‖y‖ → f x = f y

lemma Decay.integrable {C : ℝ} {g : E n → ℂ} (h : Decay C g) (hc : Continuous g) :
    Integrable g := by
  exact ((integrable_one_add_norm (E := E n) (μ := volume) (r := (n : ℝ)+1)
    (by simp [E])).const_mul C).mono' hc.aestronglyMeasurable (Filter.Eventually.of_forall h)



end
end Arche.Lessons.Astra.ClaimsDevGeoEightPerfectNothingLost1.Shared
