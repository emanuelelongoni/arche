import Mathlib

namespace Arche.Lessons.Astra.ProbFamilies1.Shared

open MeasureTheory
noncomputable section

variable {X : Type*} [MeasurableSpace X] {d : ℕ} (μ : Measure X) (T : X → Fin d → ℝ)

def weight (η : Fin d → ℝ) (x : X) := Real.exp (η ⬝ᵥ T x)

def H := {η | Integrable (weight T η) μ}

def Z (η : Fin d → ℝ) := ∫ x, weight T η x ∂μ

def A (η : Fin d → ℝ) := Real.log (Z μ T η)

/-- The unnormalized mixed moment, including the empty product. -/
def M (l : List (Fin d)) (η : Fin d → ℝ) :=
  ∫ x, (l.map (T x)).prod * weight T η x ∂μ

lemma M_nil : M μ T [] = Z μ T := by
  ext η
  simp [M, Z]

variable {μ T}

lemma Z_pos (hμ : 0 < μ Set.univ) {η : Fin d → ℝ} (he : η ∈ H μ T) :
    0 < Z μ T η := by
  rw [Z, integral_pos_iff_support_of_nonneg (f := weight T η) (fun _ => (Real.exp_pos _).le) he]
  simpa [Function.support, weight, Real.exp_ne_zero] using hμ

end
end Arche.Lessons.Astra.ProbFamilies1.Shared
