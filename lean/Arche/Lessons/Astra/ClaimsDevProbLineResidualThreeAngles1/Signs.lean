import Mathlib

set_option autoImplicit false
noncomputable section

namespace Arche.Lessons.Astra.ClaimsDevProbLineResidualThreeAngles1.Signs

def outcomes : Finset ℝ := {1, -1}

/-- The product law on the two signs. -/
def joint (x y : ℝ) : ℝ :=
  (if x ∈ outcomes then 1 / 2 else 0) * (if y ∈ outcomes then 1 / 2 else 0)

/-- Both measurements are fitted by their common average. -/
def residualSq (m x y : ℝ) : ℝ :=
  let avg := ((m + x) + (m + y)) / 2
  ((m + x) - avg)^2 + ((m + y) - avg)^2

theorem signs (m : ℝ) :
    (∑ x ∈ outcomes, ∑ y ∈ outcomes, joint x y) = 1 ∧
    (∀ x ∈ outcomes, (∑ y ∈ outcomes, joint x y) = 1 / 2) ∧
    (∀ y ∈ outcomes, (∑ x ∈ outcomes, joint x y) = 1 / 2) ∧
    (∀ x ∈ outcomes, ∀ y ∈ outcomes, residualSq m x y = if x = y then 0 else 2) ∧
    (∑ x ∈ outcomes, ∑ y ∈ outcomes, joint x y * residualSq m x y) = 1 := by
  have casesSq : ∀ x ∈ outcomes, ∀ y ∈ outcomes,
      residualSq m x y = if x = y then 0 else 2 := by
    simp only [outcomes, Finset.mem_insert, Finset.mem_singleton]
    rintro x (rfl | rfl) y (rfl | rfl) <;> norm_num [residualSq] <;> ring
  refine ⟨?_, ?_, ?_, casesSq, ?_⟩
  · norm_num [outcomes, joint]
  · norm_num [outcomes, joint]
  · norm_num [outcomes, joint]
  · simp +contextual only [casesSq]
    norm_num [outcomes, joint]

end Arche.Lessons.Astra.ClaimsDevProbLineResidualThreeAngles1.Signs
