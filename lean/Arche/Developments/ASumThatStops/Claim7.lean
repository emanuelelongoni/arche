import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Nilpotent.Basic

set_option autoImplicit false

namespace Arche.Developments.ASumThatStops.Claim7

/-!
Certificate for the claim `m7` of `dev.ring.cancel.paths.a-sum-that-stops`, stated in the problem
"A unit and a nilpotent".
-/

/-- The claim `m7`. The ring in the first part need not be commutative. -/
theorem certificate :
    (∀ (R : Type*) [Ring R] (u a : R), IsUnit u → IsNilpotent a → u * a = a * u →
      IsUnit (u + a)) ∧
    (let u : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
      let a : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 0, 0]
      u ^ 2 = 1 ∧ a ^ 2 = 0 ∧ ¬ IsUnit (u + a)) := by
  refine ⟨fun R _ u a hu ha h => ?_, ?_, ?_, ?_⟩
  · exact ha.isUnit_add_left_of_commute hu h.symm
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [sq]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [sq]
  · rw [Matrix.isUnit_iff_isUnit_det]
    simp [Matrix.det_fin_two]

end Arche.Developments.ASumThatStops.Claim7
