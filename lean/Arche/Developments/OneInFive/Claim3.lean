import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

namespace Arche.Developments.OneInFive.Claim3

open Matrix

/-!
Certificate for the claim `m3` of `dev.lin.det.division.one-in-five`, stated in the section
"What is sent to zero?": the two examples, and matrices with two rows and two columns.
-/

/-- The claim `m3`. -/
theorem certificate :
    -- modulo 5 the matrix of the page sends the nonzero column `(1, 2)` to 0
    ((!![3, 1; 1, 2] : Matrix (Fin 2) (Fin 2) (ZMod 5)) *ᵥ ![1, 2] = 0 ∧
      (![1, 2] : Fin 2 → ZMod 5) ≠ 0) ∧
    -- modulo 6 multiplication by 2 sends 3 to 0, and neither 2 nor 3 is 0
    ((2 : ZMod 6) * 3 = 0 ∧ (2 : ZMod 6) ≠ 0 ∧ (3 : ZMod 6) ≠ 0) ∧
    -- two rows and two columns, over every commutative ring
    (∀ (R : Type*) [CommRing R] (a b c d r : R), r ≠ 0 → r * (!![a, b; c, d]).det = 0 →
      (r * a ≠ 0 ∨ r * b ≠ 0) →
      r • ![-b, a] ≠ 0 ∧ !![a, b; c, d] *ᵥ (r • ![-b, a]) = 0) := by
  refine ⟨by decide, by decide, fun R _ a b c d r _ hdet hrow => ⟨fun h => ?_, ?_⟩⟩
  · have h₀ := congrFun h 0
    have h₁ := congrFun h 1
    simp only [Pi.smul_apply, cons_val_zero, cons_val_one, smul_eq_mul, mul_neg, Pi.zero_apply,
      neg_eq_zero] at h₀ h₁
    exact hrow.elim (fun k => k h₁) (fun k => k h₀)
  · rw [det_fin_two_of] at hdet
    ext i
    fin_cases i
    · simp [mulVec, dotProduct, Fin.sum_univ_two]
      ring
    · simp [mulVec, dotProduct, Fin.sum_univ_two]
      linear_combination hdet

end Arche.Developments.OneInFive.Claim3
