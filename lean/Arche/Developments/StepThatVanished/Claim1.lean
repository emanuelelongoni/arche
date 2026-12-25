import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

set_option autoImplicit false

/-!
Certificate for the claim `m1` of `dev.ana.linearise.derivative.step-that-vanished`, stated in the
opening and in the first pause of "Sort by size".
-/

namespace Arche.Developments.StepThatVanished.Claim1

open Matrix

/-- The mirror. -/
def S : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]

/-- `S H + H S`, entry by entry. -/
theorem sorted (p q r s : ℝ) :
    S * !![p, q; r, s] + !![p, q; r, s] * S = !![2 * p, 0; 0, -2 * s] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [S] <;> ring

/-- The claim `m1`. -/
theorem certificate :
    -- the square of the mirror
    S * S = 1 ∧
    -- the step with `0.01` off the diagonal has nearly vanished
    (S + !![0, 0.01; 0.01, 0]) * (S + !![0, 0.01; 0.01, 0]) = (1.0001 : ℝ) • 1 ∧
    -- the step with `0.01` in the first row and first column is doubled, up to `0.0001`
    (S + !![0.01, 0; 0, 0]) * (S + !![0.01, 0; 0, 0]) = 1 + !![0.0201, 0; 0, 0] ∧
    -- `S H`, `H S` and their sum
    (∀ p q r s : ℝ, S * !![p, q; r, s] = !![p, q; -r, -s] ∧
      !![p, q; r, s] * S = !![p, -q; r, -s] ∧
      S * !![p, q; r, s] + !![p, q; r, s] * S = !![2 * p, 0; 0, -2 * s]) ∧
    -- the steps that vanish
    (∀ p q r s : ℝ, S * !![p, q; r, s] + !![p, q; r, s] * S = 0 ↔ p = 0 ∧ s = 0) ∧
    -- no single matrix does it by multiplication on the left
    ¬ ∃ M : Matrix (Fin 2) (Fin 2) ℝ, ∀ H, M * H = S * H + H * S := by
  refine ⟨?_, ?_, ?_, fun p q r s => ⟨?_, ?_, sorted p q r s⟩, fun p q r s => ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [S, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [S, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [S, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [S, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [S, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [sorted]
    constructor
    · intro h
      have h1 := congrFun (congrFun h 0) 0
      have h2 := congrFun (congrFun h 1) 1
      simp at h1 h2
      exact ⟨h1, h2⟩
    · rintro ⟨rfl, rfl⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp
  · -- `H = 1` gives `M = 2 S`, and then the vanishing step gives `2 S H = 0`
    rintro ⟨M, h⟩
    have h1 := h 1
    rw [mul_one, mul_one, one_mul] at h1
    have h2 := h !![0, 1; 1, 0]
    rw [sorted, h1] at h2
    have h3 := congrFun (congrFun h2 0) 1
    simp [S, Matrix.mul_apply, Fin.sum_univ_two] at h3

end Arche.Developments.StepThatVanished.Claim1
