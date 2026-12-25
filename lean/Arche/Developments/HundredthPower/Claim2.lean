import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

set_option autoImplicit false

namespace Arche.Developments.HundredthPower.Claim2

/-!
Certificate for the claim `m2` of `dev.lin.annihilate.nilpotent.hundredth-power`, stated in the
section "Every size".
-/

/-- The matrix that turns a plane by a right angle and sends the third axis to 0. -/
def M : Matrix (Fin 3) (Fin 3) ℝ := !![0, -1, 0; 1, 0, 0; 0, 0, 0]

/-- The fifth power of the matrix is the matrix itself. -/
theorem M_pow_five : M ^ 5 = M := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [M, pow_succ, Matrix.mul_apply, Fin.sum_univ_three]

/-- A real number `c` is an eigenvalue of the matrix (there is a real vector `v`, not 0, with
`M v = c v`) exactly if `c = 0`. No power of the matrix is 0. -/
theorem certificate :
    (∀ c : ℝ, (∃ v : Fin 3 → ℝ, v ≠ 0 ∧ M.mulVec v = c • v) ↔ c = 0) ∧
    ∀ k : ℕ, M ^ k ≠ 0 := by
  constructor
  · intro c
    constructor
    · rintro ⟨v, hv, h⟩
      by_contra hc
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      have h2 := congrFun h 2
      simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0 h1 h2
      have hpos : c ^ 2 + 1 ≠ 0 := by positivity
      have e0 : v 0 = 0 := by
        refine (mul_eq_zero.1 (?_ : (c ^ 2 + 1) * v 0 = 0)).resolve_left hpos
        linear_combination h1 - c * h0
      have e1 : v 1 = 0 := by
        rw [e0, mul_zero] at h0
        exact neg_eq_zero.1 h0
      have e2 : v 2 = 0 := h2.resolve_left hc
      apply hv
      ext i
      fin_cases i
      · exact e0
      · exact e1
      · exact e2
    · rintro rfl
      refine ⟨![0, 0, 1], fun h => ?_, ?_⟩
      · simpa using congrFun h 2
      · ext i
        fin_cases i <;> simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · intro k hk
    have per : ∀ m : ℕ, M ^ (4 * m + 1) = M := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [show 4 * (m + 1) + 1 = (4 * m + 1) + 4 by ring, pow_add, ih, ← pow_succ', M_pow_five]
    have h : M = 0 := by
      rw [← per k, show 4 * k + 1 = k + (3 * k + 1) by ring, pow_add, hk, zero_mul]
    simpa [M] using congrFun (congrFun h 1) 0

end Arche.Developments.HundredthPower.Claim2
