import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.RootInTheAnswer.Claim6

open Matrix

/-!
Certificate for the claim `m6` of `dev.lin.rank.minors.root-in-the-answer`, the problem "Three
lines".
-/

/-- The claim `m6`: the determinant is 0 exactly if the three lines have a common point or all
pairs `(a i, b i)` are multiples of one pair `(p, q)`. That the pairs are not `(0, 0)` is a
hypothesis of the claim, but the proof does not use it. -/
theorem certificate (a b c : Fin 3 → ℝ) (_hab : ∀ i, (a i, b i) ≠ (0, 0)) :
    (Matrix.of fun i => ![a i, b i, c i]).det = 0 ↔
      (∃ x y : ℝ, ∀ i, a i * x + b i * y = c i) ∨
      (∃ p q : ℝ, ∀ i, ∃ t : ℝ, a i = t * p ∧ b i = t * q) := by
  constructor
  · intro hD
    obtain ⟨v, hv, h0⟩ := exists_mulVec_eq_zero_iff.2 hD
    have h : ∀ i, a i * v 0 + b i * v 1 + c i * v 2 = 0 := by
      intro i
      simpa [mulVec, dotProduct, Fin.sum_univ_three] using congrFun h0 i
    by_cases hz : v 2 = 0
    · -- `(v 0, v 1)` is the direction of all three lines
      right
      have hN : v 0 ^ 2 + v 1 ^ 2 ≠ 0 := by
        intro hN
        apply hv
        have h0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
        have h1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
        ext i
        fin_cases i <;> simp [h0, h1, hz]
      refine ⟨-v 1, v 0, fun i => ⟨(b i * v 0 - a i * v 1) / (v 0 ^ 2 + v 1 ^ 2), ?_, ?_⟩⟩
      · have hi := h i
        rw [hz] at hi
        field_simp
        linear_combination v 0 * hi
      · have hi := h i
        rw [hz] at hi
        field_simp
        linear_combination v 1 * hi
    · left
      refine ⟨-v 0 / v 2, -v 1 / v 2, fun i => ?_⟩
      field_simp
      linear_combination -h i
  · rintro (⟨x, y, h⟩ | ⟨p, q, h⟩)
    · rw [det_fin_three]
      simp only [of_apply, cons_val]
      rw [← h 0, ← h 1, ← h 2]
      ring
    · choose t ht using h
      rw [det_fin_three]
      simp only [of_apply, cons_val]
      rw [(ht 0).1, (ht 1).1, (ht 2).1, (ht 0).2, (ht 1).2, (ht 2).2]
      ring

end Arche.Developments.RootInTheAnswer.Claim6
