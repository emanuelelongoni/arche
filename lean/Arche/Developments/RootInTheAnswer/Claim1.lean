import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

namespace Arche.Developments.RootInTheAnswer.Claim1

open Matrix

/-!
Certificate for the claim `m1` of `dev.lin.rank.minors.root-in-the-answer`, stated in the opening
and in the section "Take the root apart".
-/

/-- The four numbers `x, y, z, w` satisfy the two equations of the opening. -/
def Solves (x y z w : ℝ) : Prop := x + y - z = 0 ∧ z + w - 3 * y = 0

/-- If `p + √2 q = 0` for rational numbers `p` and `q`, both are 0. -/
theorem both_zero {p q : ℚ} (h : (p : ℝ) + √2 * (q : ℝ) = 0) : p = 0 ∧ q = 0 := by
  have hq : q = 0 := by
    by_contra hq
    have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq
    refine irrational_sqrt_two ⟨-p / q, ?_⟩
    push_cast
    rw [div_eq_iff hq']
    linear_combination -h
  subst hq
  refine ⟨?_, rfl⟩
  simpa using h

/-- The claim `m1`. -/
theorem certificate :
    -- the solution with `√2`, and the two integer solutions that it contains
    Solves √2 1 (1 + √2) (2 - √2) ∧ Solves 0 1 1 2 ∧ Solves 1 0 1 (-1) ∧
    -- the root taken apart
    ((![√2, 1, 1 + √2, 2 - √2] : Fin 4 → ℝ) = ![0, 1, 1, 2] + √2 • ![1, 0, 1, -1]) ∧
    -- a rational matrix of any size that sends `a + √2 b` to 0 sends `a` and `b` to 0
    (∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℚ) (a b : Fin n → ℚ),
      (A.map (fun q : ℚ => (q : ℝ))) *ᵥ (fun j => (a j : ℝ) + √2 * (b j : ℝ)) = 0 →
        A *ᵥ a = 0 ∧ A *ᵥ b = 0) := by
  refine ⟨⟨by ring, by ring⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ?_, ?_⟩
  · ext i
    fin_cases i <;> simp [sub_eq_add_neg]
  · intro m n A a b h
    have key : ∀ i, (A *ᵥ a) i = 0 ∧ (A *ᵥ b) i = 0 := by
      intro i
      apply both_zero
      have hi := congrFun h i
      simp only [mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply] at hi ⊢
      push_cast
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← hi]
      exact Finset.sum_congr rfl fun j _ => by ring
    exact ⟨funext fun i => (key i).1, funext fun i => (key i).2⟩

end Arche.Developments.RootInTheAnswer.Claim1
