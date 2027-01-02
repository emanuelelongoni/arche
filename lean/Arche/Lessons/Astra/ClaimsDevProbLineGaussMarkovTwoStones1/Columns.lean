import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Arche.Lessons.Astra.ClaimsDevProbLineGaussMarkovTwoStones1.Columns

/-- Equality in the bound on the weights forces both a full column and proportional weights.
The two nonnegative terms measure the two possible sources of slack. -/
lemma sharp (a x : Fin 3 → ℝ) (hx : ∀ i, x i = -1 ∨ x i = 0 ∨ x i = 1)
    (product : ∑ i, a i * x i = 1) (length : ∑ i, (a i) ^ 2 = 1 / 3) :
    ∀ i, (x i = -1 ∨ x i = 1) ∧ 3 * a i = x i := by
  have bound (i : Fin 3) : x i ^ 2 ≤ 1 := by
    rcases hx i with h | h | h <;> norm_num [h]
  let slack (i : Fin 3) := (3 * a i - x i) ^ 2 + (1 - x i ^ 2)
  have nonneg (i : Fin 3) (_ : i ∈ Finset.univ) : 0 ≤ slack i :=
    add_nonneg (sq_nonneg _) (sub_nonneg.mpr (bound i))
  have zero : ∑ i, slack i = 0 := by
    calc
      _ = ∑ i, (9 * a i ^ 2 - 6 * (a i * x i) + 1) := by
        apply Finset.sum_congr rfl
        intro i _
        unfold slack
        ring
      _ = 0 := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          ← Finset.mul_sum, length, product]
        norm_num
  intro i
  have hi := (Finset.sum_eq_zero_iff_of_nonneg nonneg).mp zero i (Finset.mem_univ _)
  unfold slack at hi
  have hsq := sq_nonneg (3 * a i - x i)
  constructor
  · rcases hx i with h | h | h
    · exact .inl h
    · rw [h] at hi hsq
      linarith
    · exact .inr h
  · nlinarith [bound i]

lemma sign_product {x y : ℝ} (hx : x = -1 ∨ x = 1) (hy : y = -1 ∨ y = 1) :
    x * y = -1 ∨ x * y = 1 := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num

/-- X j is column j of the weighing plan, and a j is its proposed list of weights. -/
theorem m4 (X : Fin 3 → Fin 3 → ℝ)
    (hX : ∀ j i, X j i = -1 ∨ X j i = 0 ∨ X j i = 1) :
    ¬ ∃ a : Fin 3 → Fin 3 → ℝ,
      (∀ j k, ∑ i, a j i * X k i = if j = k then 1 else 0) ∧
      (∀ j, ∑ i, (a j i) ^ 2 = 1 / 3) := by
  rintro ⟨a, prod, len⟩
  have eq (j : Fin 3) := sharp (a j) (X j) (hX j) (by simpa using prod j j) (len j)
  have perp : ∑ i, X 0 i * X 1 i = 0 := by
    calc
      _ = 3 * ∑ i, a 0 i * X 1 i := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [← mul_assoc, (eq 0 i).2]
      _ = 0 := by rw [prod]; norm_num
  have odd (i : Fin 3) := sign_product (eq 0 i).1 (eq 1 i).1
  rw [Fin.sum_univ_three] at perp
  rcases odd 0 with h | h <;> rcases odd 1 with k | k <;> rcases odd 2 with l | l <;>
    rw [h, k, l] at perp <;> norm_num at perp

end Arche.Lessons.Astra.ClaimsDevProbLineGaussMarkovTwoStones1.Columns
