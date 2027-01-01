import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.OverTheEdge.Claim11

/-!
Certificate for the claim `m11` of `dev.ana.series.blocks.over-the-edge`, stated in the margin note
on books side by side.

Places are measured on a line that points away from the table, whose edge is at `0`: the table
covers the places `≤ 0`. A book has length 1 and is given by the place of its left end.
-/

open Set

/-- What a book with the left end `x` covers. -/
def book (x : ℝ) : Set ℝ := Icc x (x + 1)

/-- The middle of a book with the left end `x`. The claim assumes that its centre of gravity lies there. -/
noncomputable def centre (x : ℝ) : ℝ := x + 1 / 2

/-- The left ends of the three books: first the one on the table, then the two that lie on it. -/
noncomputable def left : Fin 3 → ℝ := ![-1 / 2, -1, 0]

/-- The claim `m11`. -/
theorem certificate :
    -- what the three books cover
    book (left 0) = Icc (-1 / 2) (1 / 2) ∧ book (left 1) = Icc (-1) 0 ∧
      book (left 2) = Icc 0 1 ∧
    -- the two upper books lie side by side: they share no more than an end
    book (left 1) ∩ book (left 2) = {0} ∧
    -- the centre of each of the two lies at an end of the first book
    centre (left 1) = left 0 ∧ centre (left 2) = left 0 + 1 ∧
    -- the common centre of all three lies at the edge of the table
    (∑ i, centre (left i)) / 3 = 0 ∧
    -- no place of the last book is to the left of the edge, where it begins, and it reaches 1
    (∀ x ∈ book (left 2), 0 ≤ x) ∧ IsGreatest (book (left 2)) 1 := by
  have b0 : book (left 0) = Icc (-1 / 2) (1 / 2) := by
    simp only [book, left, Matrix.cons_val]
    norm_num
  have b1 : book (left 1) = Icc (-1) 0 := by
    simp only [book, left, Matrix.cons_val]
    norm_num
  have b2 : book (left 2) = Icc 0 1 := by
    simp only [book, left, Matrix.cons_val]
    norm_num
  refine ⟨b0, b1, b2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [b1, b2, Icc_inter_Icc_eq_singleton (by norm_num) (by norm_num)]
  · simp only [centre, left, Matrix.cons_val]
    norm_num
  · simp only [centre, left, Matrix.cons_val]
    norm_num
  · simp only [Fin.sum_univ_three, centre, left, Matrix.cons_val]
    norm_num
  · rw [b2]
    exact fun x hx => hx.1
  · rw [b2]
    exact isGreatest_Icc (by norm_num)

end Arche.Developments.OverTheEdge.Claim11
