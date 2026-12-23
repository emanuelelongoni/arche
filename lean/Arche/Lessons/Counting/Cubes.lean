import Mathlib

namespace Arche.Lessons.Counting.Cubes
open Finset
def side (n : ℕ) := ∑ i ∈ range n, (i+1)
def table (n : ℕ) := ∑ i ∈ range n, ∑ j ∈ range n, (i+1)*(j+1)

lemma square (n : ℕ) : table n = side n ^ 2 := by
  simp [table, side, sq, sum_mul, mul_sum]
  exact sum_comm

lemma reverse (n : ℕ) : side n + side n = n*(n+1) := by
  unfold side
  conv => lhs; rhs; rw [← sum_range_reflect]
  rw [← sum_add_distrib]
  calc
    _ = ∑ _i ∈ range n, (n+1) := sum_congr rfl fun i hi => by
      have := mem_range.mp hi
      omega
    _ = _ := by simp

lemma corner (n : ℕ) : table (n+1) = table n + (n+1)^3 := by
  have row : side (n+1) = side n + (n+1) := sum_range_succ _ _
  have strip : (n+1)*side n + (n+1)*side (n+1) = (n+1)^3 := by
    have both := congrArg (fun x => (n+1)*x) (reverse (n+1))
    rw [row] at both ⊢
    nlinarith only [both]
  rw [square, square, ← strip, row]
  ring

/-- comb.count.cubes.proof. Add successive outer rows and columns, omitting
the duplicate corner from the shorter arm. -/
theorem cubes (n : ℕ) :
    (∑ i ∈ range n, (i+1)^3) = side n ^ 2 ∧ side n ^ 2 = (n*(n+1)/2)^2 := by
  have partition : (∑ i ∈ range n, (i+1)^3) = table n := by
    induction n with
    | zero => simp [table]
    | succ n ih => rw [sum_range_succ, ih, corner]
  exact ⟨partition.trans (square n), congrArg (· ^ 2) (by have := reverse n; omega)⟩
end Arche.Lessons.Counting.Cubes
