import Mathlib

namespace Arche.Lessons.Symmetric.SFour
open Matrix

-- List boxes in row order. A filling is standard when every pair
-- lying in the same row or column is in increasing order.
abbrev Box := ℕ × ℕ

def boxes (rows : List ℕ) : List Box :=
  rows.zipIdx.flatMap fun (len,i) => (List.range len).map fun j => (i,j)

def increasing (a b : Box × ℕ) : Bool :=
  (a.1.1 != b.1.1 && a.1.2 != b.1.2) || decide (a.2 < b.2)

def standard : List (Box × ℕ) → Bool
  | [] => true
  | a :: l => l.all (increasing a) && standard l

def dimension (rows : List ℕ) :=
  ((List.range 4).permutations'.filter fun l => standard ((boxes rows).zip l)).length

def contents (rows : List ℕ) :=
  ((boxes rows).map fun p => (p.2 : ℤ) - p.1).sum

def shapes : List (List ℕ) := [[4],[3,1],[2,2],[2,1,1],[1,1,1,1]]

/-- x.grp.symmetric.s-four.solution, step 1. Trace is additive on
the family of transposition matrices. -/
theorem sumTrace {d : ℕ} (T : Fin 6 → Matrix (Fin d) (Fin d) ℂ) :
    trace (∑ i, T i) = ∑ i, trace (T i) := by
  simp [Matrix.trace, Matrix.diag_apply, Matrix.sum_apply]
  exact Finset.sum_comm

/-- x.grp.symmetric.s-four.solution, step 1. Trace of the scalar
operator determined by the contents. -/
theorem scalarTrace (r : List ℕ) :
    trace ((contents r : ℂ) • (1 : Matrix (Fin (dimension r)) (Fin (dimension r)) ℂ)) =
      (dimension r : ℂ) * contents r := by
  simp [Matrix.trace_smul, mul_comm]

/-- x.grp.symmetric.s-four.solution, step 2. Count the standard
fillings and sum the contents of the same diagrams. -/
theorem counts : shapes.map dimension = [1,3,2,3,1] ∧
    shapes.map contents = [6,2,0,-2,-6] := by
  constructor <;> decide +kernel

def quotient (r : List ℕ) : ℚ := (dimension r : ℚ) * contents r / Nat.choose 4 2

/-- x.grp.symmetric.s-four.solution, step 2. Divide each computed
scalar trace by the number of transpositions. -/
theorem values : shapes.map quotient = [1,1,0,-1,-1] := by
  have h := counts
  simp only [shapes, List.map_cons, List.map_nil, List.cons.injEq] at h
  norm_num [shapes, quotient, h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2.1,
    h.1.2.2.2.2.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
    h.2.2.2.2.2.1, Nat.choose]

open Equiv

def pairs := (Finset.univ : Finset (Fin 4 × Fin 4)).filter fun p => p.1 < p.2

/-- x.grp.symmetric.s-four.solution, step 1. In every complex
matrix representation of S4 the transposition sum has trace six
times the trace of the first transposition. -/
theorem transpositions {d : ℕ} (ρ : Perm (Fin 4) →* Matrix (Fin d) (Fin d) ℂ) :
    trace (∑ p ∈ pairs, ρ (swap p.1 p.2)) = 6 * trace (ρ (swap 0 1)) := by
  have count : pairs.card = 6 := by decide
  rw [Matrix.trace_sum]
  calc
    _ = ∑ _p ∈ pairs, trace (ρ (swap 0 1)) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      have ne := (Finset.mem_filter.mp hp).2.ne
      obtain ⟨g,hg⟩ := isConj_iff.mp (Perm.isConj_swap (by decide : (0 : Fin 4) ≠ 1) ne)
      rw [← hg, map_mul, map_mul, Matrix.trace_mul_comm, ← mul_assoc, ← map_mul,
        inv_mul_cancel, map_one, one_mul]
    _ = _ := by simp [count]

/-- x.grp.symmetric.s-four.solution. Equating the two traces is
equivalent to the numerical quotient computed in values. -/
theorem comparison (r : List ℕ)
    (ρ : Perm (Fin 4) →* Matrix (Fin (dimension r)) (Fin (dimension r)) ℂ) :
    trace (∑ p ∈ pairs, ρ (swap p.1 p.2)) =
      trace ((contents r : ℂ) • (1 : Matrix (Fin (dimension r)) (Fin (dimension r)) ℂ)) ↔
      trace (ρ (swap 0 1)) = (quotient r : ℂ) := by
  rw [transpositions, scalarTrace]
  unfold quotient
  push_cast
  norm_num [Nat.choose, eq_div_iff, mul_comm]

end Arche.Lessons.Symmetric.SFour
