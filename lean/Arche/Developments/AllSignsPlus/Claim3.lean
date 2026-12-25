import Arche.Lessons.Tilings.Counts
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Basic.Complex.Basic

set_option autoImplicit false

namespace Arche.Developments.AllSignsPlus.Claim3

open Arche.Lessons.Tilings Shared Counts

/-!
Certificate for the claim `m3` of `dev.lin.det.permanent.all-signs-plus`, stated in the section
"Signs put in by hand".

Squares, neighbours and tilings are those of `Arche.Lessons.Tilings.Shared`: a square is a pair of
integers, and a tiling is a set of dominoes in the region such that each square of the region is
in exactly one of them. The first number is the column, the second one is the row, counted from
the top.
-/

/-- The board with two rows and three columns. -/
def board : Finset Cell := Finset.Ico 0 3 ×ˢ Finset.Ico 0 2

/-- The black squares in the order of the text: upper left, upper right, lower middle. -/
def black : Fin 3 → Cell := ![(0, 0), (2, 0), (1, 1)]

/-- The white squares in the order of the text: upper middle, lower left, lower right. -/
def white : Fin 3 → Cell := ![(1, 0), (0, 1), (2, 1)]

/-- The matrix of the text. -/
def K : Matrix (Fin 3) (Fin 3) ℂ := !![1, Complex.I, 0; 1, 0, Complex.I; Complex.I, 1, 1]

/-- The number of the tilings of the board. -/
theorem count_board : count board = 3 := by
  rw [count_cases (0, 0) (0, 1) (1, 0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)]
  rw [count_cases (R := board \ {(0, 0), (0, 1)}) (1, 0) (1, 1) (2, 0) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)]
  rw [count_forced (R := board \ {(0, 0), (1, 0)}) (0, 1) (1, 1) (by decide) (by decide)
    (by decide) (by decide)]
  rw [count_forced (R := (board \ {(0, 0), (0, 1)}) \ {(1, 0), (1, 1)}) (2, 0) (2, 1)
    (by decide) (by decide) (by decide) (by decide)]
  rw [count_forced (R := (board \ {(0, 0), (0, 1)}) \ {(1, 0), (2, 0)}) (1, 1) (2, 1)
    (by decide) (by decide) (by decide) (by decide)]
  rw [count_forced (R := (board \ {(0, 0), (1, 0)}) \ {(0, 1), (1, 1)}) (2, 0) (2, 1)
    (by decide) (by decide) (by decide) (by decide)]
  have e1 : ((board \ {(0, 0), (0, 1)}) \ {(1, 0), (1, 1)}) \ {(2, 0), (2, 1)} = ∅ := by decide
  have e2 : ((board \ {(0, 0), (0, 1)}) \ {(1, 0), (2, 0)}) \ {(1, 1), (2, 1)} = ∅ := by decide
  have e3 : ((board \ {(0, 0), (1, 0)}) \ {(0, 1), (1, 1)}) \ {(2, 0), (2, 1)} = ∅ := by decide
  rw [e1, e2, e3, count_empty]

/-- The claim `m3`. -/
theorem certificate :
    -- the lists name each black and each white square of the board once
    (Function.Injective black ∧ ∀ c, c ∈ Set.range black ↔ c ∈ board ∧ Black c) ∧
    (Function.Injective white ∧ ∀ c, c ∈ Set.range white ↔ c ∈ board ∧ ¬ Black c) ∧
    -- `K` has 1 for neighbours in a row, i for neighbours in a column, and 0 otherwise
    (∀ b w, K b w = if RowAdj (black b) (white w) then 1
      else if ColAdj (black b) (white w) then Complex.I else 0) ∧
    -- its determinant
    K.det = -3 * Complex.I ∧
    -- the board has exactly three tilings
    {T | IsTiling board T}.ncard = 3 ∧
    -- 32! has 36 digits
    (Nat.digits 10 (Nat.factorial 32)).length = 36 := by
  refine ⟨⟨by decide, ?_⟩, ⟨by decide, ?_⟩, ?_, ?_, count_board, ?_⟩
  · rintro ⟨x, y⟩
    simp [black, board, Black]
    omega
  · rintro ⟨x, y⟩
    simp [white, board, Black]
    omega
  · intro b w
    fin_cases b <;> fin_cases w <;> simp [K, black, white, RowAdj, ColAdj]
  · rw [Matrix.det_fin_three]
    simp [K]
    ring
  · norm_num [Nat.factorial]

end Arche.Developments.AllSignsPlus.Claim3
