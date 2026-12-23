import Arche.Lessons.Tilings.Counts

/-!
# Domino tilings of a board with three rows

The boards are sets of squares, and the numbers `t n` and `u n` are the cardinalities of the
sets of their tilings.
-/

namespace Arche.Lessons.Tilings.ThreeRows

open Shared Counts

/-- The board with the rows `0, 1, 2` and the columns `x, …, m - 1`. -/
def board (x m : ℤ) : Finset Cell := Finset.Ico x m ×ˢ Finset.Ico 0 3

/-- The number of the tilings of the board with `3` rows and `2n` columns. -/
noncomputable def t (n : ℕ) : ℕ := count (board 0 (2 * n))

/-- The number of the tilings of the board with `3` rows and `2n - 1` columns without its upper
left corner square. -/
noncomputable def u (n : ℕ) : ℕ := count ((board 0 (2 * n - 1)).erase (0, 2))

/-- The translation by `x` columns. -/
def shift (x : ℤ) : Cell ≃ Cell := (Equiv.addRight x).prodCongr (Equiv.refl ℤ)
/-- The reflection that exchanges the lowest and the highest row. -/
def upside : Cell ≃ Cell := (Equiv.refl ℤ).prodCongr (Equiv.subLeft 2)
/-- The reflection that exchanges the columns `0` and `m`. -/
def mirror (m : ℤ) : Cell ≃ Cell := (Equiv.subLeft m).prodCongr (Equiv.refl ℤ)

lemma shift_adj (x : ℤ) (a b : Cell) : Adj (shift x a) (shift x b) ↔ Adj a b := by
  simp [shift, Adj, RowAdj, ColAdj]; omega
lemma upside_adj (a b : Cell) : Adj (upside a) (upside b) ↔ Adj a b := by
  simp [upside, Adj, RowAdj, ColAdj]; omega
lemma mirror_adj (m : ℤ) (a b : Cell) : Adj (mirror m a) (mirror m b) ↔ Adj a b := by
  simp [mirror, Adj, RowAdj, ColAdj]; omega

lemma count_image (e : Cell ≃ Cell) (he : ∀ a b, Adj (e a) (e b) ↔ Adj a b)
    {R S : Finset Cell} (h : ∀ c, c ∈ S ↔ e.symm c ∈ R) : count S = count R := by
  rw [← count_map e he R]
  congr 1
  ext c
  rw [h, Finset.mem_map_equiv]

/-- The full board may begin at any column. -/
lemma full (x : ℤ) (n : ℕ) : count (board x (x + 2 * n)) = t n := by
  refine count_image (shift x) (shift_adj x) ?_
  rintro ⟨p, q⟩
  simp [shift, board]; omega

/-- The board without the upper left corner may begin at any column. -/
lemma upper (x : ℤ) (n : ℕ) : count ((board x (x + 2 * n - 1)).erase (x, 2)) = u n := by
  refine count_image (shift x) (shift_adj x) ?_
  rintro ⟨p, q⟩
  simp [shift, board]; omega

/-- The missing corner may also be the lower one. -/
lemma lower (x : ℤ) (n : ℕ) : count ((board x (x + 2 * n - 1)).erase (x, 0)) = u n := by
  rw [← upper x n]
  refine count_image upside upside_adj ?_
  rintro ⟨p, q⟩
  simp [upside, board]; omega

/-- `u n` counts the tilings whichever corner square is removed. -/
lemma any_corner (n : ℕ) (x y : ℤ) (hx : x = 0 ∨ x = 2 * n - 2) (hy : y = 0 ∨ y = 2) :
    count ((board 0 (2 * n - 1)).erase (x, y)) = u n := by
  have left : count ((board 0 (2 * n - 1)).erase (0, y)) = u n := by
    rcases hy with rfl | rfl
    · simpa using lower 0 n
    · rfl
  rcases hx with rfl | rfl
  · exact left
  · rw [← left]
    refine count_image (mirror (2 * n - 2)) (mirror_adj _) ?_
    rintro ⟨p, q⟩
    simp [mirror, board]; omega

/-- Membership in the boards and adjacency, decided by linear arithmetic. -/
macro "cells" : tactic => `(tactic|
  (first
    | (rintro ⟨p, q⟩; simp [board, Adj, RowAdj, ColAdj]; omega)
    | (simp [board, Adj, RowAdj, ColAdj]; done)
    | (simp [board, Adj, RowAdj, ColAdj]; omega)))

/-- Step 1, first recursion, by the dominoes in the first column. -/
lemma t_step (n : ℕ) (hn : 1 ≤ n) : t n = t (n - 1) + 2 * u n := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel, t]
  push_cast
  -- the lower left square: upright or lying
  rw [count_cases (0, 0) (0, 1) (1, 0) (by cells) (by cells) (by cells) (by cells) (by cells)
    (by simp) (by cells)]
  -- upright below: the domino above it lies, and the lower part of the next column is left
  rw [count_forced (R := board 0 (2 * (n + 1)) \ {(0, 0), (0, 1)}) (0, 2) (1, 2)
    (by cells) (by cells) (by cells) (by cells)]
  -- lying below: look at the middle square of the first column
  rw [count_cases (R := board 0 (2 * (n + 1)) \ {(0, 0), (1, 0)}) (0, 1) (0, 2) (1, 1)
    (by cells) (by cells) (by cells) (by cells) (by cells) (by simp) (by cells)]
  -- all three lie
  rw [count_forced (R := (board 0 (2 * (n + 1)) \ {(0, 0), (1, 0)}) \ {(0, 1), (1, 1)})
    (0, 2) (1, 2) (by cells) (by cells) (by cells) (by cells)]
  have e1 : (board 0 (2 * (n + 1)) \ {(0, 0), (0, 1)}) \ {(0, 2), (1, 2)} =
      (board 1 (1 + 2 * (n + 1 : ℕ) - 1)).erase (1, 2) := by ext; revert ‹Cell›; cells
  have e2 : (board 0 (2 * (n + 1)) \ {(0, 0), (1, 0)}) \ {(0, 1), (0, 2)} =
      (board 1 (1 + 2 * (n + 1 : ℕ) - 1)).erase (1, 0) := by ext; revert ‹Cell›; cells
  have e3 : ((board 0 (2 * (n + 1)) \ {(0, 0), (1, 0)}) \ {(0, 1), (1, 1)}) \ {(0, 2), (1, 2)} =
      board 2 (2 + 2 * n) := by ext; revert ‹Cell›; cells
  rw [e1, e2, e3, upper, lower, full]
  ring

/-- Step 1, second recursion, by the two squares that are left in the first column. -/
lemma u_step (n : ℕ) (hn : 2 ≤ n) : u n = t (n - 1) + u (n - 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show n + 2 - 1 = n + 1 by omega, u]
  push_cast
  rw [count_cases (0, 0) (0, 1) (1, 0) (by cells) (by cells) (by cells) (by cells) (by cells)
    (by simp) (by cells)]
  -- two lying dominoes, and then a lying one above them in the next two columns
  rw [count_forced (R := (board 0 (2 * (n + 2) - 1)).erase (0, 2) \ {(0, 0), (1, 0)})
    (0, 1) (1, 1) (by cells) (by cells) (by cells) (by cells)]
  rw [count_forced
    (R := ((board 0 (2 * (n + 2) - 1)).erase (0, 2) \ {(0, 0), (1, 0)}) \ {(0, 1), (1, 1)})
    (1, 2) (2, 2) (by cells) (by cells) (by cells) (by cells)]
  have e1 : (board 0 (2 * (n + 2) - 1)).erase (0, 2) \ {(0, 0), (0, 1)} =
      board 1 (1 + 2 * (n + 1 : ℕ)) := by ext; revert ‹Cell›; cells
  have e2 : (((board 0 (2 * (n + 2) - 1)).erase (0, 2) \ {(0, 0), (1, 0)}) \ {(0, 1), (1, 1)}) \
      {(1, 2), (2, 2)} = (board 2 (2 + 2 * (n + 1 : ℕ) - 1)).erase (2, 2) := by
    ext; revert ‹Cell›; cells
  rw [e1, e2, full, upper]

/-- For `n = 1` there is only the upright domino. -/
lemma u_one : u 1 = 1 := by
  rw [u, count_forced (0, 0) (0, 1) (by cells) (by cells) (by cells) (by cells)]
  refine Eq.trans ?_ count_empty
  congr 1

lemma t_zero : t 0 = 1 := by
  rw [t, ← count_empty]
  congr 1

/-- Step 2. Eliminate `u`; the recursion is written without subtraction. -/
lemma elimination (n : ℕ) (hn : 2 ≤ n) : t n + t (n - 2) = 4 * t (n - 1) := by
  have h1 := t_step n (by omega)
  have h2 := u_step n hn
  have h3 := t_step (n - 1) (by omega)
  rw [show n - 1 - 1 = n - 2 by omega] at h3
  omega

/-- x.comb.tilings.three-rows.solution. The number `u n` for any missing corner square, the two
recursions of step 1, the recursion `t n = 4 t (n-1) - t (n-2)`, and the numbers up to `t 4`. -/
theorem certificate :
    (∀ n : ℕ, ∀ x y : ℤ, (x = 0 ∨ x = 2 * n - 2) → (y = 0 ∨ y = 2) →
      count ((board 0 (2 * n - 1)).erase (x, y)) = u n) ∧
    (∀ n, 1 ≤ n → t n = t (n - 1) + 2 * u n) ∧
    (∀ n, 2 ≤ n → u n = t (n - 1) + u (n - 1)) ∧ u 1 = 1 ∧
    (∀ n, 2 ≤ n → (t n : ℤ) = 4 * t (n - 1) - t (n - 2)) ∧
    t 0 = 1 ∧ t 1 = 3 ∧ t 2 = 11 ∧ t 3 = 41 ∧ t 4 = 153 := by
  have h1 : t 1 = 3 := by rw [t_step 1 le_rfl, u_one, t_zero]
  have h2 := elimination 2 le_rfl
  have h3 := elimination 3 (by omega)
  have h4 := elimination 4 (by omega)
  have h0 := t_zero
  norm_num at h2 h3 h4
  refine ⟨any_corner, t_step, u_step, u_one, fun n hn => ?_, h0, h1, ?_, ?_, ?_⟩
  · have := elimination n hn
    omega
  all_goals omega

end Arche.Lessons.Tilings.ThreeRows
