import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsChanceAsAnswer1.Calibration

open Finset
noncomputable section

variable {N : ℕ}

abbrev Grid (N : ℕ) := Fin (N + 1)
abbrev History (N : ℕ) := List (Grid N × Bool)

def q (i : Grid N) : ℝ := (i.val : ℝ) / N
def rain (x : Bool) : ℝ := if x then 1 else 0

/-- Most recent day first. -/
def account : History N → Grid N → ℝ
  | [], _ => 0
  | (j,x)::h, i => account h i + if j = i then rain x - q i else 0

theorem neighbours (hN : 0 < N) (h : History N) :
    (∃ i, account h i = 0) ∨ ∃ k : Fin N,
      0 < account h k.castSucc ∧ account h k.succ < 0 := by
  have ends : 0 ≤ account h 0 ∧ account h (Fin.last N) ≤ 0 := by
    induction h with
    | nil => simp [account]
    | cons hd h ih =>
      obtain ⟨j,x⟩ := hd
      have nz : (N : ℝ) ≠ 0 := by positivity
      have lo : 0 ≤ rain x := by cases x <;> simp [rain]
      have hi : rain x ≤ 1 := by cases x <;> simp [rain]
      simp only [account, q, Fin.val_zero, Nat.cast_zero, zero_div, sub_zero,
        Fin.val_last, div_self nz]
      constructor
      · exact add_nonneg ih.1 (by split <;> first | exact lo | exact le_rfl)
      · exact add_nonpos ih.2 (by split <;> linarith)
  by_cases z : ∃ i, account h i = 0
  · exact Or.inl z
  right
  push Not at z
  by_contra! no
  have pos : ∀ i, 0 < account h i := by
    intro i
    induction i using Fin.induction with
    | zero => exact lt_of_le_of_ne ends.1 (z 0).symm
    | succ k ih => exact lt_of_le_of_ne (no k ih) (z _).symm
  exact (pos _).not_ge ends.2
