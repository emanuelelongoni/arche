import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Data.Nat.Factorial.SuperFactorial
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.SeventySevenYears.Claim6

/-!
Certificate for the claim `m6` of `dev.lin.det.clever.seventy-seven-years`, stated in the problem
"A product that is divisible".

The integers are numbered 0, ..., n - 1. For `n = 0` and `n = 1` both products are empty and equal
to 1.
-/

open Finset

/-- The product of all differences `x j - x i` with `i < j`. -/
def differences {n : ℕ} (x : Fin n → ℤ) : ℤ := ∏ i : Fin n, ∏ j ∈ Ioi i, (x j - x i)

/-- The number `1! * 2! * ... * (n - 1)!`. -/
def factorials (n : ℕ) : ℕ := ∏ k ∈ Ico 1 n, k.factorial

/-- `1! * 2! * ... * n!` is what Mathlib calls the superfactorial of `n`. -/
theorem factorials_succ (n : ℕ) : factorials (n + 1) = n.superFactorial :=
  Nat.prod_Icc_factorial n

/-- The product of the differences is divisible by `1! * 2! * ... * (n - 1)!`. -/
theorem factorials_dvd (n : ℕ) (x : Fin n → ℤ) : (factorials n : ℤ) ∣ differences x := by
  cases n with
  | zero => simp [factorials]
  | succ n =>
    rw [factorials_succ, differences, ← Matrix.det_vandermonde]
    exact Matrix.superFactorial_dvd_vandermonde_det x

/-- For the integers `1, ..., n` the product of the differences is `1! * 2! * ... * (n - 1)!`. -/
theorem differences_consecutive (n : ℕ) :
    differences (fun i : Fin n => (i : ℤ) + 1) = factorials n := by
  cases n with
  | zero => simp [factorials, differences]
  | succ n =>
    rw [factorials_succ, differences, ← Matrix.det_vandermonde_id_eq_superFactorial (R := ℤ),
      Matrix.det_vandermonde]
    simp

/-- The claim `m6`. -/
theorem certificate :
    (∀ (n : ℕ) (x : Fin n → ℤ), (factorials n : ℤ) ∣ differences x) ∧
    (∀ n : ℕ, differences (fun i : Fin n => (i : ℤ) + 1) = factorials n) ∧
    -- so an integer divides all these products exactly when it divides this number
    (∀ (n : ℕ) (d : ℤ), (∀ x : Fin n → ℤ, d ∣ differences x) ↔ d ∣ factorials n) ∧
    differences ![2, 7, 11] = 180 := by
  refine ⟨factorials_dvd, differences_consecutive, fun n d => ⟨fun h => ?_, fun h x => ?_⟩, ?_⟩
  · rw [← differences_consecutive]
    exact h _
  · exact h.trans (factorials_dvd n x)
  · decide

end Arche.Developments.SeventySevenYears.Claim6
