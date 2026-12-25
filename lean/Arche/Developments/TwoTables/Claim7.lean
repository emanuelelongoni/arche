import Mathlib.Data.Nat.Fib.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Arche.Developments.TwoTables.Claim7

open Matrix

/-!
Certificate for the claim `m7` of `dev.lin.bases.matrix.two-tables`, stated in the problem "Far out
in the Fibonacci numbers". `Nat.fib n` is the number `F_n`, with `F_0 = 0` and `F_1 = 1`.
-/

/-- The matrix of the map that sends `(x, y)` to `(x + y, x)`. -/
def A : Matrix (Fin 2) (Fin 2) ℕ := !![1, 1; 1, 0]

/-- The powers of `A`, with `n + 1` in the place of `n`. -/
theorem pow_succ_eq (n : ℕ) :
    A ^ (n + 1) = !![Nat.fib (n + 2), Nat.fib (n + 1); Nat.fib (n + 1), Nat.fib n] := by
  induction n with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  | succ n ih =>
    rw [pow_succ', ih]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, Matrix.mul_apply, Fin.sum_univ_two, Nat.fib_add_two] <;> ring

/-- The powers of `A`. -/
theorem pow_eq (n : ℕ) (hn : 1 ≤ n) :
    A ^ n = !![Nat.fib (n + 1), Nat.fib n; Nat.fib n, Nat.fib (n - 1)] := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact pow_succ_eq n

/-- The formula for `F_(m+n)`, read off from `A ^ (m + n) = A ^ m * A ^ n`. -/
theorem fib_add (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    Nat.fib (m + n) = Nat.fib (m + 1) * Nat.fib n + Nat.fib m * Nat.fib (n - 1) := by
  have h := congrFun (congrFun (pow_add A m n) 0) 1
  rw [pow_eq m hm, pow_eq n hn, pow_eq (m + n) (by omega)] at h
  simpa [Matrix.mul_apply, Fin.sum_univ_two] using h

/-- The claim `m7`. -/
theorem certificate :
    -- the sequence `Nat.fib` is the one of the problem
    (Nat.fib 0 = 0 ∧ Nat.fib 1 = 1 ∧ ∀ n, Nat.fib (n + 2) = Nat.fib (n + 1) + Nat.fib n) ∧
    -- the powers of `A`
    (∀ n, 1 ≤ n → A ^ n = !![Nat.fib (n + 1), Nat.fib n; Nat.fib n, Nat.fib (n - 1)]) ∧
    -- the formula for `F_(m+n)`
    (∀ m n, 1 ≤ m → 1 ≤ n →
      Nat.fib (m + n) = Nat.fib (m + 1) * Nat.fib n + Nat.fib m * Nat.fib (n - 1)) ∧
    -- the formula for `F_(2n)`, and the divisibility
    (∀ n, 1 ≤ n → Nat.fib (2 * n) = Nat.fib n * (Nat.fib (n + 1) + Nat.fib (n - 1))) ∧
    (∀ n, 1 ≤ n → Nat.fib n ∣ Nat.fib (2 * n)) ∧
    -- 1000 as a sum of powers of 2
    (1000 = 512 + 256 + 128 + 64 + 32 + 8) := by
  have hdouble : ∀ n, 1 ≤ n →
      Nat.fib (2 * n) = Nat.fib n * (Nat.fib (n + 1) + Nat.fib (n - 1)) := by
    intro n hn
    rw [two_mul, fib_add n n hn hn]
    ring
  exact ⟨⟨Nat.fib_zero, Nat.fib_one, fun n => by rw [Nat.fib_add_two, add_comm]⟩, pow_eq, fib_add,
    hdouble, fun n hn => ⟨_, hdouble n hn⟩, by norm_num⟩

end Arche.Developments.TwoTables.Claim7
