import Arche.Lessons.First.W9Series.Change

set_option autoImplicit false

namespace Arche.Developments.SeriesMultiply.Claim2

open PowerSeries Arche.Lessons.First.W9Series.Change

/-!
Certificate for the claim `m2` of `dev.comb.genfun.operations.series-multiply`, stated in the section
"The rows of coins" and in the problem "In a heap and in a row".

A `Coin` is one of the numbers 1 and 2. A row is a finite sequence of coins, and a heap is a pair
`(i, j)` of `i` coins of 1 cent and `j` coins of 2 cents.
-/

/-- The number `a(n)` of rows of coins with the sum `n`. -/
noncomputable def rows (n : ℕ) : ℕ := Nat.card {l : List Coin // (l.map Subtype.val).sum = n}

/-- The number of heaps of coins with the sum `n`. -/
noncomputable def heaps (n : ℕ) : ℕ := Nat.card {p : ℕ × ℕ // p.1 + 2 * p.2 = n}

/-- From 3 on the Fibonacci numbers are larger than the numbers of heaps. -/
lemma fib_large (n : ℕ) : (n + 3) / 2 + 1 < Nat.fib (n + 4) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => decide
    | 1 => decide
    | n + 2 =>
      have h := ih n (by omega)
      have e : Nat.fib (n + 2 + 4) = Nat.fib (n + 4) + Nat.fib (n + 5) := Nat.fib_add_two
      have p : 0 < Nat.fib (n + 5) := Nat.fib_pos.2 (by omega)
      omega

/-- The claim `m2`. -/
theorem certificate :
    -- there are finitely many rows and finitely many heaps for each `n`
    (∀ n, Finite {l : List Coin // (l.map Subtype.val).sum = n} ∧
      Finite {p : ℕ × ℕ // p.1 + 2 * p.2 = n}) ∧
    -- the series of the rows, and the rule
    (mk fun n => (rows n : ℤ)) * (1 - X - X ^ 2) = 1 ∧
    rows 0 = 1 ∧ rows 1 = 1 ∧ (∀ n, 2 ≤ n → rows n = rows (n - 1) + rows (n - 2)) ∧
    -- the number of heaps, and their series
    (∀ n, heaps n = n / 2 + 1) ∧
    (mk fun n => (heaps n : ℤ)) * ((1 - X) * (1 - X ^ 2)) = 1 ∧
    -- the comparison
    (∀ n, n ≤ 2 → rows n = heaps n) ∧ (∀ n, 3 ≤ n → heaps n < rows n) := by
  obtain ⟨h1, h2, h3, h4, -⟩ := change
  have r (n : ℕ) : rows n = Nat.fib (n + 1) := (h3 n).2
  have h (n : ℕ) : heaps n = n / 2 + 1 := (h1 n).2
  refine ⟨fun n => ⟨(h3 n).1, (h1 n).1⟩, ?_, by simp [r], by simp [r], fun n hn => ?_, h, ?_,
    fun n hn => ?_, fun n hn => ?_⟩
  · simp only [r]
    rw [mul_comm]
    exact h4
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [r, r, r, show m + 2 - 1 + 1 = m + 2 by omega, show m + 2 - 2 + 1 = m + 1 by omega,
      add_comm (Nat.fib (m + 2))]
    exact Nat.fib_add_two
  · simp only [h]
    rw [mul_comm]
    exact h2
  · rw [r, h]
    interval_cases n <;> decide
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [r, h]
    exact fib_large m

end Arche.Developments.SeriesMultiply.Claim2
