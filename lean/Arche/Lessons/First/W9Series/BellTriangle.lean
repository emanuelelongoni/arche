import Arche.Lessons.First.W9Series.Bell

/-!
# The triangle of additions that contains the Bell numbers
-/

namespace Arche.Lessons.First.W9Series.BellTriangle

open Finset Bell

/-- The rule of the table, for the places `0, …, n` of each row `n`: it begins with `1`, each new
row begins with the last number of the row before, and each further number is the sum of its left
neighbour and of the number above this left neighbour. -/
structure IsTable (t : ℕ → ℕ → ℕ) : Prop where
  start : t 0 0 = 1
  first : ∀ n, t (n + 1) 0 = t n n
  next : ∀ n k, k ≤ n → t (n + 1) (k + 1) = t (n + 1) k + t n k

/-- The table, written down by its rule. Places after the end of a row have no meaning. -/
def table : ℕ → ℕ → ℕ
  | 0, _ => 1
  | n + 1, 0 => table n n
  | n + 1, k + 1 => table (n + 1) k + table n k

lemma table_isTable : IsTable table :=
  ⟨by rw [table], fun n => by rw [table], fun n k _ => by rw [table]⟩

/-- The formula of the answer. -/
noncomputable def formula (n k : ℕ) : ℕ := ∑ j ∈ range (k + 1), k.choose j * B (n - k + j)

/-- Step 1: the formula obeys the rule inside a row, by the rule of Pascal. -/
lemma formula_next {n k : ℕ} (h : k < n) :
    formula n (k + 1) = formula n k + formula (n - 1) k := by
  obtain ⟨d, rfl⟩ : ∃ d, n = k + 1 + d := ⟨n - (k + 1), by omega⟩
  have e1 : k + 1 + d - (k + 1) = d := by omega
  have e2 : k + 1 + d - k = d + 1 := by omega
  have e3 : k + 1 + d - 1 - k = d := by omega
  simp only [formula, e1, e2, e3]
  -- the summand `j = 0` apart, `j + 1` in place of `j` in the others
  have pascal : ∑ j ∈ range (k + 2), (k + 1).choose j * B (d + j) =
      (∑ j ∈ range (k + 1), k.choose j * B (d + (j + 1))) +
        ((∑ j ∈ range (k + 1), k.choose (j + 1) * B (d + (j + 1))) + k.choose 0 * B (d + 0)) := by
    rw [sum_range_succ', ← add_assoc, ← sum_add_distrib]
    simp only [Nat.choose_succ_succ', add_mul, Nat.choose_zero_right]
  have back : (∑ j ∈ range (k + 1), k.choose (j + 1) * B (d + (j + 1))) + k.choose 0 * B (d + 0) =
      ∑ j ∈ range (k + 1), k.choose j * B (d + j) := by
    rw [← sum_range_succ' (fun j => k.choose j * B (d + j)), sum_range_succ,
      Nat.choose_succ_self, zero_mul, add_zero]
  rw [pascal, back]
  exact congrArg (· + _) (sum_congr rfl fun j _ => by rw [add_right_comm, add_assoc])

/-- The formula for `k = 0`. -/
lemma formula_zero (n : ℕ) : formula n 0 = B n := by simp [formula]

/-- Step 2: the formula for `k = n` is the recursion of the Bell numbers. -/
lemma formula_self (n : ℕ) : formula n n = B (n + 1) := by
  simp only [formula, Nat.sub_self, zero_add]
  exact (recursion n).symm

/-- The numbers `t(n,k)` of the formula obey the rule. -/
lemma formula_isTable : IsTable formula where
  start := by rw [formula_zero, B_zero]
  first n := by rw [formula_zero, formula_self]
  next n k h := formula_next (Nat.lt_succ_of_le h)

/-- Step 3: the rule determines all entries one after another. -/
lemma determined {t u : ℕ → ℕ → ℕ} (ht : IsTable t) (hu : IsTable u) :
    ∀ n k, k ≤ n → t n k = u n k := by
  intro n
  induction n with
  | zero =>
    intro k hk
    obtain rfl := Nat.le_zero.mp hk
    rw [ht.start, hu.start]
  | succ n ihn =>
    intro k
    induction k with
    | zero => intro _; rw [ht.first, hu.first, ihn n le_rfl]
    | succ k ihk =>
      intro hk
      have hk' : k ≤ n := Nat.le_of_succ_le_succ hk
      rw [ht.next n k hk', hu.next n k hk', ihk (by omega), ihn k hk']

/-- `x.comb.genfun.bell-triangle.solution`. The rule describes exactly one table. In it, the number
at place `k` of row `n` is `∑_j (k choose j) B_{n-k+j}`, row `n` begins with `B_n` and it ends with
`B_{n+1}`. The last clause is the beginning that the problem displays. -/
theorem bell_triangle :
    IsTable table ∧
    (∀ t, IsTable t →
      (∀ n k, k ≤ n → t n k = ∑ j ∈ range (k + 1), k.choose j * B (n - k + j)) ∧
      (∀ n, t n 0 = B n) ∧ (∀ n, t n n = B (n + 1))) ∧
    (List.range 4).map (fun n => (List.range (n + 1)).map (table n)) =
      [[1], [1, 2], [2, 3, 5], [5, 7, 10, 15]] := by
  refine ⟨table_isTable, fun t ht => ?_, by simp [List.range_succ, table]⟩
  have h := determined ht formula_isTable
  exact ⟨h, fun n => (h n 0 n.zero_le).trans (formula_zero n),
    fun n => (h n n le_rfl).trans (formula_self n)⟩

end Arche.Lessons.First.W9Series.BellTriangle
