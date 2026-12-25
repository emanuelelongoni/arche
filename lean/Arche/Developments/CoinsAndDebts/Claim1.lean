import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.CoinsAndDebts.Claim1

/-!
Certificate for the claim `m1` of `dev.ana.exchange.double-sum.coins-and-debts`, stated in the
section 'Where the coin is'. Rows and columns are numbered from 1: `a j k` is the entry in
row `j` and column `k`, and the numbers `a 0 k` and `a j 0` play no part.
-/

open Filter Topology Finset

/-- The sum `a 1 + a 2 + a 3 + …` has the value `s`: its partial sums converge to `s`. -/
def SumsTo (a : ℕ → ℝ) (s : ℝ) : Prop := Tendsto (fun n => ∑ i ∈ Icc 1 n, a i) atTop (𝓝 s)

/-- Rows first gives `s`: every row has a sum, and the row sums have the sum `s`. -/
def RowsFirst (a : ℕ → ℕ → ℝ) (s : ℝ) : Prop :=
  ∃ r : ℕ → ℝ, (∀ j ≥ 1, SumsTo (a j) (r j)) ∧ SumsTo r s

/-- Columns first gives `s`: every column has a sum, and the column sums have the sum `s`. -/
def ColumnsFirst (a : ℕ → ℕ → ℝ) (s : ℝ) : Prop :=
  ∃ c : ℕ → ℝ, (∀ k ≥ 1, SumsTo (fun j => a j k) (c k)) ∧ SumsTo c s

/-- The table of coins and debts: `1` in the places `(j, j)`, `-1` in the places `(j, j + 1)`, and
`0` elsewhere. -/
def table (j k : ℕ) : ℝ := if k = j then 1 else if k = j + 1 then -1 else 0

theorem table_eq (j k : ℕ) :
    table j k = (if k = j then 1 else 0) - (if k = j + 1 then 1 else 0) := by
  rw [table]
  split_ifs with h h'
  · omega
  all_goals norm_num

theorem sumsTo_of_eventually {a : ℕ → ℝ} {s : ℝ} (N : ℕ) (h : ∀ n ≥ N, ∑ i ∈ Icc 1 n, a i = s) :
    SumsTo a s :=
  tendsto_const_nhds.congr' ((eventually_ge_atTop N).mono fun n hn => (h n hn).symm)

/-- The first `n` entries of a row: the coin and the debt, as far as they are reached. -/
theorem row_partial {j : ℕ} (hj : 1 ≤ j) (n : ℕ) :
    ∑ k ∈ Icc 1 n, table j k = (if j ≤ n then 1 else 0) - (if j + 1 ≤ n then 1 else 0) := by
  simp only [table_eq, sum_sub_distrib, sum_ite_eq', mem_Icc, hj, true_and,
    show 1 ≤ j + 1 by omega]

theorem row_sum {j : ℕ} (hj : 1 ≤ j) : SumsTo (table j) 0 :=
  sumsTo_of_eventually (j + 1) fun n hn => by
    rw [row_partial hj, ite_eq_left (by omega), ite_eq_left hn, sub_self]

/-- The first `m` entries of a column: the coin, and the debt of the row before if there is one. -/
theorem column_partial {k : ℕ} (hk : 1 ≤ k) (m : ℕ) : ∑ j ∈ Icc 1 m, table j k =
    (if k ≤ m then 1 else 0) - (if 2 ≤ k ∧ k ≤ m + 1 then 1 else 0) := by
  have e : ∀ j ∈ Icc 1 m, table j k =
      (if j = k then 1 else 0) - (if j = k - 1 then 1 else 0) := by
    intro j hj
    have := (mem_Icc.1 hj).1
    rw [table_eq]
    congr 1 <;> split_ifs <;> first | rfl | omega
  rw [sum_congr rfl e]
  simp only [sum_sub_distrib, sum_ite_eq', mem_Icc]
  congr 1 <;> split_ifs <;> first | rfl | omega

theorem column_sum {k : ℕ} (hk : 1 ≤ k) :
    SumsTo (fun j => table j k) (if k = 1 then 1 else 0) :=
  sumsTo_of_eventually k fun m hm => by
    rw [column_partial hk, ite_eq_left hm]
    split_ifs <;> first | omega | norm_num

theorem sumsTo_first (x : ℝ) : SumsTo (fun k => if k = 1 then x else 0) x :=
  sumsTo_of_eventually 1 fun n hn => by rw [sum_ite_eq', ite_eq_left (mem_Icc.2 ⟨le_rfl, hn⟩)]

theorem sumsTo_zero : SumsTo (fun _ => 0) 0 := sumsTo_of_eventually 0 fun _ _ => sum_const_zero

/-- The first `m` rows and the first `n` columns. -/
theorem piece {m n : ℕ} (hn : 1 ≤ n) :
    ∑ j ∈ Icc 1 m, ∑ k ∈ Icc 1 n, table j k = if n ≤ m then 1 else 0 := by
  have e : ∀ j ∈ Icc 1 m, ∑ k ∈ Icc 1 n, table j k = if j = n then 1 else 0 := by
    intro j hj
    rw [row_partial (mem_Icc.1 hj).1]
    split_ifs <;> first | omega | norm_num
  rw [sum_congr rfl e, sum_ite_eq']
  simp only [mem_Icc, hn, true_and]

/-- The claim `m1`. -/
theorem certificate :
    -- the entries of the table
    ((∀ j, table j j = 1) ∧ (∀ j, table j (j + 1) = -1) ∧
      ∀ j k, k ≠ j → k ≠ j + 1 → table j k = 0) ∧
    -- the first `m` rows and `n` columns add up to 1 if `m ≥ n`, and to 0 if `m < n`
    (∀ m ≥ 1, ∀ n ≥ 1, (m ≥ n → ∑ j ∈ Icc 1 m, ∑ k ∈ Icc 1 n, table j k = 1) ∧
      (m < n → ∑ j ∈ Icc 1 m, ∑ k ∈ Icc 1 n, table j k = 0)) ∧
    -- for each height the width goes to infinity, and the piece goes to 0; for each width the
    -- height goes to infinity, and the piece goes to 1
    (∀ m : ℕ, Tendsto (fun n => ∑ j ∈ Icc 1 m, ∑ k ∈ Icc 1 n, table j k) atTop (𝓝 0)) ∧
    (∀ n ≥ 1, Tendsto (fun m => ∑ j ∈ Icc 1 m, ∑ k ∈ Icc 1 n, table j k) atTop (𝓝 1)) ∧
    -- all row sums are 0; the column sums are 1, 0, 0, …
    (∀ j ≥ 1, SumsTo (table j) 0) ∧
    (SumsTo (fun j => table j 1) 1 ∧ ∀ k ≥ 2, SumsTo (fun j => table j k) 0) ∧
    -- rows first gives 0 and columns first gives 1
    RowsFirst table 0 ∧ ColumnsFirst table 1 := by
  refine ⟨⟨fun j => by simp [table], fun j => by simp [table], fun j k h h' => by
      simp [table, h, h']⟩,
    fun m _ n hn => ⟨fun h => by rw [piece hn, ite_eq_left h],
      fun h => by rw [piece hn, ite_eq_right (by omega)]⟩,
    fun m => tendsto_const_nhds.congr' ((eventually_gt_atTop m).mono fun n hn => by
      beta_reduce; rw [piece (by omega), ite_eq_right (by omega)]),
    fun n hn => tendsto_const_nhds.congr' ((eventually_ge_atTop n).mono fun m hm => by
      beta_reduce; rw [piece hn, ite_eq_left hm]),
    fun j => row_sum, ⟨by simpa using column_sum le_rfl, fun k hk => ?_⟩,
    ⟨fun _ => 0, fun j => row_sum, sumsTo_zero⟩, ⟨_, fun k => column_sum, sumsTo_first 1⟩⟩
  simpa [show k ≠ 1 by omega] using column_sum (show 1 ≤ k by omega)

end Arche.Developments.CoinsAndDebts.Claim1
