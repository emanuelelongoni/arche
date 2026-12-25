import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic

/-!
# Two false claims about infinite sums

The sum of a series is the limit of its partial sums, and all indices start at `1`, as in the
text. For each claim there is a proposition that states it and a proof of its negation with the
witness of the text: the coin passed along a row, and the ones beside minus ones.
-/

open Finset Filter Topology

namespace Arche.Lessons.First.W5Exchange.FalseSums

/-- The series `a_1 + a_2 + ⋯` converges with the sum `s`. -/
def SumsTo (a : ℕ → ℝ) (s : ℝ) : Prop :=
  Tendsto (fun N => ∑ k ∈ Icc 1 N, a k) atTop (𝓝 s)

theorem SumsTo.unique {a : ℕ → ℝ} {s t : ℝ} (h : SumsTo a s) (h' : SumsTo a t) : s = t :=
  tendsto_nhds_unique h h'

/-- A series whose partial sums are `s` from some place on. -/
theorem SumsTo.of_eventually {a : ℕ → ℝ} {s : ℝ} (N₀ : ℕ)
    (h : ∀ N ≥ N₀, ∑ k ∈ Icc 1 N, a k = s) : SumsTo a s :=
  tendsto_const_nhds.congr' ((eventually_ge_atTop N₀).mono fun N hN => (h N hN).symm)

theorem sumsTo_zero : SumsTo (fun _ => 0) 0 := .of_eventually 0 fun _ _ => sum_const_zero

/-! ## The limit in each term -/

/-- ana.exchange.false-termwise-limit, the claim that is refuted. The sums of the rows are
`s n`, and the sum of the limits is `t`. -/
def TermwiseLimitClaim : Prop :=
  ∀ (a : ℕ → ℕ → ℝ) (l s : ℕ → ℝ) (t : ℝ), (∀ n k, 1 ≤ n → 1 ≤ k → 0 ≤ a n k) →
    (∀ n, 1 ≤ n → SumsTo (a n) (s n)) →
    (∀ k, 1 ≤ k → Tendsto (fun n => a n k) atTop (𝓝 (l k))) →
    SumsTo l t → Tendsto s atTop (𝓝 t)

/-- The coin: in row `n` it lies at the place `n`. -/
def coin (n k : ℕ) : ℝ := if k = n then 1 else 0

theorem coin_partial {n : ℕ} (hn : 1 ≤ n) (N : ℕ) :
    ∑ k ∈ Icc 1 N, coin n k = if n ≤ N then 1 else 0 := by
  simp only [coin, sum_ite_eq', mem_Icc, hn, true_and]

/-- Each row has the sum `1`. -/
theorem coin_row {n : ℕ} (hn : 1 ≤ n) : SumsTo (coin n) 1 :=
  .of_eventually n fun N hN => by rw [coin_partial hn, ite_eq_left hN]

/-- In each column all entries after the `k`-th are `0`. -/
theorem coin_after {n k : ℕ} (h : k < n) : coin n k = 0 := ite_eq_right h.ne

theorem coin_column (k : ℕ) : Tendsto (fun n => coin n k) atTop (𝓝 0) :=
  tendsto_const_nhds.congr' ((eventually_gt_atTop k).mono fun _ h => (coin_after h).symm)

/-- ana.exchange.false-termwise-limit.witness. The rows have the sum `1`, the limits of the
columns are `0` with the sum `0`, and the claim is false. -/
theorem termwise_limit_fails :
    (∀ n, 1 ≤ n → SumsTo (coin n) 1) ∧
    (∀ k, Tendsto (fun n => coin n k) atTop (𝓝 0)) ∧
    SumsTo (fun _ => 0) 0 ∧
    ¬ Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 0) ∧
    ¬ TermwiseLimitClaim := by
  have no : ¬ Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 0) := fun h =>
    one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h)
  refine ⟨fun n => coin_row, coin_column, sumsTo_zero, no, fun claim => no ?_⟩
  refine claim coin (fun _ => 0) (fun _ => 1) 0 (fun n k _ _ => ?_) (fun n => coin_row)
    (fun k _ => coin_column k) sumsTo_zero
  rw [coin]
  split_ifs
  exacts [zero_le_one, le_rfl]

/-- Where the argument breaks. For the first `N` terms the limit of the sum is the sum of the
limits, for every table. But no `N` serves all rows of the coin: the first `N` terms of the row
`N + 1` have the sum `0`, and the whole sum is `1`. -/
theorem termwise_break :
    (∀ (a : ℕ → ℕ → ℝ) (l : ℕ → ℝ) (N : ℕ),
      (∀ k, 1 ≤ k → Tendsto (fun n => a n k) atTop (𝓝 (l k))) →
      Tendsto (fun n => ∑ k ∈ Icc 1 N, a n k) atTop (𝓝 (∑ k ∈ Icc 1 N, l k))) ∧
    (∀ N, ∑ k ∈ Icc 1 N, coin (N + 1) k = 0) ∧
    ¬ ∃ N, ∀ n, 1 ≤ n → |1 - ∑ k ∈ Icc 1 N, coin n k| < 1 := by
  have zero (N : ℕ) : ∑ k ∈ Icc 1 N, coin (N + 1) k = 0 := by
    rw [coin_partial (by omega), ite_eq_right (by omega)]
  refine ⟨fun a l N h => tendsto_finsetSum _ fun k hk => h k (mem_Icc.mp hk).1, zero, ?_⟩
  rintro ⟨N, h⟩
  have h1 := h (N + 1) (by omega)
  rw [zero] at h1
  norm_num at h1

/-- What a bound would need. A bound `M_k` for all rows is at least `1` at every place, so its
sums grow beyond every number. -/
theorem bound_diverges {M : ℕ → ℝ} (h : ∀ n k, 1 ≤ n → 1 ≤ k → coin n k ≤ M k) :
    (∀ k, 1 ≤ k → 1 ≤ M k) ∧ Tendsto (fun N => ∑ k ∈ Icc 1 N, M k) atTop atTop := by
  have one (k : ℕ) (hk : 1 ≤ k) : 1 ≤ M k := by
    simpa only [coin, ite_true] using h k k hk hk
  refine ⟨one, tendsto_atTop_mono (fun N => ?_) tendsto_natCast_atTop_atTop⟩
  calc (N : ℝ) = ∑ k ∈ Icc 1 N, (1 : ℝ) := by simp
    _ ≤ ∑ k ∈ Icc 1 N, M k := sum_le_sum fun k hk => one k (mem_Icc.mp hk).1

/-! ## Rows first and columns first -/

/-- ana.exchange.false-double-sum, the claim that is refuted. The row sums are `r j` with the
sum `R`, and the column sums are `c k` with the sum `C`. -/
def DoubleSumClaim : Prop :=
  ∀ (a : ℕ → ℕ → ℝ) (r c : ℕ → ℝ) (R C : ℝ), (∀ j, 1 ≤ j → SumsTo (fun k => a j k) (r j)) →
    (∀ k, 1 ≤ k → SumsTo (fun j => a j k) (c k)) → SumsTo r R → SumsTo c C → R = C

/-- Ones on the diagonal, and a minus one to the right of each. -/
def table (j k : ℕ) : ℝ := if k = j then 1 else if k = j + 1 then -1 else 0

theorem table_eq (j k : ℕ) :
    table j k = (if k = j then 1 else 0) - (if k = j + 1 then 1 else 0) := by
  rw [table]
  split_ifs with h h'
  · omega
  all_goals norm_num

/-- The partial sums of the rows. -/
theorem row_partial {j : ℕ} (hj : 1 ≤ j) (N : ℕ) :
    ∑ k ∈ Icc 1 N, table j k = (if j ≤ N then 1 else 0) - (if j + 1 ≤ N then 1 else 0) := by
  simp only [table_eq, sum_sub_distrib, sum_ite_eq', mem_Icc, hj, true_and,
    show 1 ≤ j + 1 by omega]

/-- Every row has the sum `1 - 1 = 0`. -/
theorem row_sum {j : ℕ} (hj : 1 ≤ j) : SumsTo (fun k => table j k) 0 :=
  .of_eventually (j + 1) fun N hN => by
    rw [row_partial hj, ite_eq_left (by omega), ite_eq_left hN, sub_self]

/-- The first column has only the entry `1`. -/
theorem first_column : SumsTo (fun j => table j 1) 1 :=
  .of_eventually 1 fun N hN => by
    rw [sum_eq_single_of_mem 1 (mem_Icc.mpr ⟨le_rfl, hN⟩)]
    · rfl
    · intro j hj h
      have := (mem_Icc.mp hj).1
      rw [table, ite_eq_right (by omega), ite_eq_right (by omega)]

/-- The column `k + 1` contains one `-1`, in the row `k`, and one `1`, in the row `k + 1`. -/
theorem other_column {k : ℕ} (hk : 1 ≤ k) : SumsTo (fun j => table j (k + 1)) 0 :=
  .of_eventually (k + 1) fun N hN => by
    have e (j : ℕ) : table j (k + 1) = (if j = k + 1 then 1 else 0) - (if j = k then 1 else 0) := by
      rw [table_eq]
      simp only [eq_comm (a := k + 1), Nat.add_right_cancel_iff]
    simp only [e, sum_sub_distrib, sum_ite_eq', mem_Icc]
    rw [ite_eq_left ⟨by omega, hN⟩, ite_eq_left ⟨hk, by omega⟩, sub_self]

theorem column_sum {k : ℕ} (hk : 1 ≤ k) :
    SumsTo (fun j => table j k) (if k = 1 then 1 else 0) := by
  obtain rfl | ⟨i, hi, rfl⟩ : k = 1 ∨ ∃ i, 1 ≤ i ∧ k = i + 1 := by
    rcases hk.eq_or_lt with h | h
    · exact .inl h.symm
    · exact .inr ⟨k - 1, by omega, by omega⟩
  · exact first_column
  · rw [ite_eq_right (by omega)]
    exact other_column hi

theorem columns_total : SumsTo (fun k => if k = 1 then 1 else 0) 1 :=
  .of_eventually 1 fun N hN => by
    rw [sum_ite_eq', ite_eq_left (mem_Icc.mpr ⟨le_rfl, hN⟩)]

/-- ana.exchange.false-double-sum.witness. The row sums add up to `0` and the column sums to `1`,
and the claim is false. -/
theorem double_sum_fails :
    (∀ j, 1 ≤ j → SumsTo (fun k => table j k) 0) ∧
    SumsTo (fun j => table j 1) 1 ∧ (∀ k, 2 ≤ k → SumsTo (fun j => table j k) 0) ∧
    SumsTo (fun _ => 0) 0 ∧ SumsTo (fun k => if k = 1 then 1 else 0) 1 ∧
    ¬ DoubleSumClaim :=
  ⟨fun j => row_sum, first_column, fun k hk => by
      simpa only [ite_eq_right (show k ≠ 1 by omega)] using column_sum (by omega : 1 ≤ k),
    sumsTo_zero, columns_total, fun claim => zero_ne_one
      (claim table (fun _ => 0) _ 0 1 (fun j => row_sum) (fun k => column_sum) sumsTo_zero
        columns_total)⟩

/-- Where the argument breaks. The square of the first `n` rows and columns has the sum `1`: the
rows before the last have the sum `0`, and the `-1` of the `n`-th row lies just outside. With the
column `n + 1` the sum is `0`, and the partner of that `-1` in this column comes in the next
row. -/
theorem double_sum_break {n : ℕ} (hn : 1 ≤ n) :
    ∑ j ∈ Icc 1 n, ∑ k ∈ Icc 1 n, table j k = 1 ∧
    table n (n + 1) = -1 ∧ table (n + 1) (n + 1) = 1 ∧
    ∑ j ∈ Icc 1 n, ∑ k ∈ Icc 1 (n + 1), table j k = 0 := by
  refine ⟨?_, ?_, ite_eq_left rfl, sum_eq_zero fun j hj => ?_⟩
  · rw [sum_eq_single_of_mem n (mem_Icc.mpr ⟨hn, le_rfl⟩)]
    · rw [row_partial hn, ite_eq_left le_rfl, ite_eq_right (by omega), sub_zero]
    · intro j hj h
      obtain ⟨h1, h2⟩ := mem_Icc.mp hj
      rw [row_partial h1, ite_eq_left h2, ite_eq_left (by omega), sub_self]
  · rw [table, ite_eq_right (by omega), ite_eq_left rfl]
  · obtain ⟨h1, h2⟩ := mem_Icc.mp hj
    rw [row_partial h1, ite_eq_left (by omega), ite_eq_left (by omega), sub_self]

/-- The absolute values add up to `∞`: their sums over the squares grow beyond every number, and
no number bounds all finite sums. -/
theorem absolute_values_diverge :
    Tendsto (fun n => ∑ j ∈ Icc 1 n, ∑ k ∈ Icc 1 n, |table j k|) atTop atTop ∧
    ¬ ∃ M : ℝ, ∀ F : Finset (ℕ × ℕ), (∀ p ∈ F, 1 ≤ p.1 ∧ 1 ≤ p.2) →
      ∑ p ∈ F, |table p.1 p.2| ≤ M := by
  have large (n : ℕ) : (n : ℝ) ≤ ∑ j ∈ Icc 1 n, ∑ k ∈ Icc 1 n, |table j k| := by
    calc (n : ℝ) = ∑ j ∈ Icc 1 n, |table j j| := by simp [table]
      _ ≤ _ := sum_le_sum fun j hj =>
        single_le_sum (f := fun k => |table j k|) (fun _ _ => abs_nonneg _) hj
  refine ⟨tendsto_atTop_mono large tendsto_natCast_atTop_atTop, ?_⟩
  rintro ⟨M, hM⟩
  obtain ⟨n, hn⟩ := exists_nat_gt M
  have h := hM (Icc 1 n ×ˢ Icc 1 n) fun p hp =>
    ⟨(mem_Icc.mp (mem_product.mp hp).1).1, (mem_Icc.mp (mem_product.mp hp).2).1⟩
  rw [sum_product] at h
  linarith [large n]

/-- What is true, for real entries, with Mathlib's theorem on absolutely convergent families in
place of the cited `ana.exchange.double-sum`. The indices start at `0` here. If all finite sums of
absolute values are at most `M`, there is one number that is the sum along every enumeration of
the pairs, by rows, and by columns. -/
theorem absolute_double_sum {a : ℕ → ℕ → ℝ} {M : ℝ}
    (h : ∀ F : Finset (ℕ × ℕ), ∑ p ∈ F, |a p.1 p.2| ≤ M) :
    ∃ s : ℝ, (∀ σ : ℕ ≃ ℕ × ℕ, HasSum (fun i => a (σ i).1 (σ i).2) s) ∧
      (∀ j, Summable fun k => |a j k|) ∧ HasSum (fun j => ∑' k, a j k) s ∧
      (∀ k, Summable fun j => |a j k|) ∧ HasSum (fun k => ∑' j, a j k) s := by
  have abs : Summable fun p : ℕ × ℕ => |a p.1 p.2| :=
    summable_of_sum_le (fun _ => abs_nonneg _) h
  have sum : Summable fun p : ℕ × ℕ => a p.1 p.2 := abs.of_abs
  have swap : HasSum (fun p : ℕ × ℕ => a p.2 p.1) (∑' p : ℕ × ℕ, a p.1 p.2) :=
    (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr sum.hasSum
  exact ⟨_, fun σ => σ.hasSum_iff.mpr sum.hasSum, abs.prod_factor,
    sum.hasSum.prod_fiberwise fun j => (sum.prod_factor j).hasSum,
    fun k => abs.prod_symm.prod_factor k,
    swap.prod_fiberwise fun k => (swap.summable.prod_factor k).hasSum⟩

end Arche.Lessons.First.W5Exchange.FalseSums
