import Arche.Lessons.First.W5Exchange.DoubleSum
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

set_option autoImplicit false

namespace Arche.Developments.CoinsAndDebts.Claim5

open Filter Topology Finset
open Arche.Lessons.First.W5Near.Series

/-!
Certificate for the claim `m5` of `dev.ana.exchange.double-sum.coins-and-debts`, stated in the
section "A finite part that holds nearly everything" (the box "A test").

Rows and columns are numbered from `0`. `ConvergesTo v s` says that the partial sums of the series
`v` go to `s`, and `ConvergesAbsolutely v` that the sums of the sizes converge.
-/

/-- Rows first gives the number `R`: every row has a sum, and the row sums add up to `R`. -/
def RowsFirst (a : ℕ → ℕ → ℝ) (R : ℝ) : Prop :=
  ∃ r : ℕ → ℝ, (∀ j, ConvergesTo (a j) (r j)) ∧ ConvergesTo r R

/-- Columns first gives the number `C`: every column has a sum, and these add up to `C`. -/
def ColumnsFirst (a : ℕ → ℕ → ℝ) (C : ℝ) : Prop :=
  ∃ c : ℕ → ℝ, (∀ k, ConvergesTo (fun j => a j k) (c k)) ∧ ConvergesTo c C

/-- A partial sum of a series without negative terms is at most the whole sum. -/
theorem partial_le {v : ℕ → ℝ} {s : ℝ} (h0 : ∀ i, 0 ≤ v i) (h : ConvergesTo v s) (n : ℕ) :
    ∑ i ∈ range n, v i ≤ s :=
  Monotone.ge_of_tendsto (monotone_nat_of_le_succ fun m => by
    rw [sum_range_succ]
    exact le_add_of_nonneg_right (h0 m)) h n

/-- The argument of the text: finitely many places lie in finitely many rows, and in each row they
are worth at most as much as the whole row. So together they are worth at most `R`. -/
theorem finite_le {b : ℕ → ℕ → ℝ} {R : ℝ} (h0 : ∀ j k, 0 ≤ b j k) (h : RowsFirst b R)
    (F : Finset (ℕ × ℕ)) : ∑ p ∈ F, b p.1 p.2 ≤ R := by
  obtain ⟨r, hr, hR⟩ := h
  obtain ⟨N, hN⟩ := Arche.Lessons.First.W5Exchange.DoubleSum.box_contains F
  have r0 : ∀ j, 0 ≤ r j := fun j => partial_le (h0 j) (hr j) 0
  calc ∑ p ∈ F, b p.1 p.2 ≤ ∑ p ∈ range N ×ˢ range N, b p.1 p.2 :=
        sum_le_sum_of_subset_of_nonneg (hN N le_rfl N le_rfl) fun p _ _ => h0 p.1 p.2
    _ = ∑ j ∈ range N, ∑ k ∈ range N, b j k := sum_product _ _ _
    _ ≤ ∑ j ∈ range N, r j := sum_le_sum fun j _ => partial_le (h0 j) (hr j) N
    _ ≤ R := partial_le r0 hR N

/-- Without negative entries: if rows first gives `R`, then columns first gives `R`. -/
theorem turn {a : ℕ → ℕ → ℝ} {R : ℝ} (h0 : ∀ j k, 0 ≤ a j k) (h : RowsFirst a R) :
    ColumnsFirst a R := by
  obtain ⟨S, -, ⟨r', hr', -, hS⟩, c, hc, -, hcS⟩ :=
    Arche.Lessons.First.W5Exchange.DoubleSum.double_sum (a := a) (M := R) fun F => by
      simpa only [Real.norm_of_nonneg (h0 _ _)] using finite_le h0 h F
  obtain ⟨r, hr, hR⟩ := h
  obtain rfl : r' = r := funext fun j => tendsto_nhds_unique (hr' j).2 (hr j)
  obtain rfl : S = R := tendsto_nhds_unique hS hR
  exact ⟨c, fun k => (hc k).2, hcS⟩

/-- The claim `m5`. -/
theorem certificate :
    -- without negative entries the two totals are equal in `[0, ∞]`, also if entries, rows or
    -- columns are infinite
    (∀ a : ℕ → ℕ → ENNReal, ∑' j, ∑' k, a j k = ∑' k, ∑' j, a j k) ∧
    -- in real numbers: rows first gives the number `R` exactly if columns first gives it
    (∀ a : ℕ → ℕ → ℝ, (∀ j k, 0 ≤ a j k) → ∀ R, RowsFirst a R ↔ ColumnsFirst a R) ∧
    -- let the entries lie in a complete normed space (the real numbers are one), and let their
    -- sizes give the finite total `R` rows first
    (∀ (V : Type*) [NormedAddCommGroup V] [CompleteSpace V] (a : ℕ → ℕ → V) (R : ℝ),
      RowsFirst (fun j k => ‖a j k‖) R →
      -- then `R` is a common bound for the finite sums of sizes
      (∀ F : Finset (ℕ × ℕ), ∑ p ∈ F, ‖a p.1 p.2‖ ≤ R) ∧
      -- and there is one total `S`
      ∃ S : V,
        -- for every order in which one goes through all the places
        (∀ σ : ℕ ≃ ℕ × ℕ, ConvergesAbsolutely (fun i => a (σ i).1 (σ i).2) ∧
          ConvergesTo (fun i => a (σ i).1 (σ i).2) S) ∧
        -- rows first
        (∃ r : ℕ → V, (∀ j, ConvergesAbsolutely (a j) ∧ ConvergesTo (a j) (r j)) ∧
          ConvergesAbsolutely r ∧ ConvergesTo r S) ∧
        -- and columns first, all with absolute convergence
        (∃ c : ℕ → V, (∀ k, ConvergesAbsolutely (fun j => a j k) ∧
          ConvergesTo (fun j => a j k) (c k)) ∧ ConvergesAbsolutely c ∧ ConvergesTo c S)) := by
  refine ⟨fun a => tsum_comm, fun a h0 R => ⟨turn h0, fun h => ?_⟩, ?_⟩
  · exact turn (a := fun k j => a j k) (fun k j => h0 j k) h
  · intro V _ _ a R h
    have hM := finite_le (fun j k => norm_nonneg (a j k)) h
    exact ⟨hM, Arche.Lessons.First.W5Exchange.DoubleSum.double_sum hM⟩

end Arche.Developments.CoinsAndDebts.Claim5
