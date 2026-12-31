import Arche.Lessons.First.W5Exchange.DoubleSum
import Mathlib.Analysis.PSeries

set_option autoImplicit false

namespace Arche.Developments.CoinsAndDebts.Claim10

open Filter Topology Finset
open Arche.Lessons.First.W5Near.Series

/-!
Certificate for the claim `m10` of `dev.ana.exchange.double-sum.coins-and-debts`, stated in the
problem "A table and its mirror image".

`ConvergesTo v s` says that the partial sums of `v 0 + v 1 + v 2 + ⋯` go to `s`. In the general part
rows and columns are numbered from `0`; in the example the row `j ≥ 1` of the text is written `j + 1`
with `j ≥ 0`, and the same for the columns.
-/

/-- Rows first gives the number `R`: every row has a sum, and the row sums add up to `R`. -/
def RowsFirst (a : ℕ → ℕ → ℝ) (R : ℝ) : Prop :=
  ∃ r : ℕ → ℝ, (∀ j, ConvergesTo (a j) (r j)) ∧ ConvergesTo r R

/-- Columns first gives the number `C`: every column has a sum, and these add up to `C`. -/
def ColumnsFirst (a : ℕ → ℕ → ℝ) (C : ℝ) : Prop :=
  ∃ c : ℕ → ℝ, (∀ k, ConvergesTo (fun j => a j k) (c k)) ∧ ConvergesTo c C

theorem neg_converges {v : ℕ → ℝ} {s : ℝ} (h : ConvergesTo v s) :
    ConvergesTo (fun i => -v i) (-s) := by
  refine (Tendsto.neg h).congr fun n => ?_
  rw [sum_neg_distrib]

/-- The column `k` has the entries `-a k j`, so its sum is minus the sum of the row `k`. -/
theorem mirror {a : ℕ → ℕ → ℝ} {R : ℝ} (ha : ∀ j k, a j k = -a k j) (h : RowsFirst a R) :
    ColumnsFirst a (-R) := by
  obtain ⟨r, hr, hR⟩ := h
  refine ⟨fun k => -r k, fun k => ?_, neg_converges hR⟩
  simpa only [← ha] using neg_converges (hr k)

/-- With a common bound for the sizes the two totals are equal, so `R = -R`. -/
theorem zero_of_bounded {a : ℕ → ℕ → ℝ} {R : ℝ} (ha : ∀ j k, a j k = -a k j)
    (h : RowsFirst a R) (hM : ∃ M, ∀ F : Finset (ℕ × ℕ), ∑ p ∈ F, |a p.1 p.2| ≤ M) : R = 0 := by
  obtain ⟨M, hM⟩ := hM
  obtain ⟨S, -, ⟨r', hr', -, hS⟩, c', hc', -, hS'⟩ :=
    Arche.Lessons.First.W5Exchange.DoubleSum.double_sum (a := a) hM
  obtain ⟨c, hc, hC⟩ := mirror ha h
  obtain ⟨r, hr, hR⟩ := h
  obtain rfl : r' = r := funext fun j => tendsto_nhds_unique (hr' j).2 (hr j)
  obtain rfl : c' = c := funext fun k => tendsto_nhds_unique (hc' k).2 (hc k)
  linarith [tendsto_nhds_unique hS hR, tendsto_nhds_unique hS' hC]

/-- The table with `1/(j² - k²)` in the row `j` and the column `k ≠ j`, and `0` on the diagonal. -/
noncomputable def entry (j k : ℕ) : ℝ := if j = k then 0 else 1 / ((j : ℝ) ^ 2 - (k : ℝ) ^ 2)

theorem entry_mirror (j k : ℕ) : entry j k = -entry k j := by
  unfold entry
  by_cases h : j = k
  · simp [h]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), ← one_div_neg_eq_neg_one_div, neg_sub]

/-- The `2J` terms from `1/(m + 1)` to `1/(m + 2J)` that remain with a minus. -/
noncomputable def rest (J m : ℕ) : ℝ := ∑ i ∈ range (2 * J), 1 / ((m : ℝ) + i + 1)

theorem rest_succ (J m : ℕ) :
    rest J (m + 1) = rest J m + 1 / ((m : ℝ) + 2 * J + 1) - 1 / ((m : ℝ) + 1) := by
  have h1 := sum_range_succ (fun i : ℕ => 1 / ((m : ℝ) + i + 1)) (2 * J)
  have h2 := sum_range_succ' (fun i : ℕ => 1 / ((m : ℝ) + i + 1)) (2 * J)
  have h3 : rest J (m + 1) = ∑ i ∈ range (2 * J), 1 / ((m : ℝ) + (i + 1 : ℕ) + 1) :=
    sum_congr rfl fun i _ => by push_cast; congr 1; ring
  rw [h1] at h2
  push_cast at h2 h3
  rw [h3]
  unfold rest
  rw [add_zero] at h2
  linarith

theorem rest_tendsto (J : ℕ) : Tendsto (rest J) atTop (𝓝 0) := by
  have h : ∀ i ∈ range (2 * J), Tendsto (fun m : ℕ => 1 / ((m : ℝ) + i + 1)) atTop (𝓝 0) := by
    intro i _
    refine ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      (tendsto_add_atTop_nat i)).congr fun m => ?_
    simp
  have h1 := tendsto_finsetSum _ h
  rw [sum_const_zero] at h1
  exact h1

/-- The sum `1 + 1/2 + ⋯ + 1/n`. -/
noncomputable def har (n : ℕ) : ℝ := ∑ i ∈ range n, 1 / ((i : ℝ) + 1)

theorem har_succ (n : ℕ) : har (n + 1) = har n + 1 / ((n : ℝ) + 1) := sum_range_succ _ _

/-- Before the diagonal: the first `m` entries of the row `m + d + 1`. -/
theorem before (m d : ℕ) :
    ∑ k ∈ range m, entry (m + d + 1) (k + 1) =
      1 / (2 * ((m : ℝ) + d + 1)) *
        (har (m + d) - har d + (har (m + d + 1 + m) - har (m + d + 1))) := by
  -- for a fixed row `J` go from one column to the next
  suffices h : ∀ J n d : ℕ, n + d + 1 = J → ∑ k ∈ range n, entry J (k + 1) =
      1 / (2 * (J : ℝ)) * (har (J - 1) - har d + (har (J + n) - har J)) by
    have := h (m + d + 1) m d rfl
    push_cast at this
    simpa using this
  intro J n
  induction n with
  | zero =>
    rintro d rfl
    simp
  | succ n ih =>
    rintro d rfl
    rw [sum_range_succ, ih (d + 1) (by ring), har_succ d, ← add_assoc _ n 1, har_succ (_ + n),
      entry, ite_eq_right (by omega)]
    push_cast
    have a1 : (n : ℝ) + 1 + d + 1 ≠ 0 := by positivity
    have a2 : (d : ℝ) + 1 ≠ 0 := by positivity
    have a3 : (n : ℝ) + 1 + d + 1 + n + 1 ≠ 0 := by positivity
    have a4 : ((n : ℝ) + 1 + d + 1) ^ 2 - (n + 1) ^ 2
        = (d + 1) * (n + 1 + d + 1 + n + 1) := by ring
    rw [a4]
    field_simp
    ring

theorem har_add (n m : ℕ) : har (n + m) = har n + ∑ i ∈ range m, 1 / ((n : ℝ) + i + 1) := by
  unfold har
  rw [sum_range_add]
  push_cast
  rfl

/-- The first `J + m` entries of the row `J` add up to `-1/(2J)` times a bracket. In the bracket remain
`1/J + 1/(2J)`, and with a minus the `2J` terms from `1/(m + 1)` to `1/(m + 2J)`. -/
theorem partial_row (j m : ℕ) :
    ∑ k ∈ range (j + 1 + m), entry (j + 1) (k + 1) =
      -(1 / (2 * ((j : ℝ) + 1)) * (3 / (2 * ((j : ℝ) + 1)) - rest (j + 1) m)) := by
  have p : (j : ℝ) + 1 ≠ 0 := by positivity
  induction m with
  | zero =>
    have h := before j 0
    have e : rest (j + 1) 0 = har (j + 1 + j) + 1 / (2 * ((j : ℝ) + 1)) := by
      have : rest (j + 1) 0 = har (j + 1 + j + 1) := by
        unfold rest har
        rw [show 2 * (j + 1) = j + 1 + j + 1 by ring]
        simp
      rw [this, har_succ]
      push_cast
      congr 2
      ring
    have h0 : har 0 = 0 := by simp [har]
    simp only [add_zero, Nat.cast_zero, h0, sub_zero] at h
    rw [add_zero, sum_range_succ, h, entry, ite_eq_left rfl, e, har_succ j]
    field_simp
    ring
  | succ m ih =>
    rw [← add_assoc, sum_range_succ, ih, rest_succ, entry, ite_eq_right (by omega)]
    push_cast
    have a1 : (m : ℝ) + 1 ≠ 0 := by positivity
    have a2 : (m : ℝ) + 2 * (j + 1) + 1 ≠ 0 := by positivity
    have a4 : ((j : ℝ) + 1) ^ 2 - (j + 1 + m + 1) ^ 2 = -((m + 1) * (m + 2 * (j + 1) + 1)) := by
      ring
    rw [a4]
    field_simp
    ring

/-- The row `j + 1` has the sum `-3/(4 (j+1)²)`. -/
theorem row (j : ℕ) :
    ConvergesTo (fun k => entry (j + 1) (k + 1)) (-(3 / (4 * ((j : ℝ) + 1) ^ 2))) := by
  have p : (j : ℝ) + 1 ≠ 0 := by positivity
  have h := (((rest_tendsto (j + 1)).const_sub (3 / (2 * ((j : ℝ) + 1)))).const_mul
    (1 / (2 * ((j : ℝ) + 1)))).neg
  have e : -(1 / (2 * ((j : ℝ) + 1)) * (3 / (2 * ((j : ℝ) + 1)) - 0))
      = -(3 / (4 * ((j : ℝ) + 1) ^ 2)) := by
    field_simp
    ring
  rw [e] at h
  refine (tendsto_add_atTop_iff_nat (j + 1)).1 (h.congr fun m => ?_)
  rw [← partial_row, add_comm m]

/-- Off the diagonal the entry is at most `1/(j + k)` in size, because `|j² - k²| = |j - k| (j + k)`
and `|j - k| ≥ 1`. -/
theorem entry_small (j k : ℕ) : |entry j k| ≤ 1 / ((j : ℝ) + k) := by
  unfold entry
  split_ifs with h
  · rw [abs_zero]
    positivity
  · have h1 : (1 : ℝ) ≤ |(j : ℝ) - k| := by
      have : (1 : ℤ) ≤ |(j : ℤ) - k| := Int.one_le_abs (by omega)
      exact_mod_cast this
    have h2 : (0 : ℝ) < (j : ℝ) + k := by
      have : 0 < j + k := by omega
      exact_mod_cast this
    rw [abs_div, abs_one, sq_sub_sq, abs_mul, abs_of_pos h2]
    exact one_div_le_one_div_of_le h2 (le_mul_of_one_le_right h2.le h1)

/-- For each `ε > 0` only finitely many entries have a size of `ε` or more. -/
theorem entry_tendsto : Tendsto (fun p : ℕ × ℕ => entry p.1 p.2) cofinite (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  rw [eventually_cofinite]
  refine ((Set.finite_Iio N).prod (Set.finite_Iio N)).subset fun p hp => ?_
  simp only [Set.mem_ofPred_eq, not_lt, Real.dist_eq, sub_zero] at hp
  have h := hp.trans (entry_small p.1 p.2)
  have h0 : (0 : ℝ) < (p.1 : ℝ) + p.2 := one_div_pos.1 (hε.trans_le h)
  have h1 : (p.1 : ℝ) + p.2 < N := ((le_one_div hε h0).1 h).trans_lt hN
  have h2 : p.1 + p.2 < N := by exact_mod_cast h1
  exact ⟨Set.mem_Iio.2 (by omega), Set.mem_Iio.2 (by omega)⟩

/-- The claim `m10`. -/
theorem certificate :
    -- for every table of real numbers with `a j k = -a k j`
    (∀ a : ℕ → ℕ → ℝ, (∀ j k, a j k = -a k j) → ∀ R, RowsFirst a R →
      -- columns first gives `-R`
      ColumnsFirst a (-R) ∧
      -- and `R = 0` if the finite sums of the sizes have a common bound
      ((∃ M, ∀ F : Finset (ℕ × ℕ), ∑ p ∈ F, |a p.1 p.2| ≤ M) → R = 0)) ∧
    -- the example is such a table
    (∀ j k, entry j k = -entry k j) ∧
    -- the row `j ≥ 1` has the sum `-3/(4j²)`
    (∀ j ≥ 1, ConvergesTo (fun k => entry j (k + 1)) (-(3 / (4 * (j : ℝ) ^ 2)))) ∧
    -- with the sum `Z = 1 + 1/4 + 1/9 + ⋯` rows first gives `R = -(3/4) Z`, which is not `0`,
    (∃ Z : ℝ, ConvergesTo (fun j : ℕ => 1 / ((j + 1 : ℕ) : ℝ) ^ 2) Z ∧
      RowsFirst (fun j k => entry (j + 1) (k + 1)) (-(3 / 4) * Z) ∧ -(3 / 4) * Z ≠ 0 ∧
      -- and columns first gives `-R`, another number
      ColumnsFirst (fun j k => entry (j + 1) (k + 1)) (-(-(3 / 4) * Z)) ∧
      -(-(3 / 4) * Z) ≠ -(3 / 4) * Z) ∧
    -- so the finite sums of the sizes have no bound
    (¬ ∃ M, ∀ F : Finset (ℕ × ℕ), ∑ p ∈ F, |entry (p.1 + 1) (p.2 + 1)| ≤ M) ∧
    -- although the entries become small in every direction: for each `ε > 0` all but finitely many
    -- entries of the table are smaller than `ε` in size
    Tendsto (fun p : ℕ × ℕ => entry (p.1 + 1) (p.2 + 1)) cofinite (𝓝 0) := by
  have hs : Summable fun j : ℕ => 1 / ((j + 1 : ℕ) : ℝ) ^ 2 :=
    (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
  have hm : ∀ j k, entry (j + 1) (k + 1) = -entry (k + 1) (j + 1) := fun j k => entry_mirror _ _
  have hZ := hs.hasSum.tendsto_sum_nat
  have pos : 0 < ∑' j : ℕ, 1 / ((j + 1 : ℕ) : ℝ) ^ 2 :=
    hs.tsum_pos (fun j => by positivity) 0 (by norm_num)
  have hR : RowsFirst (fun j k => entry (j + 1) (k + 1))
      (-(3 / 4) * ∑' j : ℕ, 1 / ((j + 1 : ℕ) : ℝ) ^ 2) := by
    refine ⟨_, row, (hZ.const_mul (-(3 / 4))).congr fun n => ?_⟩
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    push_cast
    field_simp
  refine ⟨fun a ha R h => ⟨mirror ha h, zero_of_bounded ha h⟩, entry_mirror, ?_,
    ⟨_, hZ, hR, by linarith, mirror hm hR, by linarith⟩, fun hM => ?_,
    entry_tendsto.comp (((add_left_injective 1).prodMap (add_left_injective 1)).tendsto_cofinite)⟩
  · rintro (_ | j) hj
    · omega
    · simpa using row j
  · have := zero_of_bounded hm hR hM
    linarith

end Arche.Developments.CoinsAndDebts.Claim10
