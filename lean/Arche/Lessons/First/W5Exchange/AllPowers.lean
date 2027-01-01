import Arche.Lessons.First.W5Exchange.DoubleSum
import Mathlib.Analysis.PSeries

/-!
# The reciprocals of all perfect powers, one for each pair of a base and an exponent

Certificate for `x.ana.exchange.all-powers.solution`. The base `j ≥ 2` and the exponent `s ≥ 2` are
written `j + 2` and `s + 2` with `j, s ≥ 0`. The table is added by rows (one base) and by columns
(one exponent), and `ana.exchange.double-sum` says that the two results agree.
-/

namespace Arche.Lessons.First.W5Exchange.AllPowers

open Filter Topology Finset
open Arche.Lessons.First.W5Near.Series Arche.Lessons.First.W5Exchange.Shared

/-- The number `ζ(s) = 1 + 1/2^s + 1/3^s + ⋯`, for whole numbers `s ≥ 2`. -/
noncomputable def zeta (s : ℕ) : ℝ := ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ s

/-- For `s ≥ 2` the partial sums of `1 + 1/2^s + 1/3^s + ⋯` converge to `zeta s`. -/
theorem zeta_spec {s : ℕ} (hs : 2 ≤ s) :
    ConvergesTo (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ s) (zeta s) := by
  have h : Summable fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ) ^ s :=
    (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (by omega))
  push_cast at h
  exact h.hasSum.tendsto_sum_nat

/-- `ζ(s) - 1 = 1/2^s + 1/3^s + ⋯`. -/
theorem zeta_sub_one {s : ℕ} (hs : 2 ≤ s) :
    ConvergesTo (fun j : ℕ => 1 / ((j : ℝ) + 2) ^ s) (zeta s - 1) := by
  have h := tail (zeta_spec hs) 1
  simp only [sum_range_one, Nat.cast_zero, zero_add, one_pow, div_one] at h
  convert h using 3 with j
  push_cast
  ring

/-- The entry `q^(s+2)` of the table in the row of the base `j + 2`: here `q = 1/(j+2)`, and in (b)
`q = -1/(j+2)`. The geometric series gives the sum `q²/(1 - q)` of the row. -/
theorem geometric {q : ℝ} (hq : |q| < 1) : ConvergesTo (fun s => q ^ (s + 2))
      (q ^ 2 * (1 - q)⁻¹) := by
  have h := (hasSum_geometric_of_abs_lt_one hq).tendsto_sum_nat.const_mul (q ^ 2)
  refine h.congr fun n => ?_
  rw [mul_sum]
  exact sum_congr rfl fun s _ => by ring

theorem abs_inv_lt (j : ℕ) : |1 / ((j : ℝ) + 2)| < 1 := by
  rw [abs_of_pos (by positivity), div_lt_one (by positivity)]
  linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]

/-- (a) The row of the base `j + 2` has the sum `1/(j+1) - 1/(j+2)`. -/
theorem row (j : ℕ) :
    ConvergesTo (fun s => 1 / ((j : ℝ) + 2) ^ (s + 2)) (1 / ((j : ℝ) + 1) - 1 / ((j : ℝ) + 2)) := by
  have h1 : (j : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (j : ℝ) + 2 ≠ 0 := by positivity
  have h3 : (1 - 1 / ((j : ℝ) + 2)) = (j + 1) / (j + 2) := by field_simp; ring
  convert geometric (abs_inv_lt j) using 1
  · funext s
    rw [one_div_pow]
  · rw [h3]
    field_simp
    ring

/-- (b) With alternating signs the row has the sum `1/(j+2) - 1/(j+3)`. -/
theorem row_signs (j : ℕ) :
    ConvergesTo (fun s => (-1) ^ s * (1 / ((j : ℝ) + 2) ^ (s + 2)))
      (1 / ((j : ℝ) + 2) - 1 / ((j : ℝ) + 3)) := by
  have h2 : (j : ℝ) + 2 ≠ 0 := by positivity
  have h1 : (j : ℝ) + 3 ≠ 0 := by positivity
  have h3 : (1 - -(1 / ((j : ℝ) + 2))) = (j + 3) / (j + 2) := by field_simp; ring
  convert geometric (q := -(1 / ((j : ℝ) + 2))) (by rw [abs_neg]; exact abs_inv_lt j) using 1
  · funext s
    rw [neg_pow (1 / ((j : ℝ) + 2)), one_div_pow, pow_add (-1 : ℝ)]
    ring
  · rw [h3]
    field_simp
    ring

/-- (a) The first `J` rows have the sum `1 - 1/(J+1)`. -/
theorem sum_rows (J : ℕ) :
    ∑ j ∈ range J, (1 / ((j : ℝ) + 1) - 1 / ((j : ℝ) + 2)) = 1 - 1 / ((J : ℝ) + 1) := by
  induction J with
  | zero => simp
  | succ J ih => rw [sum_range_succ, ih]; push_cast; ring

/-- (b) The first `J` rows have the sum `1/2 - 1/(J+2)`. -/
theorem sum_rows_signs (J : ℕ) :
    ∑ j ∈ range J, (1 / ((j : ℝ) + 2) - 1 / ((j : ℝ) + 3)) = 1 / 2 - 1 / ((J : ℝ) + 2) := by
  induction J with
  | zero => simp
  | succ J ih => rw [sum_range_succ, ih]; push_cast; ring

/-- Every finite part of the table (a) has a sum of at most `1`. -/
theorem finite_part (F : Finset (ℕ × ℕ)) :
    ∑ p ∈ F, ‖1 / ((p.1 : ℝ) + 2) ^ (p.2 + 2)‖ ≤ 1 := by
  obtain ⟨N, hN⟩ := DoubleSum.box_contains F
  have hpos : ∀ j s : ℕ, 0 ≤ 1 / ((j : ℝ) + 2) ^ (s + 2) := fun j s => by positivity
  have hrow : ∀ j : ℕ, ∑ s ∈ range N, 1 / ((j : ℝ) + 2) ^ (s + 2)
      ≤ 1 / ((j : ℝ) + 1) - 1 / ((j : ℝ) + 2) := fun j =>
    Monotone.ge_of_tendsto
      (monotone_nat_of_le_succ fun n => by
        rw [sum_range_succ]
        exact le_add_of_nonneg_right (hpos j n)) (row j) N
  calc ∑ p ∈ F, ‖1 / ((p.1 : ℝ) + 2) ^ (p.2 + 2)‖
      ≤ ∑ p ∈ range N ×ˢ range N, ‖1 / ((p.1 : ℝ) + 2) ^ (p.2 + 2)‖ :=
        sum_le_sum_of_subset_of_nonneg (hN N le_rfl N le_rfl) fun _ _ _ => norm_nonneg _
    _ = ∑ j ∈ range N, ∑ s ∈ range N, 1 / ((j : ℝ) + 2) ^ (s + 2) := by
        rw [DoubleSum.sum_box]
        exact sum_congr rfl fun j _ => sum_congr rfl fun s _ => Real.norm_of_nonneg (hpos j s)
    _ ≤ ∑ j ∈ range N, (1 / ((j : ℝ) + 1) - 1 / ((j : ℝ) + 2)) := sum_le_sum fun j _ => hrow j
    _ = 1 - 1 / ((N : ℝ) + 1) := sum_rows N
    _ ≤ 1 := sub_le_self _ (by positivity)

/-- The exchange. If the finite sums of absolute values are bounded, the rows have the sums `r j`,
the columns the sums `c s`, and `∑ r j = t`, then `∑ c s = t`. -/
theorem exchange {a : ℕ → ℕ → ℝ} {M t : ℝ} {r c : ℕ → ℝ}
    (hM : ∀ F : Finset (ℕ × ℕ), ∑ p ∈ F, ‖a p.1 p.2‖ ≤ M) (hr : ∀ j, ConvergesTo (a j) (r j))
    (hc : ∀ s, ConvergesTo (fun j => a j s) (c s)) (ht : ConvergesTo r t) : ConvergesTo c t := by
  obtain ⟨t', _, ⟨r', hr', _, hrt⟩, c', hc', _, hct⟩ := DoubleSum.double_sum hM
  obtain rfl : r' = r := funext fun j => tendsto_nhds_unique (hr' j).2 (hr j)
  obtain rfl : c' = c := funext fun s => tendsto_nhds_unique (hc' s).2 (hc s)
  rwa [tendsto_nhds_unique ht hrt]

/-- `x.ana.exchange.all-powers.solution`. The number `ζ(s)` is the sum of its series for `s ≥ 2`, and
(a) `(ζ(2) - 1) + (ζ(3) - 1) + (ζ(4) - 1) + ⋯ = 1`;
(b) `(ζ(2) - 1) - (ζ(3) - 1) + (ζ(4) - 1) - ⋯ = 1/2`. -/
theorem all_powers :
    (∀ s, 2 ≤ s → ConvergesTo (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ s) (zeta s)) ∧
    ConvergesTo (fun s => zeta (s + 2) - 1) 1 ∧
    ConvergesTo (fun s => (-1) ^ s * (zeta (s + 2) - 1)) (1 / 2) := by
  have h0 : Tendsto (fun J : ℕ => 1 / ((J : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨fun s hs => zeta_spec hs, ?_, ?_⟩
  · refine exchange finite_part row (fun s => zeta_sub_one (Nat.le_add_left 2 s)) ?_
    have h := h0.const_sub 1
    rw [sub_zero] at h
    exact h.congr fun J => (sum_rows J).symm
  · refine exchange (a := fun j s => (-1) ^ s * (1 / ((j : ℝ) + 2) ^ (s + 2))) (M := 1)
      (fun F => ?_) row_signs (fun s => ?_) ?_
    -- the absolute values are the entries of (a)
    · refine le_of_eq_of_le (sum_congr rfl fun p _ => ?_) (finite_part F)
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    · exact ((zeta_sub_one (Nat.le_add_left 2 s)).const_mul ((-1) ^ s)).congr fun n => mul_sum _ _ _
    · have h := (h0.comp (tendsto_add_atTop_nat 1)).const_sub (1 / 2)
      rw [sub_zero] at h
      refine h.congr fun J => ?_
      rw [sum_rows_signs, Function.comp_apply]
      push_cast
      ring

end Arche.Lessons.First.W5Exchange.AllPowers
