import Arche.Lessons.ClassicalNumbers.CotangentSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# The sum of the reciprocal squares, by cotangents

Each partial sum lies between two numbers that come from the finite sums of `cot²` and `1/sin²`.
-/

namespace Arche.Lessons.ClassicalNumbers.BaselCotangents

open Finset Filter Topology CotangentSum

/-- `cot² x < 1/x² < 1/sin² x` for `0 < x < π/2`. -/
lemma between {x : ℝ} (h₀ : 0 < x) (h₁ : x < Real.pi / 2) :
    Real.cot x ^ 2 < 1 / x ^ 2 ∧ 1 / x ^ 2 < 1 / Real.sin x ^ 2 := by
  have hs : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi h₀ (by linarith)
  have h₂ : Real.sin x < x := Real.sin_lt h₀
  have h₃ : x < Real.tan x := Real.lt_tan h₀ h₁
  constructor
  · have e : Real.cot x ^ 2 = 1 / Real.tan x ^ 2 := by
      rw [Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos, div_pow, div_pow, one_div_div]
    rw [e]
    exact one_div_lt_one_div_of_lt (by positivity) (pow_lt_pow_left₀ h₃ h₀.le two_ne_zero)
  · exact one_div_lt_one_div_of_lt (by positivity) (pow_lt_pow_left₀ h₂ hs.le two_ne_zero)

/-- The sum in the middle, for the angles `x = kπ/(2m+1)`. -/
lemma middle (m : ℕ) : ∑ k ∈ Icc 1 m, 1 / (k * Real.pi / (2 * m + 1) : ℝ) ^ 2 =
    (2 * m + 1) ^ 2 / Real.pi ^ 2 * ∑ k ∈ Icc 1 m, 1 / (k : ℝ) ^ 2 := by
  rw [mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have : (k : ℝ) ≠ 0 := by
    have := (mem_Icc.mp hk).1
    positivity
  have := Real.pi_ne_zero
  field_simp

/-- Step 1: a partial sum between two bounds. -/
theorem bounds {m : ℕ} (hm : 1 ≤ m) :
    Real.pi ^ 2 / (2 * m + 1) ^ 2 * (m * (2 * m - 1) / 3) < ∑ k ∈ Icc 1 m, 1 / (k : ℝ) ^ 2 ∧
    ∑ k ∈ Icc 1 m, 1 / (k : ℝ) ^ 2 < Real.pi ^ 2 / (2 * m + 1) ^ 2 * (2 * m * (m + 1) / 3) := by
  have hne : (Icc 1 m).Nonempty := ⟨1, by simp [hm]⟩
  have each : ∀ k ∈ Icc 1 m, _ := fun k hk =>
    between (angle_pos (mem_Icc.mp hk).1) (angle_lt (mem_Icc.mp hk).2)
  have low := sum_lt_sum_of_nonempty hne fun k hk => (each k hk).1
  have high := sum_lt_sum_of_nonempty hne fun k hk => (each k hk).2
  simp only [angle] at low high
  rw [middle, (cotangentSum hm).1] at low
  rw [middle, (cotangentSum hm).2] at high
  have hp : 0 < Real.pi ^ 2 / (2 * (m : ℝ) + 1) ^ 2 := by have := Real.pi_pos; positivity
  have cancel : ∀ s : ℝ,
      Real.pi ^ 2 / (2 * (m : ℝ) + 1) ^ 2 * ((2 * m + 1) ^ 2 / Real.pi ^ 2 * s) = s := by
    intro s
    have := Real.pi_ne_zero
    field_simp
  constructor
  · simpa only [cancel] using mul_lt_mul_of_pos_left low hp
  · simpa only [cancel] using mul_lt_mul_of_pos_left high hp

/-- The number `1/(2m+1)` tends to `0`. -/
lemma small : Tendsto (fun m : ℕ => 1 / (2 * (m : ℝ) + 1)) atTop (𝓝 0) := by
  refine tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ ?_)
  exact tendsto_natCast_atTop_atTop.const_mul_atTop two_pos

/-- Step 2: the first quotient tends to `1/6`. -/
lemma limit_low :
    Tendsto (fun m : ℕ => (m : ℝ) * (2 * m - 1) / (3 * (2 * m + 1) ^ 2)) atTop (𝓝 (1 / 6)) := by
  have h := (((tendsto_const_nhds (x := (1 : ℝ))).sub small).mul
    ((tendsto_const_nhds (x := (1 : ℝ))).sub (small.const_mul 2))).div_const 6
  convert h using 2
  · field_simp
    ring
  · norm_num

/-- Step 2: the second quotient tends to `1/6`. -/
lemma limit_high :
    Tendsto (fun m : ℕ => 2 * (m : ℝ) * (m + 1) / (3 * (2 * m + 1) ^ 2)) atTop (𝓝 (1 / 6)) := by
  have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub (small.pow 2)).div_const 6
  convert h using 2
  · field_simp
    ring
  · norm_num

/-- Step 2: the partial sums tend to `π²/6`. -/
theorem partial_sums :
    Tendsto (fun m : ℕ => ∑ k ∈ Icc 1 m, 1 / (k : ℝ) ^ 2) atTop (𝓝 (Real.pi ^ 2 / 6)) := by
  have low := limit_low.const_mul (Real.pi ^ 2)
  have high := limit_high.const_mul (Real.pi ^ 2)
  rw [mul_one_div] at low high
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low high ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with m hm
    refine le_of_eq_of_le ?_ (bounds hm).1.le
    field_simp
  · filter_upwards [eventually_ge_atTop 1] with m hm
    refine le_of_le_of_eq (bounds hm).2.le ?_
    field_simp

/-- Certifies ana.series.basel.proof-by-cotangents: the series `∑ 1/n²` over `n ≥ 1` converges
and has the sum `π²/6`. -/
theorem basel : HasSum (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) (Real.pi ^ 2 / 6) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun n => by positivity)]
  convert partial_sums using 2 with m
  rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
  simp [add_comm]

/-- The remark in ana.series.basel.proof-by-cotangents: the two bounds differ by
`π² m/(2m+1)²`, which is less than `π²/(4m)`. -/
theorem difference {m : ℕ} (hm : 1 ≤ m) :
    Real.pi ^ 2 / (2 * m + 1) ^ 2 * (2 * m * (m + 1) / 3) -
      Real.pi ^ 2 / (2 * m + 1) ^ 2 * (m * (2 * m - 1) / 3) =
      Real.pi ^ 2 * m / (2 * m + 1) ^ 2 ∧
    Real.pi ^ 2 * m / (2 * m + 1) ^ 2 < Real.pi ^ 2 / (4 * m) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  constructor
  · field_simp
    ring
  · rw [div_lt_div_iff₀ (by positivity) (by positivity), mul_assoc]
    apply mul_lt_mul_of_pos_left _ (pow_pos Real.pi_pos 2)
    nlinarith

end Arche.Lessons.ClassicalNumbers.BaselCotangents
