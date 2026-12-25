import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
-- this linter runs into the recursion limit on the numerals below
set_option linter.constructorNameAsVariable false

open Filter Topology

namespace Arche.Developments.UnderTheBell.Claim7

/-!
Certificate for the claim `m7` of `dev.ana.integral.gaussian.under-the-bell`: how many books reach ten
lengths over the edge.

Let `S n = 1 + 1/2 + ⋯ + 1/n`. The numbers `up n = S n - log n - 1/(2n) + 1/(12n²)` fall and the
numbers `lo n = up n - 1/(120n⁴)` rise. So the exact fractions at `n = 100` enclose `S n` for every
larger `n`, up to `10⁻¹⁰`, and it remains to calculate one logarithm.
-/

/-- `1 + 1/2 + ⋯ + 1/n`. -/
noncomputable def S (n : ℕ) : ℝ := ∑ k ∈ Finset.Icc 1 n, 1 / (k : ℝ)

/-- An upper bound for Euler's constant. -/
noncomputable def up (n : ℕ) : ℝ := S n - Real.log n - 1 / (2 * n) + 1 / (12 * (n : ℝ) ^ 2)

/-- A lower bound for Euler's constant. -/
noncomputable def lo (n : ℕ) : ℝ := up n - 1 / (120 * (n : ℝ) ^ 4)

theorem S_succ (n : ℕ) : S (n + 1) = S n + 1 / ((n : ℝ) + 1) := by
  rw [S, S, Finset.sum_Icc_succ_top (by omega)]
  push_cast
  rfl

theorem S_mono : Monotone S := monotone_nat_of_le_succ fun n => by
  rw [S_succ]
  have : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
  linarith

/-- `log(1 + 1/x)` by the series in `1/(2x + 1)`. -/
theorem log_step {x : ℝ} (hx : 0 < x) :
    2 * (1 / (2 * x + 1) + (1 / (2 * x + 1)) ^ 3 / 3 + (1 / (2 * x + 1)) ^ 5 / 5) ≤
      Real.log (x + 1) - Real.log x ∧
    Real.log (x + 1) - Real.log x ≤ 2 * (1 / (2 * x + 1) + (1 / (2 * x + 1)) ^ 3 / 3 +
      (1 / (2 * x + 1)) ^ 5 / 5 + (1 / (2 * x + 1)) ^ 7 / 7 +
      (1 / (2 * x + 1)) ^ 9 / (1 - (1 / (2 * x + 1)) ^ 2)) := by
  have h0 : 0 ≤ 1 / (2 * x + 1) := by positivity
  have h1 : 1 / (2 * x + 1) < 1 := by rw [div_lt_one (by positivity)]; linarith
  have e : Real.log (x + 1) - Real.log x =
      Real.log ((1 + 1 / (2 * x + 1)) / (1 - 1 / (2 * x + 1))) := by
    rw [← Real.log_div (by positivity) hx.ne']
    congr 1
    have : 1 - 1 / (2 * x + 1) = 2 * x / (2 * x + 1) := by field_simp; ring
    rw [this]
    field_simp
    ring
  have l := Real.sum_range_le_log_div h0 h1 3
  have u := Real.log_div_le_sum_range_add h0 h1 4
  rw [← e] at l u
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_ofNat, Nat.cast_zero,
    Nat.cast_one, pow_one, div_one, zero_add, mul_zero, mul_one] at l u
  constructor <;> linarith

theorem up_step {n : ℕ} (hn : 1 ≤ n) : up (n + 1) ≤ up n := by
  have hx : (0 : ℝ) < n := by exact_mod_cast hn
  have h := (log_step hx).1
  have key : 1 / (2 * ((n : ℝ) + 1)) + 1 / (2 * n) + 1 / (12 * ((n : ℝ) + 1) ^ 2) -
      1 / (12 * (n : ℝ) ^ 2) ≤ 2 * (1 / (2 * (n : ℝ) + 1) + (1 / (2 * (n : ℝ) + 1)) ^ 3 / 3 +
        (1 / (2 * (n : ℝ) + 1)) ^ 5 / 5) := by
    generalize (n : ℝ) = x at hx
    rw [← sub_nonneg]
    have : 2 * (1 / (2 * x + 1) + (1 / (2 * x + 1)) ^ 3 / 3 + (1 / (2 * x + 1)) ^ 5 / 5) -
        (1 / (2 * (x + 1)) + 1 / (2 * x) + 1 / (12 * (x + 1) ^ 2) - 1 / (12 * x ^ 2)) =
        (64 * x ^ 4 + 128 * x ^ 3 + 94 * x ^ 2 + 30 * x + 5) /
          (60 * x ^ 2 * (x + 1) ^ 2 * (2 * x + 1) ^ 5) := by
      field_simp
      ring
    rw [this]
    positivity
  have half : 1 / ((n : ℝ) + 1) = 2 * (1 / (2 * ((n : ℝ) + 1))) := by field_simp
  unfold up
  rw [S_succ]
  push_cast
  linarith

theorem lo_step {n : ℕ} (hn : 1 ≤ n) : lo n ≤ lo (n + 1) := by
  have hx : (0 : ℝ) < n := by exact_mod_cast hn
  have h := (log_step hx).2
  have key : 2 * (1 / (2 * (n : ℝ) + 1) + (1 / (2 * (n : ℝ) + 1)) ^ 3 / 3 +
      (1 / (2 * (n : ℝ) + 1)) ^ 5 / 5 + (1 / (2 * (n : ℝ) + 1)) ^ 7 / 7 +
      (1 / (2 * (n : ℝ) + 1)) ^ 9 / (1 - (1 / (2 * (n : ℝ) + 1)) ^ 2)) ≤
      1 / (2 * ((n : ℝ) + 1)) + 1 / (2 * n) + 1 / (12 * ((n : ℝ) + 1) ^ 2) -
      1 / (12 * (n : ℝ) ^ 2) - 1 / (120 * ((n : ℝ) + 1) ^ 4) + 1 / (120 * (n : ℝ) ^ 4) := by
    generalize (n : ℝ) = x at hx
    have tail : (1 / (2 * x + 1)) ^ 9 / (1 - (1 / (2 * x + 1)) ^ 2) =
        1 / ((2 * x + 1) ^ 7 * (4 * x * (x + 1))) := by
      have : 1 - (1 / (2 * x + 1)) ^ 2 = 4 * x * (x + 1) / (2 * x + 1) ^ 2 := by
        field_simp
        ring
      rw [this]
      field_simp
    rw [tail, ← sub_nonneg]
    have : 1 / (2 * (x + 1)) + 1 / (2 * x) + 1 / (12 * (x + 1) ^ 2) - 1 / (12 * x ^ 2) -
        1 / (120 * (x + 1) ^ 4) + 1 / (120 * x ^ 4) -
        2 * (1 / (2 * x + 1) + (1 / (2 * x + 1)) ^ 3 / 3 + (1 / (2 * x + 1)) ^ 5 / 5 +
          (1 / (2 * x + 1)) ^ 7 / 7 + 1 / ((2 * x + 1) ^ 7 * (4 * x * (x + 1)))) =
        (2560 * x ^ 8 + 10240 * x ^ 7 + 17376 * x ^ 6 + 16288 * x ^ 5 + 9434 * x ^ 4 +
          3668 * x ^ 3 + 952 * x ^ 2 + 126 * x + 7) /
          (840 * x ^ 4 * (x + 1) ^ 4 * (2 * x + 1) ^ 7) := by
      field_simp
      ring
    rw [this]
    positivity
  have half : 1 / ((n : ℝ) + 1) = 2 * (1 / (2 * ((n : ℝ) + 1))) := by field_simp
  unfold lo up
  rw [S_succ]
  push_cast
  linarith

theorem up_le {m n : ℕ} (hm : 1 ≤ m) (h : m ≤ n) : up n ≤ up m := by
  induction n, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih => exact (up_step (hm.trans hk)).trans ih

theorem le_lo {m n : ℕ} (hm : 1 ≤ m) (h : m ≤ n) : lo m ≤ lo n := by
  induction n, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih => exact ih.trans (lo_step (hm.trans hk))

theorem up_tendsto : Tendsto up atTop (𝓝 Real.eulerMascheroniConstant) := by
  have t : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have h := (Real.tendsto_harmonic_sub_log.sub (t.const_mul (1 / 2))).add
    ((t.mul t).const_mul (1 / 12))
  norm_num only [mul_zero, sub_zero, add_zero] at h
  refine h.congr fun n => ?_
  have : (harmonic n : ℝ) = S n := by
    rw [harmonic_eq_sum_Icc, S]
    push_cast
    simp only [one_div]
  rw [this, up]
  ring

theorem lo_tendsto : Tendsto lo atTop (𝓝 Real.eulerMascheroniConstant) := by
  have t : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have h := up_tendsto.sub (((t.mul t).mul (t.mul t)).const_mul (1 / 120))
  norm_num only [mul_zero, sub_zero] at h
  refine h.congr fun n => ?_
  rw [lo]
  ring

theorem gamma_mem {n : ℕ} (hn : 1 ≤ n) :
    lo n ≤ Real.eulerMascheroniConstant ∧ Real.eulerMascheroniConstant ≤ up n :=
  ⟨ge_of_tendsto lo_tendsto ((eventually_ge_atTop n).mono fun _ h => le_lo hn h),
    le_of_tendsto up_tendsto ((eventually_ge_atTop n).mono fun _ h => up_le hn h)⟩

/-- The sum of fractions, seen as a real number. -/
theorem sum_cast (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, 1 / (k : ℝ) = ((∑ k ∈ Finset.Icc 1 n, 1 / (k : ℚ) : ℚ) : ℝ) := by
  push_cast
  rfl

/-- The sum of the first hundred terms, to twelve decimals. -/
theorem S_hundred : (5.187377517639 : ℝ) < S 100 ∧ S 100 < 5.187377517640 := by
  have h : (5.187377517639 : ℚ) < ∑ k ∈ Finset.Icc (1 : ℕ) 100, 1 / (k : ℚ) ∧
      ∑ k ∈ Finset.Icc (1 : ℕ) 100, 1 / (k : ℚ) < 5.187377517640 := by decide +kernel
  rw [S, sum_cast]
  generalize ∑ k ∈ Finset.Icc (1 : ℕ) 100, 1 / (k : ℚ) = q at h
  constructor
  · have := (Rat.cast_lt (K := ℝ)).2 h.1
    norm_num at this ⊢
    exact this
  · have := (Rat.cast_lt (K := ℝ)).2 h.2
    norm_num at this ⊢
    exact this

/-- The logarithm of `2`, from the series in `1/3`. -/
theorem log_two : (0.6931471805599 : ℝ) < Real.log 2 ∧ Real.log 2 < 0.6931471805600 := by
  have l := Real.sum_range_le_log_div (x := 1 / 3) (by norm_num) (by norm_num) 14
  have u := Real.log_div_le_sum_range_add (x := 1 / 3) (by norm_num) (by norm_num) 14
  norm_num [Finset.sum_range_succ] at l u
  constructor <;> linarith

/-- The logarithm of `100`, from `100 = 2 ^ 7 / 1.28`. -/
theorem log_hundred : (4.60517018598 : ℝ) < Real.log 100 ∧ Real.log 100 < 4.60517018599 := by
  have e : Real.log 100 = 7 * Real.log 2 - Real.log ((1 + 7 / 57) / (1 - 7 / 57)) := by
    rw [show (7 : ℝ) * Real.log 2 = (7 : ℕ) * Real.log 2 by norm_num, ← Real.log_pow,
      ← Real.log_div (by norm_num) (by norm_num)]
    norm_num
  have l := Real.sum_range_le_log_div (x := 7 / 57) (by norm_num) (by norm_num) 7
  have u := Real.log_div_le_sum_range_add (x := 7 / 57) (by norm_num) (by norm_num) 7
  rw [e]
  norm_num [Finset.sum_range_succ] at l u ⊢
  obtain ⟨a, b⟩ := log_two
  constructor <;> linarith

/-- The logarithm of `272400600`, from `272400600 = 2 ^ 28 * (1 + y) / (1 - y)`. -/
theorem log_books : (19.4227843348 : ℝ) < Real.log 272400600 ∧ Real.log 272400600 < 19.4227843349 := by
  have e : Real.log 272400600 =
      28 * Real.log 2 + Real.log ((1 + 495643 / 67604507) / (1 - 495643 / 67604507)) := by
    rw [show (28 : ℝ) * Real.log 2 = (28 : ℕ) * Real.log 2 by norm_num, ← Real.log_pow,
      ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have l := Real.sum_range_le_log_div (x := 495643 / 67604507) (by norm_num) (by norm_num) 4
  have u := Real.log_div_le_sum_range_add (x := 495643 / 67604507) (by norm_num) (by norm_num) 4
  rw [e]
  norm_num [Finset.sum_range_succ] at l u ⊢
  obtain ⟨a, b⟩ := log_two
  constructor <;> linarith

/-- Euler's constant to nine decimals. -/
theorem gamma : (0.5772156648 : ℝ) < Real.eulerMascheroniConstant ∧
    Real.eulerMascheroniConstant < 0.5772156651 := by
  obtain ⟨a, b⟩ := gamma_mem (n := 100) (by norm_num)
  obtain ⟨c, d⟩ := S_hundred
  obtain ⟨e, f⟩ := log_hundred
  norm_num [lo, up] at a b
  constructor <;> linarith

/-- With `272400600` books the sum has passed `20`, but by less than the last term. -/
theorem S_books {n : ℕ} (hn : n = 272400600) : 20 ≤ S n ∧ S n < 20 + 1 / 272400600 := by
  have a := le_lo (m := 100) (n := n) (by norm_num) (by omega)
  have b := up_le (m := 100) (n := n) (by norm_num) (by omega)
  have cast : (n : ℝ) = 272400600 := by rw [hn]; norm_num
  obtain ⟨c, d⟩ := S_hundred
  obtain ⟨e, f⟩ := log_hundred
  obtain ⟨g, h⟩ := log_books
  simp only [lo, up, cast] at a b
  norm_num at a b ⊢
  constructor <;> linarith

/-- The claim `m7`. -/
theorem certificate :
    -- the smallest number of books that reach ten lengths over the edge
    IsLeast {n : ℕ | (10 : ℝ) ≤ 1 / 2 * ∑ k ∈ Finset.Icc 1 n, 1 / (k : ℝ)} 272400600 ∧
    -- Euler's constant is `0.5772…`
    (0.5772 < Real.eulerMascheroniConstant ∧ Real.eulerMascheroniConstant < 0.5773) ∧
    -- `e ^ (20 - 0.5772…)`, rounded to a whole number, is the number of books
    |Real.exp (20 - Real.eulerMascheroniConstant) - 272400600| < 1 / 2 ∧
    -- the sum is larger than `ln n + 0.5772…` by about `1/(2n)`, for every `n ≥ 1`
    (∀ n : ℕ, 1 ≤ n →
      1 / (2 * (n : ℝ)) - 1 / (12 * (n : ℝ) ^ 2) ≤
        ∑ k ∈ Finset.Icc 1 n, 1 / (k : ℝ) - Real.log n - Real.eulerMascheroniConstant ∧
      ∑ k ∈ Finset.Icc 1 n, 1 / (k : ℝ) - Real.log n - Real.eulerMascheroniConstant ≤
        1 / (2 * (n : ℝ)) - 1 / (12 * (n : ℝ) ^ 2) + 1 / (120 * (n : ℝ) ^ 4)) := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = 272400600 := ⟨_, rfl⟩
  obtain ⟨s1, s2⟩ := S_books hN
  obtain ⟨g1, g2⟩ := gamma
  rw [← hN]
  refine ⟨⟨?_, ?_⟩, ⟨by linarith, by linarith⟩, ?_, fun n hn => ?_⟩
  · change (10 : ℝ) ≤ 1 / 2 * S N
    linarith
  · intro n hn
    change (10 : ℝ) ≤ 1 / 2 * S n at hn
    by_contra h
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    have h1 : S n ≤ S M := S_mono (by omega)
    have h2 := S_succ M
    have cast : (M : ℝ) + 1 = 272400600 := by exact_mod_cast hN
    rw [cast] at h2
    linarith
  · obtain ⟨l1, l2⟩ := log_books
    set t := 20 - Real.eulerMascheroniConstant - Real.log 272400600 with ht
    have e : Real.exp (20 - Real.eulerMascheroniConstant) = 272400600 * Real.exp t := by
      have h : Real.exp (Real.log 272400600) = 272400600 := Real.exp_log (by norm_num)
      have k : 20 - Real.eulerMascheroniConstant = Real.log 272400600 + t := by rw [ht]; ring
      rw [k, Real.exp_add, h]
    have t1 : -(1e-9 : ℝ) < t := by rw [ht]; norm_num; linarith
    have t2 : t < 1e-9 := by rw [ht]; norm_num; linarith
    have a := Real.add_one_le_exp t
    have b := Real.add_one_le_exp (-t)
    have c : Real.exp t ≤ 1 / (1 - t) := by
      rw [le_div_iff₀ (by norm_num at t2; linarith)]
      have : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos t]
    have f : 1 / (1 - t) < 1 + 1.1e-9 := by
      rw [div_lt_iff₀ (by norm_num at t2; linarith)]
      norm_num at t2 ⊢
      linarith
    rw [e, abs_lt]
    have f := c.trans_lt f
    norm_num at t1 t2 f
    constructor <;> linarith
  · obtain ⟨a, b⟩ := gamma_mem hn
    simp only [lo, up, S] at a b
    constructor <;> linarith

end Arche.Developments.UnderTheBell.Claim7
