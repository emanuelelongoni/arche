import Mathlib
import Arche.Lessons.Next.N5Irrational.UnitFractions

/-! Two sums with towers of two (`x.nt.irrational.numerators`). -/

namespace Arche.Lessons.Next.N5Irrational.Numerators
open Finset Filter Topology

private lemma tower (n : ℕ) : (2 : ℤ) ≤ 2 ^ 2 ^ n := by
  simpa using pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) (Nat.one_le_two_pow (n := n))

private lemma sq (n : ℕ) : (2 : ℤ) ^ 2 ^ (n + 1) = (2 ^ 2 ^ n) ^ 2 := by rw [← pow_mul, pow_succ]

/-- Step 1: `a = 2^(2^n) - 1` is followed by `a² + 2a > a² - a + 1`. -/
lemma first : Irrational (∑' n : ℕ, 1 / ((2 : ℝ) ^ 2 ^ (n + 1) - 1)) := by
  have next (n : ℕ) : (2 : ℤ) ^ 2 ^ (n + 1 + 1) - 1
      = (2 ^ 2 ^ (n + 1) - 1) ^ 2 + 2 * (2 ^ 2 ^ (n + 1) - 1) := by rw [sq (n + 1)]; ring
  have three (n : ℕ) : (3 : ℤ) ≤ 2 ^ 2 ^ (n + 1) - 1 := by rw [sq]; nlinarith [tower n]
  have key := (UnitFractions.unitFractions (fun n => 2 ^ 2 ^ (n + 1) - 1)
    (fun n => by linarith [three n]) (fun n => by simp only [next]; linarith [three n])).2
  push_cast at key
  rintro ⟨r, hr⟩
  obtain ⟨m, hm⟩ := key.mp ⟨r, hr.symm⟩
  have := hm m le_rfl
  rw [next] at this
  linarith [three m]

/-- Step 2: with `x = 2^(-2^n)` the terms are `x/(1-x) - x²/(1-x²)`, so the sum telescopes. -/
lemma second : HasSum (fun n : ℕ => (2 : ℝ) ^ 2 ^ n / (2 ^ 2 ^ (n + 1) - 1)) 1 := by
  let x : ℕ → ℝ := fun n => (1 / 2) ^ 2 ^ n
  have x_sq (n) : x (n + 1) = x n ^ 2 := by simp only [x]; rw [← pow_mul, pow_succ]
  have x_pos (n) : 0 < x n := by positivity
  have x_half (n) : x n ≤ 1 / 2 := by
    simpa [x] using pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      (Nat.one_le_two_pow (n := n))
  have term (n : ℕ) : (2 : ℝ) ^ 2 ^ n / (2 ^ 2 ^ (n + 1) - 1) = x n / (1 - x n ^ 2) := by
    have e : (2 : ℝ) ^ 2 ^ n = 1 / x n := by simp [x]
    have e' : (2 : ℝ) ^ 2 ^ (n + 1) = (2 ^ 2 ^ n) ^ 2 := by rw [← pow_mul, pow_succ]
    have := x_pos n; have := x_half n
    have h1 : 1 - x n ^ 2 ≠ 0 := by nlinarith
    rw [e', e]; field_simp
  have split (n : ℕ) : x n / (1 - x n ^ 2) = x n / (1 - x n) - x (n + 1) / (1 - x (n + 1)) := by
    have := x_pos n; have := x_half n
    have h1 : 1 - x n ≠ 0 := by linarith
    have h2 : 1 + x n ≠ 0 := by linarith
    have h3 : 1 - x n ^ 2 = (1 - x n) * (1 + x n) := by ring
    rw [x_sq, h3]; field_simp; ring
  have nonneg (n : ℕ) : 0 ≤ (2 : ℝ) ^ 2 ^ n / (2 ^ 2 ^ (n + 1) - 1) := by
    rw [term]; have := x_pos n; have := x_half n
    exact div_nonneg (x_pos n).le (by nlinarith)
  rw [hasSum_iff_tendsto_nat_of_nonneg nonneg]
  have part (N : ℕ) : ∑ n ∈ range N, (2 : ℝ) ^ 2 ^ n / (2 ^ 2 ^ (n + 1) - 1)
      = 1 - x N / (1 - x N) := by
    simp_rw [term, split]
    rw [sum_range_sub']
    norm_num [x]
  simp_rw [part]
  have x0 : Tendsto x atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < 2))
  simpa using tendsto_const_nhds.sub (x0.div (tendsto_const_nhds.sub x0) (by norm_num))

/-- Part (c): no term of the second sum is a unit fraction. -/
lemma notUnit (n : ℕ) (a : ℤ) : (2 : ℝ) ^ 2 ^ n / (2 ^ 2 ^ (n + 1) - 1) ≠ 1 / a := by
  intro h
  have d : (2 : ℝ) ^ 2 ^ (n + 1) - 1 ≠ 0 := by
    have : (2 : ℝ) ^ 2 ^ (n + 1) ≥ 2 := by exact_mod_cast tower (n + 1)
    linarith
  rcases eq_or_ne a 0 with rfl | ha
  · simp [d] at h
  have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha
  rw [div_eq_div_iff d ha', one_mul] at h
  have hZ : (2 : ℤ) ^ 2 ^ n * a = 2 ^ 2 ^ (n + 1) - 1 := by exact_mod_cast h
  have e1 : (2 : ℤ) ∣ 2 ^ 2 ^ n * a := (dvd_pow_self _ (by positivity)).mul_right _
  have e2 : (2 : ℤ) ∣ 2 ^ 2 ^ (n + 1) := dvd_pow_self _ (by positivity)
  omega

/-- `x.nt.irrational.numerators.solution`. (a) The first sum converges and is irrational, (b) the
second is `1`, and (c) no term of the second is a unit fraction; the first terms are as given. -/
theorem numerators :
    (Summable (fun n : ℕ => 1 / ((2 : ℝ) ^ 2 ^ (n + 1) - 1)) ∧
      Irrational (∑' n : ℕ, 1 / ((2 : ℝ) ^ 2 ^ (n + 1) - 1))) ∧
    HasSum (fun n : ℕ => (2 : ℝ) ^ 2 ^ n / (2 ^ 2 ^ (n + 1) - 1)) 1 ∧
    (∀ (n : ℕ) (a : ℤ), (2 : ℝ) ^ 2 ^ n / (2 ^ 2 ^ (n + 1) - 1) ≠ 1 / a) ∧
    ((fun n : ℕ => (2 : ℚ) ^ 2 ^ n / (2 ^ 2 ^ (n + 1) - 1)) 0 = 2 / 3 ∧
      (fun n : ℕ => (2 : ℚ) ^ 2 ^ n / (2 ^ 2 ^ (n + 1) - 1)) 1 = 4 / 15 ∧
      (fun n : ℕ => (2 : ℚ) ^ 2 ^ n / (2 ^ 2 ^ (n + 1) - 1)) 2 = 16 / 255) := by
  refine ⟨⟨?_, first⟩, second, notUnit, by norm_num⟩
  -- the terms are at most those of the second sum
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) second.summable
  all_goals
    have h1 : (1 : ℝ) < 2 ^ 2 ^ (n + 1) := one_lt_pow₀ (by norm_num) (by positivity)
  · exact one_div_nonneg.mpr (by linarith)
  · exact div_le_div_of_nonneg_right (one_le_pow₀ (by norm_num)) (by linarith)

end Arche.Lessons.Next.N5Irrational.Numerators
