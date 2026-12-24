import Arche.Lessons.ElementaryPrimes.Defs
import Arche.Lessons.ArithmeticFunctions.ChebyshevOrder
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! First sums with the von Mangoldt function: nt.elementary-primes.mangoldt-sums.proof. -/

namespace Arche.Lessons.ElementaryPrimes.MangoldtSums
open Finset Real
open Arche.Lessons.ElementaryPrimes.Defs
open scoped ArithmeticFunction.vonMangoldt Chebyshev

/-- Step 1. Each prime up to `x` contributes at most `log x`. -/
lemma psi_le {x : ℝ} (hx : 1 ≤ x) : ψ x ≤ 5 * x := by
  rcases lt_or_ge x 2 with h | h
  · rw [Chebyshev.psi_eq_zero_of_lt_two h]; linarith
  have l : 0 < log x := log_pos (by linarith)
  calc ψ x ≤ Nat.primeCounting ⌊x⌋₊ * log x := Chebyshev.psi_le_primeCounting_mul_log' x
    _ ≤ 5 * (x / log x) * log x :=
        mul_le_mul_of_nonneg_right (ArithmeticFunctions.ChebyshevOrder.chebyshevOrder x h).2 l.le
    _ = 5 * x := by field_simp

/-- Step 2 at an integer: compare the sum of the logarithms with the integral. -/
lemma sum_log_nat {N : ℕ} (hN : 1 ≤ N) :
    N * log N - N + 1 ≤ ∑ n ∈ Ioc 0 N, log (n : ℝ) ∧
      ∑ n ∈ Ioc 0 N, log (n : ℝ) ≤ N * log N - N + 1 + log N := by
  have mono : MonotoneOn log (Set.Icc ((1 : ℕ) : ℝ) N) := fun a ha b _ hab =>
    log_le_log (by have := ha.1; push_cast at this; linarith) hab
  have lo := mono.integral_le_sum_Ico hN
  have up := mono.sum_le_integral_Ico hN
  rw [integral_log] at lo up
  have e₁ : ∑ n ∈ Ioc 0 N, log (n : ℝ) = ∑ i ∈ Ico 1 N, log ((i + 1 : ℕ) : ℝ) := by
    rw [sum_Ico_add' (fun n : ℕ => log (n : ℝ)) 1 N 1,
      show Ioc 0 N = insert 1 (Ico (1 + 1) (N + 1)) by ext; simp; omega, sum_insert (by simp)]
    simp
  have e₂ : ∑ n ∈ Ioc 0 N, log (n : ℝ) = ∑ i ∈ Ico 1 N, log (i : ℝ) + log N := by
    rw [show Ioc 0 N = insert N (Ico 1 N) by ext; simp; omega, sum_insert (by simp), add_comm]
  simp only [Nat.cast_one, log_one, mul_zero] at lo up
  constructor
  · rw [e₁]; linarith
  · rw [e₂]; linarith

/-- The passage from `⌊x⌋` to `x`, with `f t = t log t - t` and `f' = log`. -/
lemma floor_step {N x : ℝ} (hN : 1 ≤ N) (h : N ≤ x) (h' : x ≤ N + 1) :
    0 ≤ (x * log x - x) - (N * log N - N) ∧
      (x * log x - x) - (N * log N - N) ≤ log x := by
  have e : ∫ t in N..x, log t = (x * log x - x) - (N * log N - N) := by rw [integral_log]; ring
  have l : 0 ≤ log x := log_nonneg (by linarith)
  rw [← e]
  refine ⟨intervalIntegral.integral_nonneg h fun t ht => log_nonneg (hN.trans ht.1), ?_⟩
  calc ∫ t in N..x, log t ≤ ∫ _ in N..x, log x :=
        intervalIntegral.integral_mono_on h intervalIntegral.intervalIntegrable_log' (by simp)
          fun t ht => log_le_log (by linarith [ht.1]) ht.2
    _ = (x - N) * log x := by simp
    _ ≤ log x := by nlinarith

/-- Step 2. The sum of the logarithms is `x log x - x` up to `1 + log x`. -/
lemma sum_log {x : ℝ} (hx : 1 ≤ x) :
    x * log x - x - log x ≤ ∑ n ∈ Ioc 0 ⌊x⌋₊, log (n : ℝ) ∧
      ∑ n ∈ Ioc 0 ⌊x⌋₊, log (n : ℝ) ≤ x * log x - x + 1 + log x := by
  have hN : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
  have hN' : (1 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast hN
  have fl : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
  obtain ⟨a, b⟩ := sum_log_nat hN
  obtain ⟨c, d⟩ := floor_step hN' fl (Nat.lt_floor_add_one x).le
  have : log (⌊x⌋₊ : ℝ) ≤ log x := log_le_log (by linarith) fl
  constructor <;> linarith

lemma sum_log_abs {x : ℝ} (hx : 1 ≤ x) :
    |∑ n ∈ Ioc 0 ⌊x⌋₊, log (n : ℝ) - (x * log x - x)| ≤ 1 + log x := by
  obtain ⟨a, b⟩ := sum_log hx
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Step 3. Remove the floors in `T = ∑ Λ d ⌊x / d⌋`. -/
lemma floor_bounds {x : ℝ} (hx : 1 ≤ x) :
    x * ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d - ψ x ≤ ∑ n ∈ Ioc 0 ⌊x⌋₊, log (n : ℝ) ∧
      ∑ n ∈ Ioc 0 ⌊x⌋₊, log (n : ℝ) ≤ x * ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d := by
  rw [sum_log_eq_floor, Chebyshev.psi, mul_sum, ← sum_sub_distrib]
  constructor <;> refine sum_le_sum fun d _ => ?_
  · have := mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one (x / d)).le
      (ArithmeticFunction.vonMangoldt_nonneg (n := d))
    calc _ = Λ d * (x / d) - Λ d := by ring
      _ ≤ _ := by linarith
  · calc _ ≤ Λ d * (x / d) := mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity))
          ArithmeticFunction.vonMangoldt_nonneg
      _ = _ := by ring

lemma sum_div {x : ℝ} (hx : 1 ≤ x) :
    |∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n / n - log x| ≤ 5 := by
  obtain ⟨a, b⟩ := sum_log hx
  obtain ⟨c, d⟩ := floor_bounds hx
  have p := psi_le hx
  have x0 : 0 < x := by linarith
  have q : log x ≤ x - 1 := log_le_sub_one_of_pos x0
  refine abs_le.mpr ⟨?_, ?_⟩
  · refine le_of_mul_le_mul_left ?_ x0
    linarith
  · refine le_of_mul_le_mul_left ?_ x0
    linarith

/-- nt.elementary-primes.mangoldt-sums.proof. All three parts, for every real `x ≥ 1`. -/
theorem mangoldtSums (x : ℝ) (hx : 1 ≤ x) :
    (0 ≤ ψ x ∧ ψ x ≤ 5 * x) ∧
    (∑ n ∈ Ioc 0 ⌊x⌋₊, ψ (x / n) = ∑ n ∈ Ioc 0 ⌊x⌋₊, log (n : ℝ) ∧
      |∑ n ∈ Ioc 0 ⌊x⌋₊, log (n : ℝ) - (x * log x - x)| ≤ 1 + log x) ∧
    |∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n / n - log x| ≤ 5 :=
  ⟨⟨Chebyshev.psi_nonneg x, psi_le hx⟩, ⟨sum_psi_div x, sum_log_abs hx⟩, sum_div hx⟩

end Arche.Lessons.ElementaryPrimes.MangoldtSums
