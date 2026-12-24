import Arche.Lessons.ElementaryPrimes.Selberg
import Arche.Lessons.ElementaryPrimes.SharedA

/-! Three bounds for the remainder: nt.elementary-primes.remainder.proof. -/

namespace Arche.Lessons.ElementaryPrimes.Remainder
open Finset Real MeasureTheory
open Arche.Lessons.ElementaryPrimes.Defs
open Arche.Lessons.ElementaryPrimes.SharedA
open Arche.Lessons.ArithmeticFunctions
open scoped ArithmeticFunction.vonMangoldt Chebyshev

/-- The left side of step 1. -/
noncomputable def E (x : ℝ) : ℝ := R x * log x + ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n * R (x / n)

/-- Step 1. Selberg's formula for the remainder. -/
lemma step1 : ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, 1 ≤ x → |E x| ≤ K * x := by
  obtain ⟨K, hK⟩ := Selberg.selberg
  refine ⟨|K| + 5, by positivity, fun x hx => ?_⟩
  have x0 : 0 < x := by linarith
  have e : E x = (ψ x * log x + ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n * ψ (x / n) - 2 * x * log x)
      - x * (∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n / n - log x) := by
    have : ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n * R (x / n) =
        ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n * ψ (x / n) - x * ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n / n := by
      rw [mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun n _ => by unfold R; ring
    rw [E, this, R]; ring
  have a := mul_le_mul_of_nonneg_left (MangoldtSums.sum_div hx) x0.le
  rw [← abs_of_pos x0, ← abs_mul, abs_of_pos x0] at a
  have b := (hK x hx).trans (mul_le_mul_of_nonneg_right (le_abs_self K) x0.le)
  rw [e]
  linarith [abs_sub (ψ x * log x + ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n * ψ (x / n) - 2 * x * log x)
    (x * (∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n / n - log x))]

/-- The weights `Λ(n) log n + (Λ * Λ)(n)`. -/
noncomputable def a (n : ℕ) : ℝ := Λ n * log n + ∑ d ∈ n.divisors, Λ d * Λ (n / d)

lemma a_nonneg (n : ℕ) : 0 ≤ a n :=
  add_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (log_natCast_nonneg n))
    (sum_nonneg fun _ _ => mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
      ArithmeticFunction.vonMangoldt_nonneg)

/-- Collect the products of two prime powers. -/
lemma collect (x : ℝ) (f : ℕ → ℝ) :
    ∑ m ∈ Ioc 0 ⌊x⌋₊, Λ m * ∑ n ∈ Ioc 0 ⌊x / m⌋₊, Λ n * f (m * n) =
      ∑ n ∈ Ioc 0 ⌊x⌋₊, (∑ d ∈ n.divisors, Λ d * Λ (n / d)) * f n := by
  simp_rw [mul_sum]
  rw [← pairs x (fun d k => Λ d * (Λ k * f (d * k)))]
  refine sum_congr rfl fun m _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun d hd => ?_
  rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]
  ring

/-- Step 2, the identity obtained from two uses of step 1. -/
lemma twice {x : ℝ} (hx : 1 ≤ x) :
    log x * E x - ∑ m ∈ Ioc 0 ⌊x⌋₊, Λ m * E (x / m) =
      R x * log x ^ 2 + ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n * log n * R (x / n)
        - ∑ n ∈ Ioc 0 ⌊x⌋₊, (∑ d ∈ n.divisors, Λ d * Λ (n / d)) * R (x / n) := by
  have c := collect x (fun n => R (x / n))
  have h : ∑ m ∈ Ioc 0 ⌊x⌋₊, Λ m * E (x / m) =
      ∑ m ∈ Ioc 0 ⌊x⌋₊, Λ m * (R (x / m) * (log x - log m)) +
      ∑ m ∈ Ioc 0 ⌊x⌋₊, Λ m * ∑ n ∈ Ioc 0 ⌊x / m⌋₊, Λ n * R (x / ((m * n : ℕ) : ℝ)) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun m hm => ?_
    have := (mem_upTo hm).1
    rw [E, log_div (by linarith) (by linarith)]
    simp_rw [Nat.cast_mul, div_div]
    ring
  rw [h, c, E, mul_add, mul_sum]
  have : ∑ i ∈ Ioc 0 ⌊x⌋₊, log x * (Λ i * R (x / i)) -
      ∑ m ∈ Ioc 0 ⌊x⌋₊, Λ m * (R (x / m) * (log x - log m)) =
      ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n * log n * R (x / n) := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun n _ => by ring
  linear_combination this

/-- Step 2. The formula without primes. -/
lemma step2 : ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, 1 ≤ x →
    |R x| * log x ^ 2 ≤ ∑ n ∈ Ioc 0 ⌊x⌋₊, a n * |R (x / n)| + K * (x * (1 + log x)) := by
  obtain ⟨K, K0, hK⟩ := step1
  refine ⟨5 * K, by positivity, fun x hx => ?_⟩
  have x0 : 0 < x := by linarith
  have l := log_nonneg hx
  have e₁ : |log x * E x| ≤ log x * (K * x) := by
    rw [abs_mul, abs_of_nonneg l]; exact mul_le_mul_of_nonneg_left (hK x hx) l
  have e₂ : |∑ m ∈ Ioc 0 ⌊x⌋₊, Λ m * E (x / m)| ≤ K * x * (log x + 5) := by
    calc _ ≤ ∑ m ∈ Ioc 0 ⌊x⌋₊, K * x * (Λ m / m) := by
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m hm => ?_)
          rw [abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
          calc _ ≤ Λ m * (K * (x / m)) := mul_le_mul_of_nonneg_left (hK _ (one_le_div hm))
                ArithmeticFunction.vonMangoldt_nonneg
            _ = _ := by ring
      _ ≤ _ := by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left
            (by linarith [(abs_le.mp (MangoldtSums.sum_div hx)).2]) (by positivity)
  have s₁ : |∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n * log n * R (x / n)| ≤
      ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n * log n * |R (x / n)| := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n _ => ?_)
    rw [abs_mul, abs_of_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
      (log_natCast_nonneg n))]
  have s₂ : |∑ n ∈ Ioc 0 ⌊x⌋₊, (∑ d ∈ n.divisors, Λ d * Λ (n / d)) * R (x / n)| ≤
      ∑ n ∈ Ioc 0 ⌊x⌋₊, (∑ d ∈ n.divisors, Λ d * Λ (n / d)) * |R (x / n)| := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n _ => ?_)
    rw [abs_mul, abs_of_nonneg (sum_nonneg fun _ _ =>
      mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ArithmeticFunction.vonMangoldt_nonneg)]
  have t := twice hx
  have q : |R x| * log x ^ 2 = |R x * log x ^ 2| := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg (log x))]
  have sum : ∑ n ∈ Ioc 0 ⌊x⌋₊, a n * |R (x / n)| =
      ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n * log n * |R (x / n)| +
      ∑ n ∈ Ioc 0 ⌊x⌋₊, (∑ d ∈ n.divisors, Λ d * Λ (n / d)) * |R (x / n)| := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun n _ => by rw [a, add_mul]
  have w : 0 ≤ K * x * log x := by positivity
  rw [q, sum]
  obtain ⟨p₁, p₂⟩ := abs_le.mp e₁
  obtain ⟨p₃, p₄⟩ := abs_le.mp e₂
  obtain ⟨p₅, p₆⟩ := abs_le.mp s₁
  obtain ⟨p₇, p₈⟩ := abs_le.mp s₂
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

lemma psi_Icc (x : ℝ) : ∑ k ∈ Icc 0 ⌊x⌋₊, Λ k = ψ x := (Chebyshev.psi_eq_sum_Icc x).symm

/-- Step 3, partial summation: the difference is the integral of `ψ(u)/u`. -/
lemma partialLog {t : ℝ} :
    ψ t * log t - ∑ n ∈ Ioc 0 ⌊t⌋₊, Λ n * log n = ∫ u in Set.Ioc 1 t, u⁻¹ * ψ u := by
  have h := sum_mul_eq_sub_integral_mul₀ (f := log) (fun n => Λ n) (by simp) t
    (fun u hu => differentiableAt_log (by linarith [hu.1]))
    (by
      rw [deriv_log']
      exact (continuousOn_inv₀.mono fun u hu => by
        have := hu.1; simp; linarith).integrableOn_Icc)
  rw [← add_sum_Ioc_eq_sum_Icc (Nat.zero_le _)] at h
  simp only [psi_Icc, deriv_log'] at h
  simp only [ArithmeticFunction.map_zero, mul_zero, zero_add] at h
  simp only [mul_comm (Λ _)]
  linarith

lemma weighted_integrable {g : ℝ → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hg : ContinuousOn g (Set.Icc a b)) :
    IntegrableOn (fun t => g t * ψ t) (Set.Icc a b) := by
  have := integrableOn_mul_sum_Icc (m := 0) (fun n => Λ n) ha hg.integrableOn_Icc
  simpa only [psi_Icc] using this

lemma partialLog_bounds {t : ℝ} (ht : 1 ≤ t) :
    0 ≤ ψ t * log t - ∑ n ∈ Ioc 0 ⌊t⌋₊, Λ n * log n ∧
      ψ t * log t - ∑ n ∈ Ioc 0 ⌊t⌋₊, Λ n * log n ≤ 5 * t := by
  rw [partialLog]
  have c : ContinuousOn (fun u : ℝ => u⁻¹) (Set.Icc 1 t) :=
    continuousOn_inv₀.mono fun u hu => by have := hu.1; simp; linarith
  constructor
  · exact setIntegral_nonneg measurableSet_Ioc fun u hu =>
      mul_nonneg (inv_nonneg.mpr (by linarith [hu.1])) (Chebyshev.psi_nonneg u)
  · calc _ ≤ ∫ _ in Set.Ioc 1 t, (5 : ℝ) := by
          refine setIntegral_mono_on ((weighted_integrable zero_le_one c).mono_set
            Set.Ioc_subset_Icc_self) (by simp) measurableSet_Ioc fun u hu => ?_
          have u0 : 0 < u := by linarith [hu.1]
          rw [inv_mul_le_iff₀ u0, mul_comm]
          exact MangoldtSums.psi_le hu.1.le
      _ ≤ 5 * t := by simp [ht]; linarith

/-- Step 3. The density of the weights. -/
lemma step3 : ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, 1 ≤ t →
    |∑ n ∈ Ioc 0 ⌊t⌋₊, a n - 2 * t * log t| ≤ K * t := by
  obtain ⟨K, hK⟩ := Selberg.selberg
  refine ⟨|K| + 5, by positivity, fun t ht => ?_⟩
  have c := collect t (fun _ => 1)
  simp only [mul_one] at c
  have e : ∑ n ∈ Ioc 0 ⌊t⌋₊, a n = ∑ n ∈ Ioc 0 ⌊t⌋₊, Λ n * log n +
      ∑ n ∈ Ioc 0 ⌊t⌋₊, Λ n * ψ (t / n) := by
    simp only [a, sum_add_distrib, ← c, Chebyshev.psi]
  obtain ⟨p, q⟩ := partialLog_bounds ht
  have b := (hK t ht).trans (mul_le_mul_of_nonneg_right (le_abs_self K) (by linarith))
  obtain ⟨u, v⟩ := abs_le.mp b
  rw [e]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-! ### Step 4 -/

/-- The increasing function that controls the variation of the remainder. -/
noncomputable def H (y : ℝ) : ℝ := ψ y + y

lemma H_nonneg {y : ℝ} (h : 0 ≤ y) : 0 ≤ H y := add_nonneg (Chebyshev.psi_nonneg y) h

lemma variation {u v : ℝ} (h : v ≤ u) : |(|R u| - |R v|)| ≤ H u - H v := by
  refine (abs_abs_sub_abs_le _ _).trans ?_
  have := Chebyshev.psi_mono h
  unfold R H
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma telescope (h : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, (n : ℝ) * (h n - h (n + 1)) = ∑ n ∈ Ioc 0 N, h n - N * h (N + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le _), sum_Ioc_succ_top (Nat.zero_le _), ih]
    push_cast; ring

/-- The estimate `(*)`. -/
lemma star {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊x⌋₊, (n : ℝ) * (H (x / n) - H (x / ((n + 1 : ℕ) : ℝ))) ≤
      6 * (x * (1 + log x)) := by
  have x0 : 0 < x := by linarith
  rw [telescope (fun n => H (x / n))]
  have : 0 ≤ (⌊x⌋₊ : ℝ) * H (x / ((⌊x⌋₊ + 1 : ℕ) : ℝ)) :=
    mul_nonneg (by positivity) (H_nonneg (by positivity))
  calc _ ≤ ∑ n ∈ Ioc 0 ⌊x⌋₊, H (x / n) := by linarith
    _ ≤ ∑ n ∈ Ioc 0 ⌊x⌋₊, 6 * (x / n) := sum_le_sum fun n hn => by
        have := MangoldtSums.psi_le (one_le_div hn)
        unfold H; linarith
    _ = 6 * (x * HarmonicSum.H x) := by rw [← mul_sum, Selberg.sum_inv]
    _ ≤ _ := by
        have := mul_le_mul_of_nonneg_left (HarmonicSum.simple hx).2 x0.le
        linarith

/-- The sums `B(n)` of the comparison weights. -/
noncomputable def B (n : ℕ) : ℝ := if n = 0 then 0 else 2 * (n * log n - n + 1)

/-- The weight `b(n+1)` is twice the integral of the logarithm. -/
lemma B_step {n : ℕ} (hn : 1 ≤ n) :
    B (n + 1) - B n = 2 * ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), log t := by
  rw [integral_log, B, B]
  have n0 : n ≠ 0 := by omega
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, n0, ite_false]
  push_cast; ring

/-- Summation by parts. -/
lemma parts (D g : ℕ → ℝ) (h0 : D 0 = 0) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, (D n - D (n - 1)) * g n =
      ∑ n ∈ Ioc 0 N, D n * (g n - g (n + 1)) + D N * g (N + 1) := by
  induction N with
  | zero => simp [h0]
  | succ N ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le _), sum_Ioc_succ_top (Nat.zero_le _), ih]
    simp only [Nat.add_sub_cancel]
    ring

/-- The integrand on the unit intervals. -/
lemma g_integrable {x s t : ℝ} (hx : 0 < x) (hs : 0 < s) (h : s ≤ t) :
    IntervalIntegrable (fun u => |R (x / u)| * log u) volume s t := by
  have pos : ∀ u ∈ Set.uIcc s t, 0 < u := fun u hu => by
    rw [Set.uIcc_of_le h] at hu; linarith [hu.1]
  have m : AntitoneOn (fun u => ψ (x / u)) (Set.uIcc s t) := fun u hu v _ huv =>
    Chebyshev.psi_mono (div_le_div_of_nonneg_left hx.le (pos u hu) huv)
  have c : ContinuousOn (fun u => x / u) (Set.uIcc s t) :=
    continuousOn_const.div continuousOn_id fun u hu => (pos u hu).ne'
  exact ((m.intervalIntegrable.sub c.intervalIntegrable).abs).mul_continuousOn
    (continuousOn_log.mono fun u hu => (pos u hu).ne')

/-- Compare one term with its integral. -/
lemma term_le {x : ℝ} (hx : 0 < x) {n : ℕ} (hn : 1 ≤ n) :
    (B (n + 1) - B n) * |R (x / ((n + 1 : ℕ) : ℝ))| ≤
      2 * (∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), |R (x / t)| * log t) +
        2 * (n * (H (x / n) - H (x / ((n + 1 : ℕ) : ℝ)))) := by
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have le : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
  set G := |R (x / ((n + 1 : ℕ) : ℝ))|
  set D := H (x / n) - H (x / ((n + 1 : ℕ) : ℝ))
  have i := g_integrable hx (by linarith : (0 : ℝ) < n) le
  have key : ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), log t * G ≤
      ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), (|R (x / t)| * log t + n * D) := by
    refine intervalIntegral.integral_mono_on le
      (intervalIntegral.intervalIntegrable_log'.mul_const _) (i.add (by simp)) fun t ht => ?_
    have t1 : 1 ≤ t := n1.trans ht.1
    have l0 := log_nonneg t1
    have l1 : log t ≤ n := by
      have := log_le_sub_one_of_pos (by linarith : 0 < t)
      have := ht.2; push_cast at this; linarith
    have v := variation (div_le_div_of_nonneg_left hx.le (by linarith) ht.2)
    have w : H (x / t) ≤ H (x / n) := by
      have := div_le_div_of_nonneg_left hx.le (by linarith) ht.1
      exact add_le_add (Chebyshev.psi_mono this) this
    have v' : G - |R (x / t)| ≤ D := by
      have := (abs_le.mp v).1; simp only [G, D]; linarith
    have D0 : 0 ≤ D := by
      have := div_le_div_of_nonneg_left hx.le (by linarith) le
      exact sub_nonneg.mpr (add_le_add (Chebyshev.psi_mono this) this)
    nlinarith [mul_le_mul_of_nonneg_left v' l0, mul_le_mul_of_nonneg_right l1 D0]
  rw [intervalIntegral.integral_add i (by simp), intervalIntegral.integral_mul_const] at key
  simp only [intervalIntegral.integral_const, smul_eq_mul] at key
  rw [B_step hn]
  push_cast at key ⊢
  linarith

/-- The terms of `(*)` are nonnegative. -/
lemma star_nonneg {x : ℝ} (hx : 0 < x) {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ (n : ℝ) * (H (x / n) - H (x / ((n + 1 : ℕ) : ℝ))) := by
  have n1 : (0 : ℝ) < n := by exact_mod_cast hn
  have := div_le_div_of_nonneg_left hx.le n1
    (by push_cast; linarith : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ))
  exact mul_nonneg n1.le (sub_nonneg.mpr (add_le_add (Chebyshev.psi_mono this) this))

/-- The sum with the comparison weights is at most twice the integral, with an error `(*)`. -/
lemma compare {x : ℝ} (hx : 0 < x) (N : ℕ) :
    ∑ n ∈ Ioc 0 (N + 1), (B n - B (n - 1)) * |R (x / n)| ≤
      2 * (∫ t in (1 : ℝ)..((N + 1 : ℕ) : ℝ), |R (x / t)| * log t) +
        2 * ∑ n ∈ Ioc 0 N, (n : ℝ) * (H (x / n) - H (x / ((n + 1 : ℕ) : ℝ))) := by
  induction N with
  | zero => simp [B]
  | succ N ih =>
    have N1 : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by push_cast; linarith [N.cast_nonneg (α := ℝ)]
    have N2 : ((N + 1 : ℕ) : ℝ) ≤ ((N + 1 + 1 : ℕ) : ℝ) := by push_cast; linarith
    have t := term_le hx (by omega : 1 ≤ N + 1)
    have r := sum_Ioc_succ_top (Nat.zero_le N)
      (fun n : ℕ => (n : ℝ) * (H (x / n) - H (x / ((n + 1 : ℕ) : ℝ))))
    rw [sum_Ioc_succ_top (Nat.zero_le (N + 1)), r,
      ← intervalIntegral.integral_add_adjacent_intervals
        (g_integrable hx one_pos N1) (g_integrable hx (by linarith) N2)]
    simp only [Nat.add_sub_cancel]
    linarith

/-- The difference of the sums of the two weights. -/
noncomputable def D (n : ℕ) : ℝ := ∑ i ∈ Ioc 0 n, a i - B n

/-- Step 4, from the sum to the integral in the variable `t`. -/
lemma toIntegral : ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, 1 ≤ x →
    |R x| * log x ^ 2 ≤ 2 * (∫ t in (1 : ℝ)..x, |R (x / t)| * log t) +
      K * (x * (1 + log x)) := by
  obtain ⟨K, K0, hK⟩ := step2
  obtain ⟨L, L0, hL⟩ := step3
  refine ⟨K + 7 * (L + 2) + 12, by positivity, fun x hx => (hK x hx).trans ?_⟩
  have x0 : 0 < x := by linarith
  have l := log_nonneg hx
  have xl : x ≤ x * (1 + log x) := by nlinarith
  set N := ⌊x⌋₊ with hN
  have N1 : 1 ≤ N := Nat.le_floor (by simpa using hx)
  have Nx : (N : ℝ) ≤ x := Nat.floor_le x0.le
  have dBound : ∀ n : ℕ, 1 ≤ n → |D n| ≤ (L + 2) * n := by
    intro n hn
    have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h := hL n n1
    rw [Nat.floor_natCast] at h
    obtain ⟨u, v⟩ := abs_le.mp h
    have n0 : n ≠ 0 := by omega
    rw [D, B, ite_eq_right n0]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have s := star hx
  rw [← hN] at s
  -- the difference of the weights
  have diff : ∑ n ∈ Ioc 0 N, (D n - D (n - 1)) * |R (x / n)| ≤
      7 * (L + 2) * (x * (1 + log x)) := by
    rw [parts D (fun n => |R (x / n)|) (by simp [D, B])]
    have one : ∑ n ∈ Ioc 0 N, D n * (|R (x / n)| - |R (x / ((n + 1 : ℕ) : ℝ))|) ≤
        (L + 2) * (6 * (x * (1 + log x))) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left s (by positivity))
      rw [mul_sum]
      refine sum_le_sum fun n hn => ?_
      have n1 := (mem_Ioc.mp hn).1
      have n1' : (0 : ℝ) < n := by exact_mod_cast n1
      have v := variation (div_le_div_of_nonneg_left x0.le n1'
        (by push_cast; linarith : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ)))
      calc _ ≤ |D n| * |(|R (x / n)| - |R (x / ((n + 1 : ℕ) : ℝ))|)| := by
            rw [← abs_mul]; exact le_abs_self _
        _ ≤ (L + 2) * n * (H (x / n) - H (x / ((n + 1 : ℕ) : ℝ))) :=
            mul_le_mul (dBound n n1) v (abs_nonneg _) (by positivity)
        _ = _ := by ring
    have two : D N * |R (x / ((N + 1 : ℕ) : ℝ))| ≤ (L + 2) * x := by
      have p : 0 < ((N + 1 : ℕ) : ℝ) := by positivity
      have small : x / ((N + 1 : ℕ) : ℝ) < 1 := by
        rw [div_lt_one p]; push_cast; exact Nat.lt_floor_add_one x
      have r : |R (x / ((N + 1 : ℕ) : ℝ))| ≤ 1 := by
        rw [R, Chebyshev.psi_eq_zero_of_lt_two (by linarith), zero_sub, abs_neg,
          abs_of_pos (by positivity)]
        exact small.le
      calc _ ≤ |D N| * 1 :=
            mul_le_mul (le_abs_self _) r (abs_nonneg _) (abs_nonneg _)
        _ ≤ (L + 2) * N := by rw [mul_one]; exact dBound N N1
        _ ≤ _ := mul_le_mul_of_nonneg_left Nx (by positivity)
    have := mul_le_mul_of_nonneg_left xl (by positivity : 0 ≤ L + 2)
    linarith
  -- the comparison weights
  have comp : ∑ n ∈ Ioc 0 N, (B n - B (n - 1)) * |R (x / n)| ≤
      2 * (∫ t in (1 : ℝ)..x, |R (x / t)| * log t) + 12 * (x * (1 + log x)) := by
    have N1' : (1 : ℝ) ≤ N := by exact_mod_cast N1
    have c := compare x0 (N - 1)
    rw [Nat.sub_add_cancel N1] at c
    have sub : ∑ n ∈ Ioc 0 (N - 1), (n : ℝ) * (H (x / n) - H (x / ((n + 1 : ℕ) : ℝ))) ≤
        ∑ n ∈ Ioc 0 N, (n : ℝ) * (H (x / n) - H (x / ((n + 1 : ℕ) : ℝ))) :=
      sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_right (Nat.sub_le N 1))
        fun n hn _ => star_nonneg x0 (mem_Ioc.mp hn).1
    -- the rest of the integral, from `N` to `x`, is nonnegative
    have rest : 0 ≤ ∫ t in (N : ℝ)..x, |R (x / t)| * log t :=
      intervalIntegral.integral_nonneg Nx fun t ht =>
        mul_nonneg (abs_nonneg _) (log_nonneg (N1'.trans ht.1))
    rw [← intervalIntegral.integral_add_adjacent_intervals (g_integrable x0 one_pos N1')
      (g_integrable x0 (by linarith) Nx)]
    linarith
  have whole : ∑ n ∈ Ioc 0 N, a n * |R (x / n)| =
      ∑ n ∈ Ioc 0 N, (D n - D (n - 1)) * |R (x / n)| +
      ∑ n ∈ Ioc 0 N, (B n - B (n - 1)) * |R (x / n)| := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun n hn => ?_
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := (mem_Ioc.mp hn).1; omega⟩
    simp only [D, Nat.add_sub_cancel, sum_Ioc_succ_top (Nat.zero_le m)]
    ring
  rw [whole]
  linarith

/-- Part (a). -/
lemma partA : ∃ K : ℝ, 0 ≤ K ∧ ∀ ξ : ℝ, 0 ≤ ξ →
    ξ ^ 2 * |V ξ| ≤ 2 * (∫ η in (0 : ℝ)..ξ, (ξ - η) * |V η|) + K * (1 + ξ) := by
  obtain ⟨K, K0, hK⟩ := toIntegral
  refine ⟨K, K0, fun ξ hξ => ?_⟩
  have h := hK (exp ξ) (one_le_exp hξ)
  have p := exp_pos ξ
  rw [subst_reflect _ hξ, log_exp, abs_R_exp] at h
  have e : ∫ η in (0 : ℝ)..ξ, exp (ξ - η) * (|R (exp ξ / exp (ξ - η))| * log (exp (ξ - η))) =
      exp ξ * ∫ η in (0 : ℝ)..ξ, (ξ - η) * |V η| := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun η _ => ?_
    have q : exp ξ / exp (ξ - η) = exp η := by rw [← exp_sub]; congr 1; ring
    have r : exp (ξ - η) * exp η = exp ξ := by rw [← exp_add]; congr 1; ring
    simp only [q, log_exp, abs_R_exp]
    linear_combination ((ξ - η) * |V η|) * r
  rw [e] at h
  refine le_of_mul_le_mul_left ?_ p
  linarith

/-- The sum over products of two prime powers increases. -/
lemma products_mono {x y : ℝ} (h : x ≤ y) :
    ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n * ψ (x / n) ≤ ∑ n ∈ Ioc 0 ⌊y⌋₊, Λ n * ψ (y / n) := by
  calc _ ≤ ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n * ψ (y / n) := sum_le_sum fun n _ =>
        mul_le_mul_of_nonneg_left (Chebyshev.psi_mono (by gcongr))
          ArithmeticFunction.vonMangoldt_nonneg
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_right (Nat.floor_le_floor h))
        fun n _ _ => mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Chebyshev.psi_nonneg _)

/-- Step 5 in the variable `x`. -/
lemma growthR : ∃ K : ℝ, 0 ≤ K ∧ ∀ x y : ℝ, 1 ≤ x → x ≤ y →
    |R y| * log y ≤ |R x| * log x + (y * log y - x * log x) + K * y := by
  obtain ⟨K, hK⟩ := Selberg.selberg
  refine ⟨2 * |K|, by positivity, fun x y hx h => ?_⟩
  have y1 : 1 ≤ y := hx.trans h
  obtain ⟨p, q⟩ := abs_le.mp (hK x hx)
  obtain ⟨r, s⟩ := abs_le.mp (hK y y1)
  have m := products_mono h
  have lx := log_nonneg hx
  have ly := log_nonneg y1
  have ll : log x ≤ log y := log_le_log (by linarith) h
  have k₁ := mul_le_mul_of_nonneg_right (le_abs_self K) (by linarith : 0 ≤ x)
  have k₂ := mul_le_mul_of_nonneg_right (le_abs_self K) (by linarith : 0 ≤ y)
  have k₃ := mul_le_mul_of_nonneg_left h (abs_nonneg K)
  have k₄ : 0 ≤ |K| * y := mul_nonneg (abs_nonneg K) (by linarith)
  have low : ψ x * log x ≤ ψ y * log y :=
    mul_le_mul (Chebyshev.psi_mono h) ll lx (Chebyshev.psi_nonneg _)
  have d : 0 ≤ y * log y - x * log x := sub_nonneg.mpr (mul_le_mul h ll lx (by linarith))
  rw [← abs_of_nonneg ly, ← abs_mul, abs_of_nonneg ly, ← abs_of_nonneg lx, ← abs_mul,
    abs_of_nonneg lx]
  obtain ⟨u, v⟩ := abs_le.mp (le_refl |R x * log x|)
  unfold R at u v ⊢
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Part (b). -/
lemma partB : ∃ K : ℝ, 0 ≤ K ∧ ∀ ξ τ : ℝ, 0 < ξ → 0 ≤ τ →
    |V (ξ + τ)| ≤ |V ξ| + τ + K / ξ := by
  obtain ⟨K, K0, hK⟩ := growthR
  refine ⟨K + 1, by positivity, fun ξ τ hξ hτ => ?_⟩
  have h := hK (exp ξ) (exp (ξ + τ)) (one_le_exp hξ.le) (exp_le_exp.mpr (by linarith))
  rw [abs_R_exp, abs_R_exp, log_exp, log_exp] at h
  have e : exp ξ = exp (ξ + τ) * exp (-τ) := by rw [← exp_add]; congr 1; ring
  have p := exp_pos (ξ + τ)
  have t0 := exp_pos (-τ)
  have t1 : exp (-τ) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have t2 : 1 - τ ≤ exp (-τ) := by linarith [add_one_le_exp (-τ)]
  have t3 : τ * exp (-τ) ≤ 1 := by
    have := add_one_le_exp τ
    have q : exp τ * exp (-τ) = 1 := by rw [← exp_add]; simp
    nlinarith
  rw [e] at h
  have h' : |V (ξ + τ)| * (ξ + τ) ≤
      |V ξ| * (exp (-τ) * ξ) + ((ξ + τ) - exp (-τ) * ξ) + K := by
    refine le_of_mul_le_mul_left ?_ p
    linarith
  have u0 : 0 < ξ + τ := by linarith
  have a₁ : |V ξ| * (exp (-τ) * ξ) ≤ |V ξ| * (ξ + τ) := by
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    nlinarith
  have a₂ : (ξ + τ) - exp (-τ) * ξ ≤ τ * (ξ + τ) + 1 := by
    have := mul_le_mul_of_nonneg_left t2 u0.le
    nlinarith
  have a₃ : K + 1 ≤ (K + 1) / ξ * (ξ + τ) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hξ]
    nlinarith
  refine le_of_mul_le_mul_right ?_ u0
  calc _ ≤ _ := h'
    _ ≤ |V ξ| * (ξ + τ) + τ * (ξ + τ) + (K + 1) / ξ * (ξ + τ) := by linarith
    _ = _ := by ring

/-- Step 6, partial summation. -/
lemma partialInv {x : ℝ} (hx : 1 ≤ x) :
    ∫ t in (1 : ℝ)..x, ψ t / t ^ 2 = ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n * (1 / n - 1 / x) := by
  have c : ContinuousOn (fun u : ℝ => -(u ^ 2)⁻¹) (Set.Icc 1 x) := by
    have p : ContinuousOn (fun u : ℝ => u ^ 2) (Set.Icc 1 x) := (continuous_pow 2).continuousOn
    exact (p.inv₀ fun u hu => pow_ne_zero 2 (lt_of_lt_of_le one_pos hu.1).ne').neg
  have d : ∀ u ∈ Set.Icc 1 x, DifferentiableAt ℝ (fun u : ℝ => u⁻¹) u := fun u hu =>
    differentiableAt_inv (by have := hu.1; intro h0; linarith)
  have i : IntegrableOn (deriv fun u : ℝ => u⁻¹) (Set.Icc 1 x) := by
    rw [deriv_inv']; exact c.integrableOn_Icc
  have h := sum_mul_eq_sub_integral_mul₀ (f := fun u : ℝ => u⁻¹) (fun n => Λ n) (by simp) x d i
  rw [← add_sum_Ioc_eq_sum_Icc (Nat.zero_le _)] at h
  simp only [psi_Icc, deriv_inv', ArithmeticFunction.map_zero, mul_zero, zero_add] at h
  rw [intervalIntegral.integral_of_le hx]
  have e : ∫ t in Set.Ioc 1 x, -(t ^ 2)⁻¹ * ψ t = -∫ t in Set.Ioc 1 x, ψ t / t ^ 2 := by
    rw [← integral_neg]; congr 1; ext t; ring
  rw [e] at h
  have s : ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n * (1 / n - 1 / x) =
      ∑ n ∈ Ioc 0 ⌊x⌋₊, (n : ℝ)⁻¹ * Λ n - x⁻¹ * ψ x := by
    rw [Chebyshev.psi, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun n _ => by ring
  rw [s]; linarith

/-- Step 6, the integral from `0`. -/
lemma fromZero {b : ℝ} (hb : 0 ≤ b) : |∫ η in (0 : ℝ)..b, V η| ≤ 10 := by
  have x1 := one_le_exp hb
  have p := exp_pos b
  have e : ∫ η in (0 : ℝ)..b, V η =
      ∑ n ∈ Ioc 0 ⌊exp b⌋₊, Λ n * (1 / n - 1 / exp b) - log (exp b) := by
    have m : Monotone fun ξ => ψ (exp ξ) := Chebyshev.psi_mono.comp exp_monotone
    have i : IntervalIntegrable (fun η => exp (-η) * ψ (exp η)) volume 0 b :=
      m.intervalIntegrable.continuousOn_mul (by fun_prop)
    rw [← partialInv x1, subst_exp _ hb, log_exp]
    unfold V
    rw [intervalIntegral.integral_sub i (by simp)]
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero]
    congr 1
    refine intervalIntegral.integral_congr fun η _ => ?_
    simp only [exp_neg]
    field_simp
  have s : ∑ n ∈ Ioc 0 ⌊exp b⌋₊, Λ n * (1 / n - 1 / exp b) =
      ∑ n ∈ Ioc 0 ⌊exp b⌋₊, Λ n / n - ψ (exp b) / exp b := by
    rw [Chebyshev.psi, sum_div, ← sum_sub_distrib]
    exact sum_congr rfl fun n _ => by ring
  have q : ψ (exp b) / exp b ≤ 5 := (div_le_iff₀ p).mpr (MangoldtSums.psi_le x1)
  have q' : 0 ≤ ψ (exp b) / exp b := div_nonneg (Chebyshev.psi_nonneg _) p.le
  obtain ⟨u, v⟩ := abs_le.mp (MangoldtSums.sum_div x1)
  rw [e, s]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Part (c). -/
lemma partC {a b : ℝ} (ha : 0 ≤ a) (h : a ≤ b) : |∫ η in a..b, V η| ≤ 20 := by
  rw [← intervalIntegral.integral_interval_sub_left (V_integrable 0 b) (V_integrable 0 a)]
  linarith [abs_sub (∫ η in (0 : ℝ)..b, V η) (∫ η in (0 : ℝ)..a, V η),
    fromZero ha, fromZero (ha.trans h)]

/-- nt.elementary-primes.remainder.proof. One constant for all three bounds;
`V ξ = exp (-ξ) * ψ (exp ξ) - 1`. -/
theorem remainder : ∃ K : ℝ,
    (∀ ξ : ℝ, 0 ≤ ξ →
      ξ ^ 2 * |V ξ| ≤ 2 * (∫ η in (0 : ℝ)..ξ, (ξ - η) * |V η|) + K * (1 + ξ)) ∧
    (∀ ξ τ : ℝ, 0 < ξ → 0 ≤ τ → |V (ξ + τ)| ≤ |V ξ| + τ + K / ξ) ∧
    (∀ a b : ℝ, 0 ≤ a → a ≤ b → |∫ η in a..b, V η| ≤ K) := by
  obtain ⟨A, A0, hA⟩ := partA
  obtain ⟨B, B0, hB⟩ := partB
  refine ⟨max A (max B 20), fun ξ h => (hA ξ h).trans ?_, fun ξ τ h t => (hB ξ τ h t).trans ?_,
    fun a b ha h => (partC ha h).trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  · gcongr; exact le_max_left _ _
  · gcongr; exact (le_max_left _ _).trans (le_max_right _ _)

end Arche.Lessons.ElementaryPrimes.Remainder
