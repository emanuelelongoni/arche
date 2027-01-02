import Arche.Lessons.Astra.NtDedekindZetaSmallGapsAlgebra1.Shared
import Arche.Lessons.DedekindZeta.Primes

/-! The logarithmic Euler series. Orthogonality makes the real part of each prime-power
contribution nonnegative after summation over the full character group. -/

noncomputable section
namespace Arche.Lessons.Astra.NtDedekindZetaSmallGapsAlgebra1.Logarithms

open Set Metric Filter Topology
open NumberField Module Ideal IsDedekindDomain
open Arche.Lessons.DedekindZeta
open Shared Complex
open scoped Classical nonZeroDivisors ComplexConjugate
set_option maxHeartbeats 800000


variable {K : Type*} [Field K] [NumberField K]

def ell (χ : X K) (s : ℝ) := ∑' P, -log (1 - z χ s P)
def primeSeries (χ : X K) (s : ℝ) := ∑' P, z χ s P

lemma sum_z (χ : X K) {s : ℝ} (hs : 1 < s) : Summable (z χ s) := by
  apply Summable.of_norm
  simp only [norm_z, ofReal_re]
  exact Primes.summable_primes hs

lemma sum_log (χ : X K) {s : ℝ} (hs : 1 < s) :
    Summable fun P => -log (1 - z χ s P) := (sum_z χ hs).clog_one_sub.neg

lemma small (χ : X K) {s : ℝ} (hs : 1 < s) (P : Pr K) :
    ‖z χ s P‖ ≤ (Euler.N P : ℝ)⁻¹ ∧ (Euler.N P : ℝ)⁻¹ ≤ 1 / 2 := by
  constructor
  · rw [norm_z, ofReal_re, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (Primes.one_le_N P) (neg_le_neg hs.le)
  · rw [one_div]
    exact inv_anti₀ (by norm_num) (by exact_mod_cast Euler.two_le_N P)

lemma small' (χ : X K) {s : ℝ} (hs : 1 < s) (P : Pr K) : ‖z χ s P‖ ≤ 1 / 2 :=
  (small χ hs P).1.trans (small χ hs P).2

lemma exponential (χ : X K) {s : ℝ} (hs : 1 < s) : exp (ell χ s) = L χ s := by
  apply HasProd.unique _ (euler χ (s := (s : ℂ)) hs)
  refine (sum_log χ hs).hasSum.cexp.congr_fun ?_
  intro P
  have hn : 1 - z χ s P ≠ 0 := sub_ne_zero.mpr fun h => by
    have := small' χ hs P
    rw [← h, norm_one] at this
    norm_num at this
  rw [Function.comp_apply, exp_neg, exp_log hn]

lemma prime_nonneg {s : ℝ} (hs : 1 < s) (P : Pr K) :
    0 ≤ (∑ χ : X K, -log (1 - z χ s P)).re := by
  have h (χ : X K) : HasSum (fun n : ℕ => z χ s P ^ n / n) (-log (1 - z χ s P)) :=
    hasSum_taylorSeries_neg_log ((small' χ hs P).trans_lt (by norm_num))
  have ha := hasSum_sum (s := Finset.univ) (fun χ _ => h χ)
  rw [← ha.tsum_eq, Complex.re_tsum ha.summable]
  refine tsum_nonneg fun n => ?_
  have hpow (χ : X K) :
      z χ s P ^ n / n = ev χ (pc P ^ n) * (((Euler.N P : ℝ)^(-s) : ℝ) : ℂ)^n / n := by
    rw [z_real, mul_pow, map_pow]
  simp_rw [hpow]
  rw [← Finset.sum_div, ← Finset.sum_mul, sum_chars]
  split_ifs
  · rw [← ofReal_pow, ← ofReal_natCast, ← ofReal_mul, ← ofReal_natCast, ← ofReal_div, ofReal_re]
    positivity
  · simp

/-- Step 3. For real s > 1 the product over all characters has modulus at least one. -/
theorem product_lower {s : ℝ} (hs : 1 < s) : 1 ≤ ‖∏ χ : X K, L χ s‖ := by
  simp_rw [← exponential _ hs]
  rw [← Complex.exp_sum, Complex.norm_exp, Real.one_le_exp_iff]
  have h := hasSum_sum (s := Finset.univ) (fun χ _ => (sum_log (K := K) χ hs).hasSum)
  unfold ell
  rw [← h.tsum_eq, Complex.re_tsum h.summable]
  exact tsum_nonneg fun P => prime_nonneg hs P

/-- The higher powers are bounded by N(P)⁻². -/
lemma log_error (χ : X K) {s : ℝ} (hs : 1 < s) (P : Pr K) :
    ‖-log (1 - z χ s P) - z χ s P‖ ≤ (Euler.N P : ℝ)^(-2 : ℝ) := by
  have half := small' χ hs P
  have ht := norm_log_one_add_sub_self_le (z := -z χ s P) (by rw [norm_neg]; linarith)
  rw [norm_neg, ← sub_eq_add_neg, ← norm_neg (log _ - _), neg_sub] at ht
  rw [sub_eq_neg_add] at ht
  have h : ‖-log (1 - z χ s P) - z χ s P‖ ≤ ‖z χ s P‖ ^ 2 := by
    have hh : (1 - ‖z χ s P‖)⁻¹ ≤ 2 := by
      rw [inv_le_iff_one_le_mul₀ (by linarith)]
      linarith
    convert ht.trans (show ‖z χ s P‖ ^ 2 * (1 - ‖z χ s P‖)⁻¹ / 2 ≤ ‖z χ s P‖ ^ 2 by
      nlinarith [mul_le_mul_of_nonneg_left hh (sq_nonneg ‖z χ s P‖)]) using 2
  refine h.trans ((pow_le_pow_left₀ (norm_nonneg _) (small χ hs P).1 2).trans_eq ?_)
  rw [inv_pow, Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_two]

lemma series_error (χ : X K) {s : ℝ} (hs : 1 < s) :
    ‖ell χ s - primeSeries χ s‖ ≤ Primes.B K := by
  rw [ell, primeSeries, ← (sum_log χ hs).tsum_sub (sum_z χ hs)]
  have g := ((sum_log χ hs).sub (sum_z χ hs)).norm
  exact (norm_tsum_le_tsum_norm g).trans ((g.tsum_le_tsum (log_error χ hs)
    Primes.sum_squares.1).trans Primes.sum_squares.2)

lemma ell_cont (χ : X K) : ContinuousOn (ell χ) (Ioi 1) := by
  intro s hs
  obtain ⟨b,hb,hbs⟩ := exists_between (show (1 : ℝ) < s from hs)
  refine ContinuousAt.continuousWithinAt (ContinuousOn.continuousAt (s := Ioi b) ?_
    (Ioi_mem_nhds hbs))
  refine continuousOn_tsum (u := fun P : Pr K => 3/2 * (Euler.N P : ℝ)^(-b))
    (fun P => ?_) ((Primes.summable_primes hb).mul_left _) (fun P t ht => ?_)
  · have c : Continuous fun t : ℝ => z χ t P := by
      simp_rw [z_real]
      have h := (Primes.N_pos P).ne'
      fun_prop (disch := simp [h])
    refine (ContinuousOn.clog (continuous_const.sub c).continuousOn fun t ht => ?_).neg
    rw [sub_eq_add_neg]
    exact mem_slitPlane_of_norm_lt_one (by rw [Pi.neg_apply, norm_neg]; linarith [small' χ (hb.trans ht) P])
  · rw [norm_neg, sub_eq_add_neg]
    refine (norm_log_one_add_half_le_self (by rw [norm_neg]; exact small' χ (hb.trans ht) P)).trans ?_
    rw [norm_neg, norm_z, ofReal_re]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
      (Primes.one_le_N P) (neg_le_neg (le_of_lt ht))) (by norm_num)

end Arche.Lessons.Astra.NtDedekindZetaSmallGapsAlgebra1.Logarithms
