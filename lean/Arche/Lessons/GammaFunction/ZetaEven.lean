/-
Copyright (c) 2022 David Loeffler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Loeffler
-/
import Mathlib
-- Integration by parts and Fourier inversion adapted from Mathlib.NumberTheory.ZetaValues.
namespace Arche.Lessons.GammaFunction.ZetaEven
noncomputable section

open scoped Nat Real Interval

open Complex MeasureTheory Set intervalIntegral

local notation "𝕌" => UnitAddCircle
theorem integrateParts (k : ℕ) {n : ℤ} (hn : n ≠ 0) :
    bernoulliFourierCoeff k n =
      1 / (-2 * π * I * n) * (ite (k = 1) 1 0 - k * bernoulliFourierCoeff (k - 1) n) := by
  unfold bernoulliFourierCoeff
  rw [AddCircle.fourierCoeffOn_of_hasDerivAt zero_lt_one hn
      (fun x _ => (hasDerivAt_bernoulliFun k x).ofReal_comp)
      ((continuous_ofReal.comp <|
            continuous_const.mul <| Polynomial.continuous _).intervalIntegrable
        _ _)]
  simp_rw [ofReal_one, ofReal_zero, sub_zero, one_mul]
  rw [QuotientAddGroup.mk_zero, AddCircle.fourier_eval_zero, one_mul, ← ofReal_sub,
    bernoulliFun_eval_one, add_sub_cancel_left]
  congr 2
  · split_ifs <;> simp only [ofReal_one, ofReal_zero]
  · simp_rw [ofReal_mul, ofReal_natCast, AddCircle.fourierCoeffOn_const_mul]

/-- The Fourier coefficients of `B₀(x) = 1`. -/
theorem constantCoeff {n : ℤ} (hn : n ≠ 0) : bernoulliFourierCoeff 0 n = 0 := by
  simpa using integrateParts 0 hn

/-- The `0`-th Fourier coefficient of `Bₖ(x)`. -/
theorem meanCoeff {k : ℕ} (hk : k ≠ 0) : bernoulliFourierCoeff k 0 = 0 := by
  simp_rw [bernoulliFourierCoeff, AddCircle.fourierCoeffOn_eq_integral, neg_zero,
    AddCircle.fourier_zero, sub_zero, div_one, one_smul, intervalIntegral.integral_ofReal,
    integral_bernoulliFun_eq_zero hk, ofReal_zero]

theorem coeffFormula {k : ℕ} (hk : k ≠ 0) (n : ℤ) :
    bernoulliFourierCoeff k n = -k ! / (2 * π * I * n) ^ k := by
  rcases eq_or_ne n 0 with (rfl | hn)
  · rw [meanCoeff hk, Int.cast_zero, mul_zero, zero_pow hk,
      div_zero]
  refine Nat.le_induction ?_ (fun k hk h'k => ?_) k (Nat.one_le_iff_ne_zero.mpr hk)
  · rw [integrateParts 1 hn]
    simp only [Nat.cast_one, tsub_self, neg_mul, one_mul, ite_true,
      Nat.factorial_one, pow_one]
    rw [constantCoeff hn, sub_zero, mul_one, div_neg, neg_div]
  · rw [integrateParts (k + 1) hn, ite_eq_right (by grind),
      Nat.add_sub_cancel k 1, h'k, Nat.factorial_succ, zero_sub, Nat.cast_mul, pow_add]
    ring
theorem periodicCoeff {k : ℕ} (hk : k ≠ 0) (n : ℤ) :
    AddCircle.fourierCoeff ((↑) ∘ periodizedBernoulli k : 𝕌 → ℂ) n =
      -k ! / (2 * π * I * n) ^ k := by
  have : ((↑) ∘ periodizedBernoulli k : 𝕌 → ℂ) = AddCircle.liftIco 1 0 ((↑) ∘ bernoulliFun k) := by
    ext1 x; rfl
  rw [this, AddCircle.fourierCoeff_liftIco_eq]
  simpa only [zero_add] using! coeffFormula hk n

theorem absoluteSum {k : ℕ} (hk : 2 ≤ k) :
    Summable (fun n => -k ! / (2 * π * I * n) ^ k : ℤ → ℂ) := by
  have :
      ∀ n : ℤ, -(k ! : ℂ) / (2 * π * I * n) ^ k = -k ! / (2 * π * I) ^ k * (1 / (n : ℂ) ^ k) := by
    intro n; rw [mul_one_div, div_div, ← mul_pow]
  simp_rw [this]
  refine Summable.mul_left _ <| .of_norm ?_
  have : (fun x : ℤ => ‖1 / (x : ℂ) ^ k‖) = fun x : ℤ => |1 / (x : ℝ) ^ k| := by
    ext1 x
    simp only [one_div, norm_inv, norm_pow, norm_intCast, pow_abs, abs_inv]
  simp_rw [this]
  rwa [summable_abs_iff, Real.summable_one_div_int_pow]
theorem invertSeries {k : ℕ} (hk : 2 ≤ k) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    HasSum (fun n : ℤ => 1 / (n : ℂ) ^ k * AddCircle.fourier n (x : 𝕌))
      (-(2 * π * I) ^ k / k ! * bernoulliFun k x) := by
  -- first show it suffices to prove result for `Ico 0 1`
  suffices ∀ {y : ℝ}, y ∈ Ico (0 : ℝ) 1 →
      HasSum (fun (n : ℤ) ↦ 1 / (n : ℂ) ^ k * AddCircle.fourier n y)
        (-(2 * (π : ℂ) * I) ^ k / k ! * bernoulliFun k y) by
    rw [← insert_right_Ico (zero_le_one' ℝ), mem_insert_iff, or_comm] at hx
    rcases hx with (hx | rfl)
    · exact this hx
    · convert this (left_mem_Ico.mpr zero_lt_one) using 1
      · rw [AddCircle.coe_period, QuotientAddGroup.mk_zero]
      · rw [bernoulliFun_endpoints_eq_of_ne_one (by lia : k ≠ 1)]
  intro y hy
  let B : C(𝕌, ℂ) :=
    ContinuousMap.mk ((↑) ∘ periodizedBernoulli k)
      (continuous_ofReal.comp (periodizedBernoulli.continuous (by lia)))
  have step1 : ∀ n : ℤ, AddCircle.fourierCoeff B n = -k ! / (2 * π * I * n) ^ k := by
    rw [ContinuousMap.coe_mk]; exact periodicCoeff (by lia : k ≠ 0)
  have step2 :=
    AddCircle.hasSum_fourier_series_apply_of_summable
      ((absoluteSum hk).congr fun n => (step1 n).symm) y
  simp_rw [step1] at step2
  convert! step2.mul_left (-(2 * ↑π * I) ^ k / (k ! : ℂ)) using 2 with n
  · rw [smul_eq_mul, ← mul_assoc, mul_div, mul_neg, div_mul_cancel₀, neg_neg, mul_pow _ (n : ℂ),
      ← div_div, div_self]
    · rw [Ne, pow_eq_zero_iff', not_and_or]
      exact Or.inl two_pi_I_ne_zero
    · exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  · rw [ContinuousMap.coe_mk, Function.comp_apply, ofReal_inj, periodizedBernoulli,
      AddCircle.liftIco_coe_apply (show y ∈ Ico 0 (0 + 1) by rwa [zero_add])]


theorem pairFrequencies {k : ℕ} (hk : 2 ≤ k) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    HasSum
      (fun n : ℕ =>
        (1 : ℂ) / (n : ℂ) ^ k *
          (AddCircle.fourier n (x : 𝕌) + (-1 : ℂ) ^ k * AddCircle.fourier (-n) (x : 𝕌)))
      (-(2 * π * I) ^ k / k ! * bernoulliFun k x) := by
  convert (invertSeries hk hx).nat_add_neg using 1
  · ext1 n
    rw [Int.cast_neg, mul_add, ← mul_assoc]
    conv_rhs => rw [neg_eq_neg_one_mul, mul_pow, ← div_div]
    congr 2
    rw [div_mul_eq_mul_div₀, one_mul]
    congr 1
    rw [eq_div_iff, ← mul_pow, ← neg_eq_neg_one_mul, neg_neg, one_pow]
    apply pow_ne_zero; rw [neg_ne_zero]; exact one_ne_zero
  · rw [Int.cast_zero, zero_pow (by positivity : k ≠ 0), div_zero, zero_mul, add_zero]
set_option maxHeartbeats 800000 in
theorem cosineSeries {k : ℕ} (hk : k ≠ 0) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    HasSum (fun n : ℕ => 1 / (n : ℝ) ^ (2 * k) * Real.cos (2 * π * n * x))
      ((-1 : ℝ) ^ (k + 1) * (2 * π) ^ (2 * k) / 2 / (2 * k)! *
        (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli (2 * k))).eval x) := by
  have :
    HasSum (fun n : ℕ => 1 / (n : ℂ) ^ (2 * k) *
        (AddCircle.fourier n (x : 𝕌) + AddCircle.fourier (-n) (x : 𝕌)))
      ((-1 : ℂ) ^ (k + 1) * (2 * (π : ℂ)) ^ (2 * k) / (2 * k)! * bernoulliFun (2 * k) x) := by
    convert! pairFrequencies (by lia : 2 ≤ 2 * k) hx using 3
    · rw [pow_mul (-1 : ℂ), neg_one_sq, one_pow, one_mul]
    · rw [pow_add, pow_one]
      conv_rhs =>
        rw [mul_pow]
        enter [1, 2]
        rw [pow_mul, I_sq]
      ring
  have ofReal_two : ((2 : ℝ) : ℂ) = 2 := by norm_cast
  convert! ((hasSum_iff _ _).mp (this.div_const 2)).1 with n
  · convert (ofReal_re _).symm
    rw [ofReal_mul]; rw [← mul_div]; congr
    · rw [ofReal_div, ofReal_one, ofReal_pow]; rfl
    · rw [ofReal_cos, ofReal_mul, AddCircle.fourier_coe_apply, AddCircle.fourier_coe_apply, cos,
        ofReal_one, div_one, div_one, ofReal_mul, ofReal_mul, ofReal_two, Int.cast_neg,
        Int.cast_natCast, ofReal_natCast]
      congr 3
      · ring
      · ring
  · convert (ofReal_re _).symm
    rw [ofReal_mul, ofReal_div, ofReal_div, ofReal_mul, ofReal_pow, ofReal_pow, ofReal_neg,
      ofReal_natCast, ofReal_mul, ofReal_two, ofReal_one]
    rw [bernoulliFun]
    ring
/-- ana.gamma.zeta-even.proof-by-fourier-series, via integration by parts and inversion. -/
theorem byFourier {k : ℕ} (hk : k ≠ 0) :
    HasSum (fun n : ℕ => 1 / (n : ℝ) ^ (2 * k))
      ((-1 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (2 * k - 1) * π ^ (2 * k) *
        bernoulli (2 * k) / (2 * k)!) := by
  convert cosineSeries hk (left_mem_Icc.mpr zero_le_one) using 1
  · ext1 n; rw [mul_zero, Real.cos_zero, mul_one]
  rw [Polynomial.eval_zero_map, Polynomial.bernoulli_eval_zero, eq_ratCast]
  have : (2 : ℝ) ^ (2 * k - 1) = (2 : ℝ) ^ (2 * k) / 2 := by
    rw [eq_div_iff (two_ne_zero' ℝ)]
    conv_lhs =>
      enter [2]
      rw [← pow_one (2 : ℝ)]
    rw [← pow_add, Nat.sub_add_cancel]
    lia
  rw [this, mul_pow]
  ring
/-- ana.gamma.zeta-even.proof-by-fourier-series, special value. -/
theorem squareSum : HasSum (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) (π ^ 2 / 6) := by
  convert byFourier one_ne_zero using 1; rw [mul_one]
  rw [bernoulli_eq_bernoulli'_of_ne_one (by decide : 2 ≠ 1), bernoulli'_two]
  simp [Nat.factorial]; ring

/-- ana.gamma.zeta-even.proof-by-fourier-series, special value. -/
theorem fourthSum : HasSum (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 4) (π ^ 4 / 90) := by
  convert byFourier two_ne_zero using 1
  simp only [Nat.reduceAdd, Nat.reduceMul, Nat.add_one_sub_one]
  rw [bernoulli_eq_bernoulli'_of_ne_one, bernoulli'_four]
  · simp [Nat.factorial]; ring
  · decide

/-- ana.gamma.zeta-even.proof-by-fourier-series, special value. -/
theorem sixthSum : HasSum (fun n : ℕ => 1 / (n : ℝ) ^ 6) (π ^ 6 / 945) := by
  convert byFourier (by decide : 3 ≠ 0) using 1
  norm_num [bernoulli_six, Nat.factorial]
  ring
end
end Arche.Lessons.GammaFunction.ZetaEven

namespace Arche.Lessons.GammaFunction.ZetaEven
noncomputable section
open Real Complex Filter Topology Finset
open scoped Nat

def Z (j : ℕ) := ∑' n : ℕ, 1 / ((n:ℝ)+1)^(2*(j+1))
def pair (x : ℝ) (n k : ℕ) := (x^2 / ((n:ℝ)+1)^2)^(k+1)

lemma noninteger {x : ℝ} (hx : |x| < 1) (h0 : x ≠ 0) : (x:ℂ) ∈ integerComplement := by
  rw [mem_integerComplement_iff]
  rintro ⟨n, hn⟩
  have he : (n:ℝ) = x := by exact_mod_cast hn
  rw [← he, abs_lt] at hx
  have l : -1 < n := by exact_mod_cast hx.1
  have r : n < 1 := by exact_mod_cast hx.2
  exact h0 (by rw [← he, show n = 0 by omega, Int.cast_zero])

lemma row {x : ℝ} (hx : |x| < 1) (n : ℕ) :
    HasSum (pair x n) (x^2 / (((n:ℝ)+1)^2-x^2)) := by
  have h : x^2 < ((n:ℝ)+1)^2 := by
    rw [← sq_abs]
    exact pow_lt_pow_left₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (abs_nonneg x) (by decide)
  let r := x^2 / ((n:ℝ)+1)^2
  have hr : r < 1 := (div_lt_one (by positivity)).mpr h
  have hr0 : 0 ≤ r := by unfold r; positivity
  convert (hasSum_geometric_of_lt_one hr0 hr).mul_right r using 1
  · ext k; exact pow_succ r k
  · unfold r
    field_simp

def frac (x : ℝ) (n : ℕ) := x^2 / (((n:ℝ)+1)^2-x^2)

lemma poles {x : ℝ} (hx : |x| < 1) (h0 : x ≠ 0) :
    HasSum (fun n => ((frac x n):ℂ)) ((1 - x * (π * Complex.cot (π*x)))/2) := by
  have hz := noninteger hx h0
  have h := (summable_cotTerm hz).hasSum
  rw [show (∑' n, cotTerm x n) = π * Complex.cot (π*x) - 1/x from (cot_series_rep' hz).symm] at h
  convert h.mul_left (-(x:ℂ)/2) using 1
  · ext n
    rw [cotTerm_identity hz]
    unfold frac
    push_cast
    rw [show ((n:ℂ)+1)^2-(x:ℂ)^2 = -((x+(n+1:ℂ))*(x-(n+1:ℂ))) by ring, div_neg]
    ring
  · have hn := Complex.ofReal_ne_zero.mpr h0
    field_simp
    ring

lemma fromFractions {x : ℝ} (hx : |x| < 1) (h0 : x ≠ 0) :
    HasSum (fun k : ℕ => ↑(Z k * x^(2*(k+1))) : ℕ → ℂ)
      ((1 - x * (π * Complex.cot (π*x)))/2) := by
  have hf : Summable (frac x) := Complex.summable_ofReal.mp (poles hx h0).summable
  have all : Summable (Function.uncurry (pair x)) := by
    rw [summable_prod_of_nonneg (by intro p; unfold Function.uncurry pair; positivity)]
    exact ⟨fun n => (row hx n).summable, hf.congr fun n => (row hx n).tsum_eq.symm⟩
  have column (k : ℕ) : (∑' n, pair x n k) = Z k * x^(2*(k+1)) := by
    unfold Z
    rw [← tsum_mul_right]
    apply tsum_congr
    intro n
    rw [pair, div_pow, pow_mul, pow_mul]
    ring
  have he := all.tsum_comm
  simp_rw [(fun n => (row hx n).tsum_eq), column] at he
  have hs : Summable (fun k => ∑' n, pair x n k) := all.prod_symm.prod
  simp_rw [column] at hs
  rw [← (poles hx h0).tsum_eq, ← Complex.ofReal_tsum]
  unfold frac
  rw [← he]
  exact Complex.hasSum_ofReal.mpr hs.hasSum

open PowerSeries
def b (k : ℕ) : ℂ := (bernoulli k : ℂ) / k !
def e (k : ℕ) : ℂ := 1 / ((k+1)! : ℂ)

lemma convolution (n : ℕ) :
    (∑ k ∈ range (n+1), b k * e (n-k)) = if n = 0 then 1 else 0 := by
  have h := congrArg (PowerSeries.coeff (n+1)) (bernoulliPowerSeries_mul_exp_sub_one ℂ)
  rw [coeff_mul, coeff_X, Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i (bernoulliPowerSeries ℂ) * coeff j (PowerSeries.exp ℂ - 1)),
    sum_range_succ] at h
  simp only [tsub_self, map_sub, coeff_exp, coeff_one, ite_true, Nat.factorial_zero,
    Nat.cast_one, div_one, map_one, sub_self, mul_zero, add_zero, Nat.add_eq_right] at h
  convert h using 1
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  rw [show n+1-i = n-i+1 by omega, ite_eq_right (by omega)]
  simp [b, e, bernoulliPowerSeries, eq_ratCast]

lemma eBound (k : ℕ) : ‖e k‖ ≤ (1/2:ℝ)^k := by
  have h : 2^k ≤ (k+1)! := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Nat.factorial_succ (k+1)]
      exact Nat.mul_le_mul (by omega) ih
  simp only [e, one_div, norm_inv, Complex.norm_natCast, inv_pow]
  apply inv_anti₀ (by positivity)
  exact_mod_cast h

lemma bBound (n : ℕ) : ‖b n‖ ≤ 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · simp [hn, b]
    have h := convolution n
    rw [sum_range_succ, tsub_self, show e 0 = 1 by simp [e], mul_one, ite_eq_right hn] at h
    rw [eq_neg_of_add_eq_zero_right h, norm_neg, ← sum_range_reflect]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ i ∈ range n, (1/2:ℝ)^(i+1) := by
        apply sum_le_sum
        intro i hi
        have hi' := mem_range.mp hi
        rw [norm_mul, show n-(n-1-i) = i+1 by omega]
        exact (mul_le_of_le_one_left (norm_nonneg _) (ih _ (by omega))).trans (eBound _)
      _ ≤ 1 := by
        simp_rw [pow_succ, ← sum_mul]
        rw [geom_sum_eq (by norm_num : (1/2:ℝ) ≠ 1)]
        rw [show (1/2:ℝ)-1 = -(1/2) by norm_num, div_neg]
        linarith [show 0 ≤ (1/2:ℝ)^n by positivity]


lemma bSum {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun n => ‖b n * z^n‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun n => ?_) (summable_geometric_of_lt_one (norm_nonneg z) hz)
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_left (by positivity) (bBound n)

lemma product {z : ℂ} (hz : ‖z‖ < 1) :
    (∑' n, b n * z^n) * (Complex.exp z - 1) = z := by
  have he : Summable (fun n => ‖e n * z^n‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun n => ?_) (summable_geometric_of_lt_one (norm_nonneg z) hz)
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_left (by positivity)
      ((eBound n).trans (pow_le_one₀ (by norm_num) (by norm_num)))
  have heq : Complex.exp z - 1 = (∑' n, e n * z^n) * z := by
    have h := (hasSum_nat_add_iff' 1).mpr (NormedSpace.expSeries_div_hasSum_exp z)
    simp only [sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at h
    rw [Complex.exp_eq_exp_ℂ, ← h.tsum_eq, ← tsum_mul_right]
    apply tsum_congr; intro n
    rw [e, pow_succ]; ring
  rw [heq, ← mul_assoc, tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm (bSum hz) he]
  suffices (∑' n, ∑ k ∈ range (n+1), b k * z^k * (e (n-k) * z^(n-k))) = 1 by rw [this, one_mul]
  have hc (n : ℕ) : (∑ k ∈ range (n+1), b k * z^k * (e (n-k) * z^(n-k))) =
      (if n = 0 then 1 else 0) * z^n := by
    rw [← convolution, sum_mul]
    apply sum_congr rfl
    intro k hk
    rw [mul_mul_mul_comm, ← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hk))]
  simp_rw [hc]
  rw [tsum_eq_single 0 (fun n hn => by simp [hn])]
  simp

def d : ℂ := 2*π*I
def lhs (n : ℕ) : ℂ :=
  if n = 0 then 1 else if n % 2 = 0 then -2 * Z (n/2-1) else 0
def rhs (n : ℕ) : ℂ := b n * d^n

lemma lhsEven (k : ℕ) : lhs (2*(k+1)) = -2 * Z k := by simp [lhs]
lemma lhsOdd (k : ℕ) : lhs (2*k+1) = 0 := by
  unfold lhs
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

lemma first {x : ℝ} (hx : |x| < 1) (h0 : x ≠ 0) :
    HasSum (fun n => lhs n * (x:ℂ)^n) (x * (π * Complex.cot (π*x))) := by
  rw [← add_zero ((x:ℂ)*_)]
  apply HasSum.even_add_odd
  · rw [← hasSum_nat_add_iff' 1]
    simp only [sum_range_one, mul_zero, pow_zero, mul_one, show lhs 0 = 1 by simp [lhs]]
    convert (fromFractions hx h0).mul_left (-2) using 1
    · ext n
      rw [lhsEven, Complex.ofReal_mul, Complex.ofReal_pow, mul_assoc]
    · ring
  · simp [lhsOdd]

lemma second {x : ℝ} (hx : |x| < 1) (h0 : x ≠ 0) (hz : ‖d*x‖ < 1) :
    HasSum (fun n => rhs n * (x:ℂ)^n)
      (x * (π * Complex.cot (π*x)) - d*x/2) := by
  have hn : Complex.exp (d*x) ≠ 1 := by
    intro he
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp he
    apply (mem_integerComplement_iff.mp (noninteger hx h0))
    refine ⟨n, ?_⟩
    apply mul_right_cancel₀ (show d ≠ 0 by unfold d; exact two_pi_I_ne_zero)
    rw [mul_comm d] at hn
    exact hn.symm
  have eq : (∑' n, b n * (d*x)^n) = d*x / (Complex.exp (d*x)-1) :=
    (eq_div_iff (sub_ne_zero.mpr hn)).mpr (product hz)
  have he : d*x / (Complex.exp (d*x)-1) =
      x * (π * Complex.cot (π*x)) - d*x/2 := by
    rw [Complex.cot_pi_eq_exp_ratio]
    change _ = (x:ℂ)*(π*((Complex.exp (d*x)+1)/(I*(1-Complex.exp (d*x)))))-_
    rw [show 1-Complex.exp (d*x) = -(Complex.exp (d*x)-1) by ring]
    have hn' := sub_ne_zero.mpr hn
    field_simp
    unfold d
    ring_nf
    rw [I_sq]
    ring
  rw [← he, ← eq]
  simpa only [rhs, mul_pow, mul_assoc] using (bSum hz).of_norm.hasSum

-- Removing the linear term leaves precisely the even Bernoulli coefficients.
def evenCoeff (n : ℕ) := if n % 2 = 0 then rhs n else 0

lemma evenSeries {x : ℝ} (hx : |x| < 1) (h0 : x ≠ 0) (hz : ‖d*x‖ < 1) :
    HasSum (fun n => evenCoeff n * (x:ℂ)^n) (x * (π * Complex.cot (π*x))) := by
  have oneTerm : HasSum (fun n : ℕ => if n = 1 then d*x/2 else (0:ℂ)) (d*x/2) := by
    have single := hasSum_single (f := fun n : ℕ => if n = 1 then d*x/2 else (0:ℂ)) 1
      (fun n hn => ite_eq_right hn)
    simpa only [ite_true] using single
  have h := (second hx h0 hz).add oneTerm
  rw [sub_add_cancel] at h
  refine h.congr_fun fun n => ?_
  by_cases hn : n = 1
  · subst n
    norm_num [evenCoeff, rhs, b, bernoulli_one]
    ring
  rw [ite_eq_right hn, add_zero, evenCoeff]
  split
  · rfl
  · have ho : Odd n := by rw [Nat.odd_iff]; omega
    simp [rhs, b, bernoulli_eq_zero_of_odd ho (by omega)]

lemma compare {x : ℝ} (hx : |x| < 1) (hz : ‖d*x‖ < 1) :
    HasSum (fun n => x^n * (lhs n - evenCoeff n).re) 0 := by
  by_cases h0 : x = 0
  · subst x
    exact hasSum_zero.congr_fun (fun n => by cases n <;> simp [lhs, evenCoeff, rhs, b])
  have h := (first hx h0).sub (evenSeries hx h0 hz)
  rw [sub_self] at h
  have r := ((Complex.hasSum_iff _ _).mp h).1
  refine r.congr_fun (fun n => ?_)
  rw [← sub_mul, mul_comm (lhs n - evenCoeff n), ← Complex.ofReal_pow, Complex.re_ofReal_mul]

lemma coefficients (n : ℕ) : (lhs n - evenCoeff n).re = 0 := by
  let p := FormalMultilinearSeries.ofScalars ℝ (fun i => (lhs i - evenCoeff i).re)
  have h : HasFPowerSeriesAt (0 : ℝ → ℝ) p 0 := by
    rw [hasFPowerSeriesAt_iff]
    have ev : ∀ᶠ x : ℝ in 𝓝 0, ‖d*x‖ < 1 :=
      (show Continuous (fun x : ℝ => ‖d*x‖) by fun_prop).continuousAt.eventually
        (gt_mem_nhds (by simp))
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) zero_lt_one, ev] with x hx hz
    simp only [Metric.mem_ball, Real.dist_eq, sub_zero] at hx
    simpa [p] using compare hx hz
  have e := congrArg (fun q : FormalMultilinearSeries ℝ ℝ ℝ => q.coeff n) h.eq_zero
  change p.coeff n = (0 : FormalMultilinearSeries ℝ ℝ ℝ).coeff n at e
  rw [show p.coeff n = (lhs n - evenCoeff n).re by simp [p]] at e
  exact e.trans (by rfl)

lemma evenRhs (k : ℕ) :
    rhs (2*k) = ↑((bernoulli (2*k) : ℝ) / (2*k)! * (2*π)^(2*k) * (-1:ℝ)^k) := by
  rw [rhs, b, d, mul_pow, pow_mul I, I_sq]
  push_cast
  ring

/-- ana.gamma.zeta-even.proof-by-the-cotangent. Compare the partial fractions
and Bernoulli generating function at the even coefficients. -/
theorem byCotangent (k : ℕ) (hk : 1 ≤ k) :
    HasSum (fun n : ℕ => 1 / ((n:ℝ)+1)^(2*k))
      ((-1:ℝ)^(k+1)*(2*π)^(2*k)*bernoulli (2*k)/(2*(2*k)!)) := by
  obtain ⟨j,rfl⟩ : ∃ j, k = j+1 := ⟨k-1, by omega⟩
  have h := coefficients (2*(j+1))
  rw [lhsEven, evenCoeff, ite_eq_left (by omega), evenRhs, Complex.sub_re, Complex.ofReal_re, Complex.re_mul_ofReal] at h
  rw [Complex.neg_re, show (2:ℂ).re = 2 by norm_num] at h
  have hs : Summable (fun n : ℕ => 1/((n:ℝ)+1)^(2*(j+1))) := by
    simpa using (summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by omega : 1 < 2*(j+1)))
  rw [hs.hasSum_iff]
  change Z j = _
  rw [pow_succ (-1:ℝ) (j+1)]
  linear_combination -h/2
/-- ana.gamma.zeta-even.proof-by-the-cotangent, exponents two, four and six. -/
theorem cotValues :
    HasSum (fun n : ℕ => 1/((n:ℝ)+1)^2) (π^2/6) ∧
    HasSum (fun n : ℕ => 1/((n:ℝ)+1)^4) (π^4/90) ∧
    HasSum (fun n : ℕ => 1/((n:ℝ)+1)^6) (π^6/945) := by
  refine ⟨?_, ?_, ?_⟩
  · convert byCotangent 1 (by decide) using 1
    norm_num [bernoulli_two, Nat.factorial]
    ring
  · convert byCotangent 2 (by decide) using 1
    norm_num [bernoulli_four, Nat.factorial]
    ring
  · convert byCotangent 3 (by decide) using 1
    norm_num [bernoulli_six, Nat.factorial]
    ring

end
end Arche.Lessons.GammaFunction.ZetaEven
