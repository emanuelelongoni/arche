import Mathlib
import Arche.Lessons.FourierPointwise.Shared
import Arche.Lessons.FourierPointwise.SecondDifferences

open MeasureTheory Filter Topology ComplexConjugate
noncomputable section
open scoped Real

namespace Arche.Lessons.FourierPointwise.Uniqueness
open Shared (wave)
open SecondDifferences (u)

variable (c : ℤ → ℂ)

/-- The symmetric partial sum of a trigonometric series with arbitrary coefficients. -/
def P (N : ℕ) (x : ℝ) : ℂ := ∑ n ∈ Finset.Icc (-(N : ℤ)) N, c n * wave n x

/-- The two terms with the frequencies `n` and `-n`. -/
def A (n : ℕ) (x : ℝ) : ℂ := c n * wave n x + c (-n) * wave (-n) x

/-- The terms `A_0 = c_0, A_1(x), A_2(x), …` of the series. -/
def term (x : ℝ) (n : ℕ) : ℂ := if n = 0 then c 0 else A c n x

/-- The sum `|c_n| + |c_{-n}|`. -/
def rho (n : ℕ) : ℝ := ‖c n‖ + ‖c (-n)‖

lemma A_cont (n : ℕ) : Continuous (A c n) := by unfold A; fun_prop

lemma A_le (n : ℕ) (x : ℝ) : ‖A c n x‖ ≤ rho c n := by
  refine (norm_add_le _ _).trans_eq ?_
  rw [norm_mul, norm_mul, Shared.wave_norm, Shared.wave_norm, mul_one, mul_one, rho]

lemma partials (x : ℝ) (N : ℕ) : ∑ n ∈ Finset.range (N+1), term c x n = P c N x := by
  rw [P, Shared.pair, Finset.sum_range_succ']
  simp only [term, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, ite_true, A,
    Shared.wave_zero, mul_one]
  rw [add_comm]
  push_cast; rfl

/-- The mean square of `A_n`. -/
lemma meanSquare {n : ℕ} (hn : 1 ≤ n) :
    (∫ x in (0:ℝ)..1, ‖A c n x‖ ^ 2) = ‖c n‖ ^ 2 + ‖c (-n)‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  have cw (m : ℤ) (x : ℝ) : conj (wave m x) = wave (-m) x := by
    rw [← Shared.wave_fourier, ← Shared.wave_fourier, AddCircle.fourier_neg]
  have e (x : ℝ) : ((‖A c n x‖ ^ 2 : ℝ) : ℂ) = ((‖c n‖ ^ 2 + ‖c (-n)‖ ^ 2 : ℝ) : ℂ) +
      (c n * conj (c (-n)) * wave (n + n) x + c (-n) * conj (c n) * wave (-n + -n) x) := by
    have w0 : wave n x * wave (-n) x = 1 := by rw [Shared.wave_mul]; simp
    push_cast
    simp only [← Complex.mul_conj', A, map_add, map_mul, cw, neg_neg, ← Shared.wave_mul]
    linear_combination (c n * conj (c n) + c (-n) * conj (c (-n))) * w0
  simp only [e]
  rw [intervalIntegral.integral_add (by simp) (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    Shared.wave_mean, Shared.wave_mean, ite_eq_right (by omega), ite_eq_right (by omega)]
  simp

variable {c}

lemma term_zero (h : ∀ x, Tendsto (fun N => P c N x) atTop (𝓝 0)) (x : ℝ) :
    Tendsto (fun N => ∑ n ∈ Finset.range N, term c x n) atTop (𝓝 0) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  simpa only [partials] using h x

/-- Step 1. The coefficients tend to zero, by dominated convergence. -/
lemma rho_zero (h : ∀ x, Tendsto (fun N => P c N x) atTop (𝓝 0)) :
    Tendsto (rho c) atTop (𝓝 0) := by
  have r0 (n : ℕ) : 0 ≤ rho c n := by unfold rho; positivity
  by_contra hne
  obtain ⟨δ, hδ, hf⟩ : ∃ δ > 0, ∃ᶠ n in atTop, δ ≤ rho c n := by
    by_contra! hc
    refine hne (NormedAddGroup.tendsto_nhds_zero.mpr fun δ hδ => ?_)
    filter_upwards [hc δ hδ] with n hn
    rwa [Real.norm_eq_abs, abs_of_nonneg (r0 n)]
  obtain ⟨φ, hφ, hp⟩ := extraction_of_frequently_atTop (hf.and_eventually (eventually_ge_atTop 1))
  let g : ℕ → ℝ → ℝ := fun k x => ‖A c (φ k) x‖ ^ 2 / rho c (φ k) ^ 2
  have g1 (k : ℕ) (x : ℝ) : ‖g k x‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_one (pow_pos (hδ.trans_le (hp k).1) 2)]
    exact pow_le_pow_left₀ (norm_nonneg _) (A_le c _ x) 2
  have A0 (x : ℝ) : Tendsto (fun n => A c n x) atTop (𝓝 0) := by
    have t := term_zero h x
    have s := ((tendsto_add_atTop_iff_nat 1).mpr t).sub t
    simp only [Finset.sum_range_succ, add_sub_cancel_left, sub_zero] at s
    refine s.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp [term, show n ≠ 0 by omega]
  have g0 (x : ℝ) : Tendsto (fun k => g k x) atTop (𝓝 0) := by
    have t := (((A0 x).comp hφ.tendsto_atTop).norm.pow 2).div_const (δ ^ 2)
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div] at t
    exact squeeze_zero (fun k => by positivity) (fun k => div_le_div_of_nonneg_left (by positivity)
      (by positivity) (pow_le_pow_left₀ hδ.le (hp k).1 2)) t
  have lim : Tendsto (fun k => ∫ x in (0:ℝ)..1, g k x) atTop (𝓝 (∫ x in (0:ℝ)..1, (0:ℝ))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
      (Eventually.of_forall fun k => ?_) (Eventually.of_forall fun k => Eventually.of_forall
      fun x _ => g1 k x) intervalIntegrable_const (Eventually.of_forall fun x _ => g0 x)
    exact (((A_cont c (φ k)).norm.pow 2).div_const _).aestronglyMeasurable
  have low (k : ℕ) : (1:ℝ) / 2 ≤ ∫ x in (0:ℝ)..1, g k x := by
    simp only [g]
    rw [intervalIntegral.integral_div, meanSquare c (hp k).2,
      le_div_iff₀ (pow_pos (hδ.trans_le (hp k).1) 2), rho]
    nlinarith [sq_nonneg (‖c (φ k)‖ - ‖c (-(φ k))‖)]
  have := ge_of_tendsto' lim low
  norm_num at this

/-- The terms of the series that is integrated twice. -/
def B (c : ℤ → ℂ) (k : ℕ) (x : ℝ) : ℂ := A c (k+1) x / (4 * π ^ 2 * (k+1 : ℕ) ^ 2)

/-- Step 2. The function `F(x) = c₀x²/2 - Σ A_n(x)/(4π²n²)`. -/
def Fun (c : ℤ → ℂ) (x : ℝ) : ℂ := c 0 * x ^ 2 / 2 - ∑' k, B c k x

lemma bounds : Summable fun k : ℕ => 1 / ((k+1 : ℕ) : ℝ) ^ 2 :=
  (summable_nat_add_iff (f := fun k : ℕ => 1 / (k : ℝ) ^ 2) 1).mpr
    (Real.summable_one_div_nat_pow.mpr (by norm_num))

lemma B_le {K : ℝ} (hK : ∀ n, rho c n ≤ K) (k : ℕ) (x : ℝ) :
    ‖B c k x‖ ≤ K * (1 / ((k+1 : ℕ) : ℝ) ^ 2) := by
  have e : ‖(4 * π ^ 2 * (k+1 : ℕ) ^ 2 : ℂ)‖ = 4 * π ^ 2 * ((k+1 : ℕ) : ℝ) ^ 2 := by
    rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real, Complex.norm_natCast,
      Complex.norm_ofNat, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  have K0 : 0 ≤ K := (norm_nonneg _).trans ((A_le c 0 0).trans (hK 0))
  rw [B, norm_div, e, ← div_eq_mul_one_div]
  refine div_le_div₀ K0 ((A_le c _ x).trans (hK _)) (by positivity) ?_
  have := Real.pi_gt_three
  have : 0 ≤ ((k+1 : ℕ) : ℝ) ^ 2 := by positivity
  nlinarith [mul_nonneg this (show 0 ≤ 4 * π ^ 2 - 1 by nlinarith)]

lemma B_sum {K : ℝ} (hK : ∀ n, rho c n ≤ K) (x : ℝ) : Summable fun k => B c k x :=
  Summable.of_norm_bounded (bounds.mul_left K) fun k => B_le hK k x

lemma T_cont {K : ℝ} (hK : ∀ n, rho c n ≤ K) : Continuous fun x => ∑' k, B c k x :=
  continuous_tsum (fun _ => (A_cont c _).div_const _) (bounds.mul_left K) (B_le hK)

/-- Step 3. The second difference of a wave. -/
lemma wave_second (n : ℤ) (x h : ℝ) : wave n (x+h) + wave n (x-h) - 2 * wave n x =
    -4 * (Real.sin (π * (n * h)) : ℂ) ^ 2 * wave n x := by
  have hs : (Real.sin (π * (n * h))) ^ 2 = 1 / 2 - Real.cos (2 * π * n * h) / 2 := by
    rw [Real.sin_sq_eq_half_sub]; congr 3; ring
  have h1 : wave n (x+h) = wave n x * wave n h := by
    have := Shared.wave_sub n x (-h)
    rwa [sub_neg_eq_add, Shared.wave_neg, neg_neg] at this
  rw [h1, Shared.wave_sub, ← Complex.ofReal_pow, hs, Shared.wave_trig n h, Shared.wave_trig (-n) h]
  rw [show 2 * π * ((-n : ℤ) : ℝ) * h = -(2 * π * n * h) by push_cast; ring, Real.cos_neg, Real.sin_neg]
  push_cast; ring

lemma B_second (k : ℕ) (x : ℝ) {h : ℝ} (hh : h ≠ 0) :
    -(B c k (x+h) + B c k (x-h) - 2 * B c k x) / (h : ℂ) ^ 2 =
      A c (k+1) x * u ((k+1 : ℕ) * h) := by
  have hn : ((k+1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hnC : ((k+1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hn
  have hhC : (h : ℂ) ≠ 0 := by exact_mod_cast hh
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have w1 := wave_second ((k+1 : ℕ) : ℤ) x h
  have w2 := wave_second (-((k+1 : ℕ) : ℤ)) x h
  have s2 : (Real.sin (π * (((-((k+1 : ℕ) : ℤ) : ℤ) : ℝ) * h)) : ℂ) ^ 2 =
      (Real.sin (π * ((k+1 : ℕ) * h)) : ℂ) ^ 2 := by
    rw [show π * (((-((k+1 : ℕ) : ℤ) : ℤ) : ℝ) * h) = -(π * ((k+1 : ℕ) * h)) by push_cast; ring,
      Real.sin_neg]
    push_cast; ring
  rw [s2] at w2
  rw [Int.cast_natCast] at w1
  have key : A c (k+1) (x+h) + A c (k+1) (x-h) - 2 * A c (k+1) x =
      -4 * (Real.sin (π * ((k+1 : ℕ) * h)) : ℂ) ^ 2 * A c (k+1) x := by
    simp only [A]
    linear_combination c ((k+1 : ℕ) : ℤ) * w1 + c (-((k+1 : ℕ) : ℤ)) * w2
  have e : B c k (x+h) + B c k (x-h) - 2 * B c k x =
      (A c (k+1) (x+h) + A c (k+1) (x-h) - 2 * A c (k+1) x) / (4 * π ^ 2 * (k+1 : ℕ) ^ 2) := by
    simp only [B]; ring
  rw [e, key, u, ite_eq_right (mul_ne_zero hn hh)]
  rw [Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_mul π, Complex.ofReal_mul _ h,
    Complex.ofReal_natCast]
  field_simp

/-- Step 3. The quotient of second differences is Riemann's sum. -/
lemma quotient {K : ℝ} (hK : ∀ n, rho c n ≤ K) (x : ℝ) {h : ℝ} (hh : h ≠ 0) :
    Tendsto (fun N => ∑ n ∈ Finset.range N, term c x n * u (n * h)) atTop
      (𝓝 ((Fun c (x+h) + Fun c (x-h) - 2 * Fun c x) / (h : ℂ) ^ 2)) := by
  have hhC : (h : ℂ) ≠ 0 := by exact_mod_cast hh
  have s := (((B_sum hK (x+h)).hasSum.add (B_sum hK (x-h)).hasSum).sub
    ((B_sum hK x).hasSum.mul_left 2)).neg.div_const ((h : ℂ) ^ 2)
  simp only [B_second _ x hh] at s
  rw [← tendsto_add_atTop_iff_nat 1]
  have t := s.tendsto_sum_nat.add_const (c 0)
  have e : (Fun c (x+h) + Fun c (x-h) - 2 * Fun c x) / (h : ℂ) ^ 2 =
      -(∑' k, B c k (x+h) + ∑' k, B c k (x-h) - 2 * ∑' k, B c k x) / (h : ℂ) ^ 2 + c 0 := by
    simp only [Fun]; push_cast; field_simp; ring
  rw [e]
  refine t.congr fun N => ?_
  rw [Finset.sum_range_succ']
  simp [term]

/-- Step 3. The second differences of `F` are small of higher order. -/
lemma second {K : ℝ} (hK : ∀ n, rho c n ≤ K)
    (h : ∀ x, Tendsto (fun N => P c N x) atTop (𝓝 0)) (x : ℝ) :
    Tendsto (fun h : ℝ => (Fun c (x+h) + Fun c (x-h) - 2 * Fun c x) / (h : ℂ) ^ 2)
      (𝓝[≠] 0) (𝓝 0) := by
  obtain ⟨G, g1, g2⟩ := SecondDifferences.riemann (term c x) 0 (term_zero h x)
  have right : Tendsto (fun h : ℝ => (Fun c (x+h) + Fun c (x-h) - 2 * Fun c x) / (h : ℂ) ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
    refine g2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact tendsto_nhds_unique (g1 t ht) (quotient hK x (ne_of_gt ht))
  rw [← nhdsLT_sup_nhdsGT, tendsto_sup]
  refine ⟨?_, right⟩
  have n : Tendsto (fun t : ℝ => -t) (𝓝[<] 0) (𝓝[>] 0) := by
    simpa using tendsto_neg_nhdsLT (a := (0:ℝ))
  refine (right.comp n).congr fun t => ?_
  simp only [Function.comp, sub_neg_eq_add, ← sub_eq_add_neg, Complex.ofReal_neg, neg_sq]
  rw [add_comm (Fun c (x-t))]

/-- A number whose multiples by all natural numbers are bounded is zero. -/
lemma zero_of_bounded {z : ℂ} {R : ℝ} (h : ∀ n : ℕ, ‖z‖ * n ≤ R) : z = 0 := by
  by_contra hz
  have hp := norm_pos_iff.mpr hz
  obtain ⟨n, hn⟩ := exists_nat_gt (R / ‖z‖)
  rw [div_lt_iff₀ hp] at hn
  linarith [h n]

/-- Step 4. Integrate the uniformly convergent series term by term. -/
lemma integrate {K : ℝ} (hK : ∀ n, rho c n ≤ K) {n : ℤ} (hn : n ≠ 0) :
    (∫ x in (0:ℝ)..1, (∑' k, B c k x) * wave (-n) x) = c n / (4 * π ^ 2 * n ^ 2) := by
  have s := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume) (a := 0) (b := 1)
    (F := fun k x => B c k x * wave (-n) x) (f := fun x => (∑' k, B c k x) * wave (-n) x)
    (fun k _ => K * (1 / ((k+1 : ℕ) : ℝ) ^ 2))
    (fun _ => (((A_cont c _).div_const _).mul (Shared.wave_cont _)).aestronglyMeasurable)
    (fun k => Eventually.of_forall fun x _ => by
      rw [norm_mul, Shared.wave_norm, mul_one]; exact B_le hK k x)
    (Eventually.of_forall fun x _ => bounds.mul_left K) intervalIntegrable_const
    (Eventually.of_forall fun x _ => (B_sum hK x).hasSum.mul_right _)
  have value (k : ℕ) : (∫ x in (0:ℝ)..1, B c k x * wave (-n) x) =
      ((c (k+1 : ℕ) * if ((k+1 : ℕ) : ℤ) = n then 1 else 0) +
        c (-(k+1 : ℕ)) * if -((k+1 : ℕ) : ℤ) = n then 1 else 0) / (4 * π ^ 2 * (k+1 : ℕ) ^ 2) := by
    have e (x : ℝ) : B c k x * wave (-n) x = (c (k+1 : ℕ) * wave ((k+1 : ℕ) + -n) x +
        c (-(k+1 : ℕ)) * wave (-(k+1 : ℕ) + -n) x) / (4 * π ^ 2 * (k+1 : ℕ) ^ 2) := by
      simp only [B, A, ← Shared.wave_mul]; ring
    simp only [e]
    rw [intervalIntegral.integral_div, intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      Shared.wave_mean, Shared.wave_mean]
    simp only [← sub_eq_add_neg, sub_eq_zero]
  simp only [value] at s
  obtain ⟨m, hm⟩ : ∃ m : ℕ, n.natAbs = m + 1 := ⟨n.natAbs - 1, by omega⟩
  refine s.unique ?_
  have one := hasSum_single (f := fun k : ℕ => ((c (k+1 : ℕ) * if ((k+1 : ℕ) : ℤ) = n then 1 else 0) +
        c (-(k+1 : ℕ)) * if -((k+1 : ℕ) : ℤ) = n then 1 else 0) / (4 * π ^ 2 * (k+1 : ℕ) ^ 2)) m
    fun k hk => by
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]; simp
  convert one using 1
  rcases Int.natAbs_eq n with h | h
  · rw [hm] at h
    rw [ite_eq_left h.symm, ite_eq_right (by omega), ← h]
    simp only [mul_one, mul_zero, add_zero]
    rw [h]; push_cast; rfl
  · rw [hm] at h
    rw [ite_eq_right (by omega), ite_eq_left h.symm, ← h]
    simp only [mul_one, mul_zero, zero_add]
    rw [h]; push_cast; rw [neg_sq]

/-- ana.fourier-pointwise.uniqueness.proof, steps 1–4: all coefficients are zero. -/
theorem zero (h : ∀ x, Tendsto (fun N => P c N x) atTop (𝓝 0)) (n : ℤ) : c n = 0 := by
  obtain ⟨K, hK⟩ : ∃ K, ∀ n, rho c n ≤ K := by
    obtain ⟨K, hK⟩ := (rho_zero h).bddAbove_range
    exact ⟨K, fun n => hK ⟨n, rfl⟩⟩
  have cont := T_cont hK
  have Fc : Continuous (Fun c) := by unfold Fun; fun_prop
  obtain ⟨a, b, line⟩ := SecondDifferences.schwarz (Fun c) Fc (second hK h)
  have eq (x : ℝ) : ∑' k, B c k x = c 0 * x ^ 2 / 2 - a * x - b := by
    have := line x
    simp only [Fun] at this
    linear_combination -this
  have per : Function.Periodic (fun x => ∑' k, B c k x) 1 := fun x => by
    simp only [B, A, Shared.wave_per _ x]
  obtain ⟨R, hR⟩ := (per.isBounded_of_continuous one_ne_zero cont).exists_norm_le
  have hR (x : ℝ) : ‖c 0 * x ^ 2 / 2 - a * x - b‖ ≤ R := by
    rw [← eq]; exact hR _ ⟨x, rfl⟩
  have c0 : c 0 = 0 := by
    refine zero_of_bounded (R := 2 * R + 2 * ‖b‖) fun n => ?_
    have h1 := norm_add_le (c 0 * (n:ℝ) ^ 2 / 2 - a * (n:ℝ) - b) (c 0 * (-n:ℝ) ^ 2 / 2 - a * (-n:ℝ) - b)
    have h2 := hR n
    have h3 := hR (-n)
    push_cast at h1 h2 h3
    have h4 := norm_add_le (c 0 * n ^ 2 - 2 * b) (2 * b)
    rw [show c 0 * (n:ℂ) ^ 2 / 2 - a * n - b + (c 0 * (-n:ℂ) ^ 2 / 2 - a * (-n) - b) =
      c 0 * n ^ 2 - 2 * b by ring] at h1
    rw [sub_add_cancel, norm_mul, norm_pow, Complex.norm_natCast, norm_mul, Complex.norm_ofNat] at h4
    have h5 : (n:ℝ) ≤ (n:ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero n
    nlinarith [mul_le_mul_of_nonneg_left h5 (norm_nonneg (c 0))]
  have a0 : a = 0 := by
    refine zero_of_bounded (R := R + ‖b‖) fun n => ?_
    have h2 := hR n
    rw [c0] at h2
    have h4 := norm_sub_le (0 * ((n:ℝ):ℂ) ^ 2 / 2 - a * (n:ℝ) - b) (-b)
    rw [show (0 * ((n:ℝ):ℂ) ^ 2 / 2 - a * (n:ℝ) - b) - -b = -(a * n) by push_cast; ring, norm_neg,
      norm_neg, norm_mul, Complex.norm_natCast] at h4
    linarith
  by_cases hn : n = 0
  · rw [hn, c0]
  have i := integrate hK hn
  simp only [eq, c0, a0, zero_mul, zero_div, sub_zero, zero_sub] at i
  rw [intervalIntegral.integral_const_mul, Shared.wave_mean, ite_eq_right (neg_ne_zero.mpr hn),
    mul_zero] at i
  have d : (4 * π ^ 2 * n ^ 2 : ℂ) ≠ 0 := by
    have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    positivity
  exact (div_eq_zero_iff.mp i.symm).resolve_right d

/-- ana.fourier-pointwise.uniqueness.proof. Cantor's uniqueness theorem for arbitrary complex
coefficients, and its consequence for two series with the same sum at every point. -/
theorem uniqueness :
    (∀ c : ℤ → ℂ, (∀ x : ℝ, Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc (-(N : ℤ)) N, c n * wave n x)
      atTop (𝓝 0)) → ∀ n, c n = 0) ∧
    (∀ (c d : ℤ → ℂ) (s : ℝ → ℂ),
      (∀ x : ℝ, Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc (-(N : ℤ)) N, c n * wave n x) atTop (𝓝 (s x))) →
      (∀ x : ℝ, Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc (-(N : ℤ)) N, d n * wave n x) atTop (𝓝 (s x))) →
      ∀ n, c n = d n) := by
  refine ⟨fun c h => zero h, fun c d s h h' n => ?_⟩
  refine sub_eq_zero.mp (zero (c := fun n => c n - d n) (fun x => ?_) n)
  have := (h x).sub (h' x)
  simpa only [P, sub_mul, Finset.sum_sub_distrib, sub_self] using this

end Arche.Lessons.FourierPointwise.Uniqueness
