/-
Copyright (c) 2024 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll, David Loeffler, Terence Tao
-/
import Mathlib

namespace Arche.Lessons.AnalyticPrimes.LineOne
open Complex Filter
open scoped Topology

-- Taylor coefficient calculation adapted from Mathlib.NumberTheory.LSeries.Nonvanishing.
private lemma re_log_comb_nonneg' {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a < 1) {z : ℂ} (hz : ‖z‖ = 1) :
      0 ≤ 3 * (-log (1 - a)).re + 4 * (-log (1 - a * z)).re + (-log (1 - a * z ^ 2)).re := by
  have hac₀ : ‖(a : ℂ)‖ < 1 := by
    simp only [Complex.norm_of_nonneg ha₀, ha₁]
  have hac₁ : ‖a * z‖ < 1 := by rwa [norm_mul, hz, mul_one]
  have hac₂ : ‖a * z ^ 2‖ < 1 := by rwa [norm_mul, norm_pow, hz, one_pow, mul_one]
  rw [← ((hasSum_re <| hasSum_taylorSeries_neg_log hac₀).mul_left 3).add
    ((hasSum_re <| hasSum_taylorSeries_neg_log hac₁).mul_left 4) |>.add
    (hasSum_re <| hasSum_taylorSeries_neg_log hac₂) |>.tsum_eq]
  refine tsum_nonneg fun n ↦ ?_
  simp only [← ofReal_pow, div_natCast_re, ofReal_re, mul_pow, mul_re, ofReal_im, zero_mul,
    sub_zero]
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  · simp only [← mul_div_assoc, ← add_div]
    refine div_nonneg ?_ n.cast_nonneg
    rw [← pow_mul, pow_mul', sq, mul_re, ← sq, ← sq, ← sq_norm_sub_sq_re, norm_pow, hz]
    convert (show 0 ≤ 2 * a ^ n * ((z ^ n).re + 1) ^ 2 by positivity) using 1
    ring

private noncomputable def L (s : ℂ) (p : Nat.Primes) := (-log (1 - (p : ℂ) ^ (-s))).re

private lemma logs {s : ℂ} (hs : 1 < s.re) :
    HasSum (L s) (Real.log ‖riemannZeta s‖) := by
  have h : Summable fun p : Nat.Primes => (p : ℂ) ^ (-s) := by
    apply Summable.of_norm
    simp only [norm_natCast_cpow_of_re_ne_zero _ (show (-s).re ≠ 0 by
      rw [neg_re]; linarith)]
    exact Nat.Primes.summable_rpow.mpr (by rw [neg_re]; linarith)
  rw [← riemannZeta_eulerProduct_exp_log hs, norm_exp, Real.log_exp]
  exact hasSum_re h.clog_one_sub.neg.hasSum

private lemma factor {x : ℝ} (hx : 1 < x) (t : ℝ) (p : Nat.Primes) :
    0 ≤ 3 * L x p + 4 * L (x + I * t) p + L (x + 2 * I * t) p := by
  have hp : (1 : ℝ) < p := by exact_mod_cast p.property.one_lt
  have hn : (p : ℂ) ≠ 0 := by exact_mod_cast p.property.ne_zero
  have ha : (p : ℝ) ^ (-x) < 1 := by
    rw [Real.rpow_neg (by positivity), inv_lt_one_iff₀]
    exact .inr (Real.one_lt_rpow hp (by linarith))
  have hz : ‖(p : ℂ) ^ (-(I * t))‖ = 1 := by
    rw [← ofReal_natCast, norm_cpow_eq_rpow_re_of_pos (by linarith : (0 : ℝ) < p)]
    simp
  unfold L
  have h := re_log_comb_nonneg' (by positivity) ha hz
  rw [ofReal_cpow (by positivity), ofReal_natCast, ofReal_neg] at h
  rw [neg_add, cpow_add _ _ hn, neg_add, cpow_add _ _ hn,
    show -(2 * I * t) = (2 : ℕ) * -(I * t) by ring, cpow_nat_mul]
  exact h

private theorem productBound {x : ℝ} (hx : 1 < x) (t : ℝ) :
    1 ≤ ‖riemannZeta x ^ 3 * riemannZeta (x + I * t) ^ 4 *
      riemannZeta (x + 2 * I * t)‖ := by
  have a : 1 < (x : ℂ).re := hx
  have b : 1 < ((x : ℂ) + I * t).re := by simpa
  have c : 1 < ((x : ℂ) + 2 * I * t).re := by simpa
  have H := (((logs a).mul_left 3).add ((logs b).mul_left 4)).add (logs c)
  have nn := H.nonneg (factor hx t)
  have pos (s : ℂ) (hs : 1 < s.re) : 0 < ‖riemannZeta s‖ := by
    rw [← riemannZeta_eulerProduct_exp_log hs, norm_exp]; exact Real.exp_pos _
  have E := Real.exp_le_exp.mpr nn
  rw [Real.exp_zero, Real.exp_add, Real.exp_add,
    show (3 : ℝ) = ↑(3 : ℕ) by norm_num, Real.exp_natCast_mul,
    show (4 : ℝ) = ↑(4 : ℕ) by norm_num, Real.exp_natCast_mul,
    Real.exp_log (pos _ a), Real.exp_log (pos _ b), Real.exp_log (pos _ c)] at E
  simpa only [norm_mul, norm_pow] using E

/-- nt.analytic.line-one.proof. A simple pole cannot offset four vanishing factors. -/
theorem nonzero (t : ℝ) (ht : t ≠ 0) : riemannZeta (1 + I * t) ≠ 0 := by
  intro hz
  have h : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] 1) (𝓝[≠] 1) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa using (continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x (hx : 1 < x)
    exact show (x : ℂ) ≠ 1 by exact_mod_cast hx.ne'
  have k := tendsto_nhdsWithin_iff.mp h
  have A := riemannZeta_residue_one.comp h
  have d : Tendsto (fun x : ℝ => (x : ℂ) - 1) (𝓝[>] 1) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using k.1.sub_const 1, ?_⟩
    filter_upwards [k.2] with x hx using sub_ne_zero.mpr hx
  have B := (differentiableAt_riemannZeta (s := 1 + I * t)
    (by simpa using ht)).hasDerivAt.tendsto_slope_zero.comp d
  have C := (differentiableAt_riemannZeta (s := 1 + 2 * I * t)
    (by simp [ht])).continuousAt.tendsto.comp (k.1.add_const (2 * I * t))
  have E := (((A.pow 3).mul (B.pow 4)).mul C).mul (tendsto_nhdsWithin_iff.mp d).1
  rw [mul_zero] at E
  obtain ⟨x, hx, ex⟩ := ((eventually_mem_nhdsWithin).and
    (E.norm.eventually (gt_mem_nhds (show ‖(0 : ℂ)‖ < 1 by simp)))).exists
  change 1 < x at hx
  have hn : (x : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hx.ne')
  apply (not_lt.mpr (productBound hx t))
  simp only [Function.comp_apply, hz, sub_zero, smul_eq_mul,
    show 1 + I * t + (x - 1) = x + I * t by ring] at ex
  convert ex using 2
  field_simp

end Arche.Lessons.AnalyticPrimes.LineOne
