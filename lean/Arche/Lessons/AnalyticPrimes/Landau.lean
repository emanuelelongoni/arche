import Mathlib

namespace Arche.Lessons.AnalyticPrimes.Landau
open Complex LSeries Filter
open scoped ComplexOrder Topology

private lemma interchange {b : ℕ × ℕ → ℂ} {c : ℕ → ℂ}
    (hb : ∀ i, 0 ≤ b i) (rows : ∀ k, HasSum (fun n => b (k,n)) (c k))
    (hc : Summable c) : Summable b := by
  have H : Summable (fun i => (b i).re) := by
    refine (summable_prod_of_nonneg fun i => (Complex.nonneg_iff.mp (hb i)).1).2
      ⟨fun k => (hasSum_re (rows k)).summable, ?_⟩
    simp_rw [fun k => (hasSum_re (rows k)).tsum_eq]
    exact (hasSum_re hc.hasSum).summable
  convert (Complex.hasSum_ofReal.mpr H.hasSum).summable using 1
  funext i
  exact Complex.ext rfl (Complex.nonneg_iff.mp (hb i)).2.symm

variable {a : ℕ → ℂ} {F : ℂ → ℂ}

set_option maxHeartbeats 800000 in
private lemma realAxis (ha : 0 ≤ a)
    (hF : DifferentiableOn ℂ F {z | 0 < z.re})
    (h : ∀ z : ℂ, 1 < z.re → LSeriesHasSum a z (F z))
    (x : ℝ) (hx : 0 < x) (hx' : x < 2) : LSeriesSummable a x := by
  have disk : DifferentiableOn ℂ F (Metric.ball 2 2) := by
    apply hF.mono
    intro z hz
    have H := (abs_re_le_norm (z-2)).trans_lt (by simpa [dist_eq] using Metric.mem_ball.mp hz :
      ‖z-2‖ < 2)
    simp only [sub_re, re_ofNat, abs_lt] at H
    change 0 < z.re
    linarith
  have mem : (x : ℂ) ∈ Metric.ball 2 2 := by
    rw [Metric.mem_ball, dist_eq, ← ofReal_ofNat, ← ofReal_sub, norm_real, Real.norm_eq_abs,
      abs_lt]
    constructor <;> linarith
  have tay := hasSum_taylorSeries_on_ball disk mem
  have eq : Set.EqOn F (LSeries a) {z | 1 < z.re} :=
    fun z hz => (HasSum.tsum_eq (h z hz)).symm
  have ab : abscissaOfAbsConv a < ((2 : ℂ).re : EReal) :=
    (abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable (x := 1)
      fun y hy => HasSum.summable (h y hy)).trans_lt (by rw [EReal.coe_lt_coe_iff]; norm_num)
  let b := fun i : ℕ × ℕ => term a 2 i.2 *
    (((2 - (x : ℂ)) * log i.2) ^ i.1 / i.1.factorial)
  have pos : ∀ i, 0 ≤ b i := by
    intro i
    apply mul_nonneg
    · simpa using term_nonneg (ha i.2) 2
    apply div_nonneg
    · apply pow_nonneg
      apply mul_nonneg
      · exact sub_nonneg.mpr (by exact_mod_cast hx'.le)
      · simp [← natCast_log, Real.log_natCast_nonneg]
    · exact Nat.cast_nonneg _
  have total : Summable b := by
    refine interchange pos (c := fun k => (↑k.factorial : ℂ)⁻¹ •
      ((x : ℂ) - 2) ^ k • iteratedDeriv k F 2) ?_ tay.summable
    intro k
    rw [eq.iteratedDeriv_of_isOpen (isOpen_lt continuous_const continuous_re) k
      (show (2 : ℂ) ∈ {z : ℂ | 1 < z.re} by norm_num), LSeries_iteratedDeriv k ab]
    have hs : Summable (term (logMul^[k] a) 2) :=
      LSeriesSummable_of_abscissaOfAbsConv_lt_re (by rwa [abscissaOfAbsConv_logPowMul])
    simp only [smul_eq_mul]
    have row := (((hs.hasSum.mul_left ((-1 : ℂ)^k)).mul_left
      (((x : ℂ) - 2)^k)).mul_left (↑k.factorial)⁻¹)
    unfold LSeries
    apply row.congr_fun
    intro n
    have it : logMul^[k] a n = log n ^ k * a n := by
      clear row hs
      induction k with
      | zero => simp
      | succ k ih => rw [Function.iterate_succ_apply', logMul, ih, pow_succ]; ring
    simp only [b, term_def, it, show (2 : ℂ) - x = (-1) * (x - 2) by ring, mul_pow]
    split <;> ring
  have col (n : ℕ) : HasSum (fun k => b (k,n)) (term a x n) := by
    have H := (NormedSpace.expSeries_div_hasSum_exp (((2 : ℂ) - x) * log n)).mul_left
      (term a 2 n)
    rw [← exp_eq_exp_ℂ] at H
    convert H using 1
    by_cases hn : n = 0
    · simp [hn]
    have ne : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    simp only [term_def, ite_eq_right hn, cpow_def_of_ne_zero ne, div_eq_mul_inv, ← exp_neg,
      mul_assoc, ← exp_add]
    ring_nf
  exact (total.prod_symm.hasSum.prod_fiberwise col).summable

/-- nt.analytic.landau.proof. Taylor expansion at two followed by analytic uniqueness. -/
private theorem absolute (ha : 0 ≤ a)
    (hF : DifferentiableOn ℂ F {z | 0 < z.re})
    (h : ∀ z : ℂ, 1 < z.re → LSeriesHasSum a z (F z))
    (s : ℂ) (hs : 0 < s.re) : LSeriesHasSum a s (F s) := by
  have ab : abscissaOfAbsConv a ≤ ((0 : ℝ) : EReal) := by
    apply abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
    intro y hy
    by_cases hy' : y < 2
    · exact realAxis ha hF h y hy hy'
    exact HasSum.summable (h y (by simp; linarith))
  have lt (z : ℂ) (hz : 0 < z.re) : abscissaOfAbsConv a < (z.re : EReal) :=
    ab.trans_lt (by exact_mod_cast hz)
  have ana : AnalyticOnNhd ℂ (LSeries a) {z | 0 < z.re} :=
    (LSeries_analyticOnNhd a).mono fun z hz => lt z hz
  have near : F =ᶠ[𝓝 (2 : ℂ)] LSeries a := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
      (show (2 : ℂ) ∈ {z : ℂ | 1 < z.re} by norm_num)] with z hz
    exact (HasSum.tsum_eq (h z hz)).symm
  have eq := (hF.analyticOnNhd (isOpen_lt continuous_const continuous_re)
    ).eqOn_of_preconnected_of_eventuallyEq ana (convex_halfSpace_re_gt 0).isPreconnected
      (by norm_num : (2 : ℂ) ∈ {z : ℂ | 0 < z.re}) near
  rw [eq hs]
  exact Summable.hasSum (LSeriesSummable_of_abscissaOfAbsConv_lt_re (lt s hs))

/-- nt.analytic.landau.proof. Ordinary convergence on the initial half-plane
suffices, since on its real axis the terms are nonnegative. -/
theorem landau (ha : 0 ≤ a)
    (hF : DifferentiableOn ℂ F {z | 0 < z.re})
    (h : ∀ z : ℂ, 1 < z.re →
      Tendsto (fun N => ∑ n ∈ Finset.range N, term a z n) atTop (𝓝 (F z)))
    (s : ℂ) (hs : 0 < s.re) : LSeriesHasSum a s (F s) := by
  have realSum (x : ℝ) (hx : 1 < x) : LSeriesSummable a x := by
    have H := (continuous_re.tendsto _).comp (h x hx)
    have R : HasSum (fun n => (term a x n).re) (F x).re := by
      rw [hasSum_iff_tendsto_nat_of_nonneg (fun n =>
        (Complex.nonneg_iff.mp (term_nonneg (ha n) x)).1)]
      simpa only [Function.comp_def, re_sum] using H
    exact (Complex.hasSum_ofReal.mpr R).summable.congr fun n =>
      Complex.ext rfl (Complex.nonneg_iff.mp (term_nonneg (ha n) x)).2
  refine absolute ha hF ?_ s hs
  intro z hz
  have H : Summable (term a z) := (realSum z.re hz).of_re_le_re (by simp)
  have E := tendsto_nhds_unique H.hasSum.tendsto_sum_nat (h z hz)
  rw [← E]
  exact H.hasSum

end Arche.Lessons.AnalyticPrimes.Landau
