import Arche.Lessons.Astra.NtExplicit1.Nonreal

set_option autoImplicit false
noncomputable section
namespace Arche.Lessons.Astra.NtExplicit1.ZetaPV

open Set Filter Complex MeasureTheory ArithmeticFunction
open scoped Real Topology ComplexConjugate ArithmeticFunction.vonMangoldt
open Arche.Lessons.ExplicitFormula.Zeros

local notation "ζ" => riemannZeta

def D (y : ℝ) : ℂ := -(deriv riemannZeta y / riemannZeta y)
def primitive (y : ℝ) : ℝ := -Real.log ‖ζ y‖

lemma notzero {y : ℝ} (hy : 0 ≤ y) : ζ y ≠ 0 := by
  rcases hy.eq_or_lt with rfl|hp
  · rw [ofReal_zero,riemannZeta_zero]; norm_num
  rcases le_or_gt 1 y with h|h
  · exact riemannZeta_ne_zero_of_one_le_re h
  · exact fun hz => Nonreal.nonreal (ρ := y) ⟨hz,hp,h⟩ rfl

lemma real_zeta (y : ℝ) : ((ζ y).re : ℂ) = ζ y :=
  conj_eq_iff_re.mp (by rw [← riemannZeta_conj,conj_ofReal])

lemma differential {y : ℝ} (hy : 0 ≤ y) (hn : y ≠ 1) :
    HasDerivAt primitive (D y).re y ∧ ((D y).re : ℂ) = D y := by
  have d := (differentiableAt_riemannZeta (show (y : ℂ) ≠ 1 by exact_mod_cast hn)).hasDerivAt
  have nz : (ζ y).re ≠ 0 := by
    intro eq
    exact notzero hy ((real_zeta y).symm.trans (by rw [eq,ofReal_zero]))
  have h := (d.real_of_complex.log nz).neg
  have ep : primitive = fun u : ℝ => -Real.log (ζ u).re := by
    funext u
    rw [primitive,← Real.log_abs (ζ u).re,← Real.norm_eq_abs,← Complex.norm_real,real_zeta]
  have dh := d.real_of_complex.ofReal_comp
  simp_rw [real_zeta] at dh
  have de : ((deriv ζ y).re : ℂ) = deriv ζ y := dh.unique d.comp_ofReal
  have ed : ((-((deriv ζ y).re / (ζ y).re) : ℝ) : ℂ) = D y := by
    rw [ofReal_neg,ofReal_div,de,real_zeta,D]
  rw [ep,← ed,ofReal_re]
  exact ⟨h,rfl⟩

lemma continuous {y : ℝ} (hy : 0 ≤ y) (hn : y ≠ 1) : ContinuousAt D y := by
  have ha : AnalyticAt ℂ ζ (y : ℂ) := by
    apply DifferentiableOn.analyticAt (s := {z : ℂ | z ≠ 1})
    · exact fun z hz => (differentiableAt_riemannZeta hz).differentiableWithinAt
    · exact isOpen_ne.mem_nhds (show (y : ℂ) ≠ 1 by exact_mod_cast hn)
  exact ((ha.deriv.continuousAt.div ha.continuousAt (notzero hy)).neg).comp
    continuous_ofReal.continuousAt

lemma infinity : Tendsto primitive atTop (𝓝 0) := by
  have h : Tendsto (fun u : ℝ => ζ u) atTop (𝓝 1) := by
    have H := LSeries.tendsto_atTop (f := 1) (by rw [LSeries.abscissaOfAbsConv_one]; exact EReal.coe_lt_top 1)
    exact H.congr' (by filter_upwards [eventually_gt_atTop 1] with u hu using
      LSeries_one_eq_riemannZeta hu)
  unfold primitive; simpa using (h.norm.log (by simp)).neg

lemma positive {y : ℝ} (hy : 1 < y) : 0 ≤ (D y).re := by
  have hr : 1 < (y : ℂ).re := hy
  rw [D, ← neg_div,← LSeries_vonMangoldt_eq_deriv_riemannZeta_div hr]
  unfold LSeries
  rw [Complex.re_tsum (LSeriesSummable_vonMangoldt hr)]
  refine tsum_nonneg fun n => ?_
  by_cases hn : n = 0
  · simp [hn]
  rw [LSeries.term_of_ne_zero hn]
  change 0 ≤ ((ArithmeticFunction.vonMangoldt n : ℂ) / (n : ℂ) ^ (y : ℂ)).re
  rw [← ofReal_natCast,← ofReal_cpow (Nat.cast_nonneg _),← ofReal_div,ofReal_re]
  exact div_nonneg vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)


variable {ε : ℝ}

lemma left_integrable (he : 0 < ε) (he' : ε < 1) :
    IntervalIntegrable D volume 0 (1-ε) := by
  refine ContinuousOn.intervalIntegrable_of_Icc (by linarith) ?_
  intro y hy
  exact (continuous hy.1 (by linarith [hy.2])).continuousWithinAt

lemma right_integrable (he : 0 < ε) : IntegrableOn D (Ioi (1+ε)) := by
  have hi : IntegrableOn (fun y => (D y).re) (Ioi (1+ε)) :=
    integrableOn_Ioi_deriv_of_nonneg'
      (fun y hy => (differential (by linarith [mem_Ici.mp hy]) (by linarith [mem_Ici.mp hy])).1)
      (fun y hy => positive (by linarith [mem_Ioi.mp hy])) infinity
  apply hi.ofReal.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  exact (differential (by linarith [mem_Ioi.mp hy]) (by linarith [mem_Ioi.mp hy])).2

lemma derivative {y : ℝ} (hy : 0 ≤ y) (hn : y ≠ 1) :
    HasDerivAt (fun u => (primitive u : ℂ)) (D y) y := by
  obtain ⟨hd,h⟩ := differential hy hn
  simpa only [h] using hd.ofReal_comp

lemma left_value (he : 0 < ε) (he' : ε < 1) :
    (∫ y in (0:ℝ)..1-ε, D y) = (primitive (1-ε) : ℂ) - primitive 0 := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u => (primitive u : ℂ)) (fun y hy => ?_) (left_integrable he he')
  rw [uIcc_of_le (by linarith : 0 ≤ 1 - ε)] at hy
  exact derivative hy.1 (by linarith [hy.2])

lemma right_value (he : 0 < ε) :
    (∫ y in Ioi (1+ε), D y) = (0 : ℂ) - primitive (1+ε) := by
  refine integral_Ioi_of_hasDerivAt_of_tendsto' (f := fun u => (primitive u : ℂ)) (fun y hy => ?_) (right_integrable he) ?_
  · exact derivative (by linarith [mem_Ici.mp hy]) (by linarith [mem_Ici.mp hy])
  · simpa only [ofReal_zero] using infinity.ofReal

lemma at_zero : primitive 0 = Real.log 2 := by
  rw [primitive,ofReal_zero,riemannZeta_zero,norm_div,norm_neg,norm_one,norm_ofNat,
    one_div,Real.log_inv,neg_neg]

def regular (y : ℝ) : ℝ := -Real.log ‖riemannZeta₁ y‖

lemma split {y : ℝ} (hy : 0 ≤ y) (hn : y ≠ 1) : primitive y = regular y + Real.log (y-1) := by
  have ne : (y : ℂ) ≠ 1 := by exact_mod_cast hn
  have nz : riemannZeta₁ y ≠ 0 := by
    have a := notzero hy
    rw [riemannZeta_eq_inv_sub_mul ne] at a
    exact right_ne_zero_of_mul a
  rw [primitive,regular,riemannZeta_eq_inv_sub_mul ne,norm_mul,
    Real.log_mul (norm_ne_zero_iff.mpr (inv_ne_zero (sub_ne_zero.mpr ne)))
      (norm_ne_zero_iff.mpr nz),norm_inv,Real.log_inv,← ofReal_one,← ofReal_sub,
      norm_real,Real.norm_eq_abs,Real.log_abs]
  ring


/-- Removing the symmetric interval around the pole contributes identical
logarithms from each endpoint, with opposite signs. -/
theorem pv :
    Tendsto (fun ε : ℝ => (∫ y in (0:ℝ)..1-ε, D y) + ∫ y in Ioi (1+ε), D y)
      (𝓝[>] 0) (𝓝 (-(Real.log 2 : ℂ))) := by
  have hc : ContinuousAt regular 1 := by
    exact ((((differentiable_riemannZeta₁ _).continuousAt.comp
      continuous_ofReal.continuousAt).norm).log (by simp)).neg
  have lo : Tendsto (fun ε : ℝ => 1-ε) (𝓝[>] 0) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub
      (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0))
  have hi : Tendsto (fun ε : ℝ => 1+ε) (𝓝[>] 0) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).add
      (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0))
  have lim : Tendsto (fun ε : ℝ => (regular (1-ε) : ℂ) - regular (1+ε) - Real.log 2)
      (𝓝[>] 0) (𝓝 (-(Real.log 2 : ℂ))) := by
    simpa [Function.comp_def] using
      (((hc.tendsto.comp lo).ofReal.sub (hc.tendsto.comp hi).ofReal).sub_const (Real.log 2 : ℂ))
  apply lim.congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with ε he he'
  have a : 0 < ε := he
  have b : ε < 1 := he'
  rw [left_value a b,right_value a,at_zero,split (by linarith : 0 ≤ 1 - ε) (by linarith),
    split (by linarith : 0 ≤ 1 + ε) (by linarith),
    show (1:ℝ)-ε-1 = -ε by ring,Real.log_neg_eq_log,add_sub_cancel_left,ofReal_add,ofReal_add]
  ring

end Arche.Lessons.Astra.NtExplicit1.ZetaPV

