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
    have H := LSeries.tendsto_atTop (f := 1) (by rw [LSeries.abscissaOfAbsConv_one]; simp)
    exact H.congr' (by filter_upwards [eventually_gt_atTop 1] with u hu using
      LSeries_one_eq_riemannZeta hu)
  simpa [primitive] using (h.norm.log (by simp)).neg

lemma positive {y : ℝ} (hy : 1 < y) : 0 ≤ (D y).re := by
  have hr : 1 < (y : ℂ).re := hy
  rw [D, ← neg_div,← LSeries_vonMangoldt_eq_deriv_riemannZeta_div hr]
  unfold LSeries
  rw [Complex.re_tsum (LSeriesSummable_vonMangoldt hr)]
  refine tsum_nonneg fun n => ?_
  by_cases hn : n = 0
  · simp [hn]
  rw [LSeries.term_of_ne_zero hn]
  change 0 ≤ ((Λ n : ℂ) / (n : ℂ) ^ (y : ℂ)).re
  rw [← ofReal_natCast,← ofReal_cpow (Nat.cast_nonneg _),← ofReal_div,ofReal_re]
  exact div_nonneg vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)

