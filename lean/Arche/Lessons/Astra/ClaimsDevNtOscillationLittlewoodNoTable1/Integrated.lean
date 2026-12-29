import Arche.Lessons.ExplicitFormula.RiemannHypothesis

/-! Integrated error for the explicit formula. Keep the same height x⁴
throughout [2,x] so that even x=2 allows the truncated estimate. -/

namespace Arche.Lessons.Astra.ClaimsDevNtOscillationLittlewoodNoTable1.Integrated

open Arche.Lessons.ExplicitFormula
open Zeros Complex
open scoped Real

private lemma tail {t : ℝ} (ht : 2 ≤ t) :
    ‖((1/2 * Real.log (1 - 1 / t ^ 2) : ℝ) : ℂ)‖ ≤ 1 := by
  have a : 1 / t ^ 2 ≤ 1/2 := one_div_le_one_div_of_le two_pos (by nlinarith)
  have b : 0 ≤ 1 / t ^ 2 := by positivity
  have c := Real.log_nonpos (by linarith : 0 ≤ 1 - 1 / t ^ 2) (by linarith)
  have d := Real.one_sub_inv_le_log_of_pos (by linarith : 0 < 1 - 1 / t ^ 2)
  have e : (1 - 1 / t ^ 2)⁻¹ ≤ 2 := inv_le_of_inv_le₀ two_pos (by linarith)
  rw [norm_real, Real.norm_eq_abs, abs_le]
  constructor <;> linarith

private lemma trunc {t x : ℝ} (ht : 2 ≤ t) (htx : t ≤ x) :
    t * Real.log (t * x ^ 4) ^ 2 / x ^ 4 ≤ 25 := by
  have t0 : 0 < t := by linarith
  have x0 : 0 < x := by linarith
  have h4 : (2:ℝ) ^ 4 ≤ x ^ 4 := by gcongr; linarith
  have hn : 0 ≤ Real.log (t * x ^ 4) := Real.log_nonneg (by nlinarith)
  have hl : Real.log (t * x ^ 4) ≤ 5 * x := by
    rw [Real.log_mul t0.ne' (by positivity), Real.log_pow]
    norm_num
    linarith [Real.log_le_sub_one_of_pos x0, Real.log_le_sub_one_of_pos t0]
  rw [div_le_iff₀ (by positivity : 0 < x ^ 4)]
  calc
    _ ≤ x * (5*x)^2 := by gcongr
    _ = 25*x^3 := by ring
    _ ≤ 25*x^4 := by gcongr <;> linarith

private lemma point : ∃ C : ℝ, 0 < C ∧ ∀ t x : ℝ, 2 ≤ t → t ≤ x →
    ‖((Chebyshev.psi t - t : ℝ) : ℂ) +
      ∑ ρ ∈ box (x^4), (ord ρ : ℂ) * ((t : ℂ) ^ ρ / ρ)‖ ≤ C * √x := by
  obtain ⟨D, hD, hd⟩ := Formula.formula.1
  let M := ‖((Real.log (2 * π) : ℝ) : ℂ)‖
  have m0 : 0 ≤ M := norm_nonneg _
  refine ⟨3 + 27 * D + M, by positivity, fun t x ht htx => ?_⟩
  have hx := ht.trans htx
  have hs := PartialSums.sqrtBig hx
  have x0 : 0 < x := by linarith
  have ht0 : 0 < t := by linarith
  have hl : Real.log t ≤ 2 * √x := by
    have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr x0)
    rw [Real.log_sqrt x0.le] at h
    linarith [Real.log_le_log ht0 htx]
  have h4 : (2:ℝ) ^ 4 ≤ x ^ 4 := by gcongr
  have he := hd t (x^4) ht (by linarith)
  have hm : Real.log t * min 1 (t / (x ^ 4 * FormulaSum.gap t)) ≤ Real.log t :=
    mul_le_of_le_one_right (Real.log_nonneg (by linarith)) (min_le_left _ _)
  have hf : ‖(FormulaSum.psi0 t : ℂ) - Formula.side t (x^4)‖ ≤ D * (27 * √x) :=
    he.trans (mul_le_mul_of_nonneg_left (by linarith [trunc ht htx]) hD.le)
  have hp : ‖((Chebyshev.psi t - FormulaSum.psi0 t : ℝ) : ℂ)‖ ≤ 2 * √x := by
    rw [norm_real, Real.norm_eq_abs]
    exact (Arche.Lessons.ExplicitFormula.RiemannHypothesis.psiZero ht).trans hl
  have e : ((Chebyshev.psi t - t : ℝ) : ℂ) +
      ∑ ρ ∈ box (x^4), (ord ρ : ℂ) * ((t : ℂ) ^ ρ / ρ) =
      ((Chebyshev.psi t - FormulaSum.psi0 t : ℝ) : ℂ) +
      ((FormulaSum.psi0 t : ℂ) - Formula.side t (x^4)) -
      ((Real.log (2 * π) : ℝ) : ℂ) - ((1/2 * Real.log (1 - 1 / t ^ 2) : ℝ) : ℂ) := by
    rw [Formula.side, ofReal_sub, ofReal_sub]
    ring
  rw [e]
  have hm' : ‖((Real.log (2 * π) : ℝ) : ℂ)‖ ≤ M * √x := le_mul_of_one_le_right m0 hs
  refine ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add hp hf)) hm')) (tail ht))).trans ?_
  linarith

theorem error : ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
    ‖((∫ t in (2:ℝ)..x, Chebyshev.psi t - t : ℝ) : ℂ) +
      (∫ t in (2:ℝ)..x, ∑ ρ ∈ box (x^4), (ord ρ : ℂ) * ((t : ℂ) ^ ρ / ρ))‖ ≤
      C * x * Real.sqrt x := by
  obtain ⟨C, hC, hc⟩ := point
  refine ⟨C, hC, fun x hx => ?_⟩
  have hi : IntervalIntegrable (fun t => Chebyshev.psi t - t) MeasureTheory.volume 2 x :=
    Chebyshev.psi_mono.intervalIntegrable.sub (continuous_id'.intervalIntegrable _ _)
  have hi' : IntervalIntegrable (fun t => ((Chebyshev.psi t - t : ℝ) : ℂ))
      MeasureTheory.volume 2 x := intervalIntegrable_iff.mpr hi.def'.ofReal
  have hj : IntervalIntegrable
      (fun t : ℝ => ∑ ρ ∈ box (x^4), (ord ρ : ℂ) * ((t : ℂ) ^ ρ / ρ))
      MeasureTheory.volume 2 x := by
    apply Continuous.intervalIntegrable
    exact continuous_finsetSum _ fun ρ hρ => continuous_const.mul
      ((Complex.continuous_ofReal_cpow_const (memBox.mp hρ).1.2.1).div_const _)
  rw [← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_add hi' hj]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C * √x) ?_).trans ?_
  · intro t ht
    rw [Set.uIoc_of_le hx] at ht
    exact hc t x ht.1.le ht.2
  · rw [abs_of_nonneg (sub_nonneg.mpr hx)]
    linarith [show 0 ≤ C * √x by positivity]

end Arche.Lessons.Astra.ClaimsDevNtOscillationLittlewoodNoTable1.Integrated
