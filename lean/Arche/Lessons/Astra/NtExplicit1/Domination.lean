import Arche.Lessons.ExplicitFormula.RiemannHypothesis

set_option autoImplicit false
noncomputable section
namespace Arche.Lessons.Astra.NtExplicit1.Domination

open Complex MeasureTheory Set Filter
open scoped Real Topology Chebyshev
open Arche.Lessons.ExplicitFormula Zeros

variable {x y u T a : ℝ}

lemma psi_bound (hu : 2 ≤ u) : ‖(FormulaSum.psi0 u : ℂ)‖ ≤ (Real.log 4 + 5) * u := by
  rw [Complex.norm_real,Real.norm_eq_abs]
  have z := abs_le.mp (RiemannHypothesis.psiZero hu)
  have l := Real.log_le_sub_one_of_pos (show 0 < u by linarith)
  have p := Chebyshev.psi_le_const_mul_self (show 0 ≤ u by linarith)
  have q := Chebyshev.psi_nonneg u
  rw [abs_le]
  constructor <;> linarith

lemma log_bound (hu : 2 ≤ u) (ht : 10 ≤ T) (ha : 0 < a) (ha' : a ≤ 1) :
    Real.log (u*T) ^ 2 ≤ (u ^ a * T) / (a/2)^2 := by
  have up : 0 < u := by linarith
  have tp : 0 < T := by linarith
  calc
    _ ≤ ((u*T) ^ (a/2) / (a/2))^2 := by
      exact pow_le_pow_left₀ (Real.log_nonneg (by nlinarith))
        (Real.log_le_rpow_div (by positivity) (by positivity)) _
    _ = (u ^ a * T ^ a) / (a/2)^2 := by
      rw [div_pow,sq ((u*T)^(a/2)),← Real.rpow_add (by positivity),
        show a/2+a/2 = a by ring,Real.mul_rpow up.le tp.le]
    _ ≤ _ := by
      have e : T ^ a ≤ T := by
        simpa using Real.rpow_le_rpow_of_exponent_le (show 1 ≤ T by linarith) ha'
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left e (by positivity)) (by positivity)

lemma majorant (ha : 0 < a) (ha' : a ≤ 1) :
    ∃ B : ℝ, ∀ T ≥ 10, ∀ u ≥ 2, ‖Formula.side u T‖ ≤ B * (u * u^a) := by
  obtain ⟨C,hC,err⟩ := Formula.formula.1
  refine ⟨Real.log 4 + 5 + C * (1/(a/2)^2 + 1),fun T ht u hu => ?_⟩
  have up : 0 < u := by linarith
  have tp : 0 < T := by linarith
  have uu : u ≤ u * u^a := le_mul_of_one_le_right up.le
    (Real.one_le_rpow (by linarith) ha.le)
  have e : u * Real.log (u*T)^2 / T ≤ (1/(a/2)^2) * (u*u^a) := by
    refine (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (log_bound hu ht ha ha') up.le) tp.le).trans_eq ?_
    field_simp
  have m : Real.log u * min 1 (u / (T * FormulaSum.gap u)) ≤ u*u^a := by
    have := mul_le_mul_of_nonneg_left (min_le_left 1 (u / (T * FormulaSum.gap u)))
      (Real.log_nonneg (show 1 ≤ u by linarith))
    linarith [Real.log_le_sub_one_of_pos up]
  have b := (err u T hu ht).trans (mul_le_mul_of_nonneg_left (add_le_add e m) hC.le)
  have p := (psi_bound hu).trans (mul_le_mul_of_nonneg_left uu
    (show 0 ≤ Real.log 4 + 5 by positivity))
  have d := norm_sub_norm_le (Formula.side u T) (FormulaSum.psi0 u : ℂ)
  rw [norm_sub_rev] at d
  linarith

lemma pointwise (hu : 2 ≤ u) :
    Tendsto (Formula.side u) atTop (𝓝 (FormulaSum.psi0 u : ℂ)) := by
  let c : ℂ := u - Real.log (2 * π) - ((1/2 * Real.log (1-1/u^2) : ℝ) : ℂ)
  have v := (Formula.formula.2 u hu).const_sub c
  convert v using 2
  · unfold c Formula.side
    ring
  · unfold c; ring


/-- Dominated convergence for the weighted tail of the explicit formula.
The exponent a gives room both for the two logarithms and for integrability. -/
theorem weighted (hx : 2 ≤ x) (hy : 1 < y) :
    Tendsto (fun T => ∫ u in Set.Ioi x, Formula.side u T * (u : ℂ)^(-(y:ℂ)-1)) atTop
      (𝓝 (∫ u in Set.Ioi x, (FormulaSum.psi0 u : ℂ) * (u : ℂ)^(-(y:ℂ)-1))) := by
  let a := min ((y-1)/2) 1
  have ha : 0 < a := lt_min (by linarith) zero_lt_one
  have hlt : a - y < -1 := by linarith [show a ≤ (y-1)/2 from min_le_left _ _]
  obtain ⟨B,hB⟩ := majorant ha (min_le_right _ _)
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun u : ℝ => B * u ^ (a-y)) ?_ ?_ ?_ ?_
  · refine Eventually.of_forall fun T => ?_
    unfold Formula.side
    fun_prop
  · filter_upwards [eventually_ge_atTop (10:ℝ)] with T ht
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu' := hx.trans (mem_Ioi.mp hu).le
    have up : 0 < u := by linarith
    rw [norm_mul,norm_cpow_eq_rpow_re_of_pos up,sub_re,neg_re,ofReal_re,one_re]
    refine (mul_le_mul_of_nonneg_right (hB T ht u hu') (by positivity)).trans_eq ?_
    rw [mul_assoc, mul_assoc,← Real.rpow_add up,
      show a + (-y-1) = a-y-1 by ring,Real.rpow_sub up,Real.rpow_one]
    field_simp
  · exact (integrableOn_Ioi_rpow_of_lt hlt (by linarith : 0 < x)).const_mul _
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact (pointwise (hx.trans (mem_Ioi.mp hu).le)).mul_const _

end Arche.Lessons.Astra.NtExplicit1.Domination
