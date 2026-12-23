import Arche.Lessons.InequalitiesTwo.Hoelder

namespace Arche.Lessons.InequalitiesTwo.ReverseHoelder
open Real MeasureTheory

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : X → ℝ} {p q : ℝ}

/-- Step 1: the usual inequality for `F = (fg)^p`, `G = g^{-p}` and the exponents `1/p`, `1/(1-p)`. -/
lemma usual (h0 : 0 < p) (h1 : p < 1) (hq : q = p/(p-1)) (mf : Measurable f) (mg : Measurable g)
    (f0 : ∀ x, 0 ≤ f x) (g0 : ∀ x, 0 < g x) (hfg : Integrable (fun x => f x * g x) μ)
    (hg : Integrable (fun x => g x ^ q) μ) :
    Integrable (fun x => f x ^ p) μ ∧
    ∫ x, f x ^ p ∂μ ≤ (∫ x, f x * g x ∂μ)^p * (∫ x, g x ^ q ∂μ)^(1-p) := by
  have h2 : 0 < 1 - p := by linarith
  have FG (x) : (f x * g x)^p * g x ^ (-p) = f x ^ p := by
    rw [mul_rpow (f0 x) (g0 x).le, mul_assoc, ← rpow_add (g0 x), add_neg_cancel, rpow_zero, mul_one]
  have FP (x) : ((f x * g x)^p)^(1/p) = f x * g x := by
    rw [one_div, rpow_rpow_inv (mul_nonneg (f0 x) (g0 x).le) h0.ne']
  have GQ (x) : (g x ^ (-p))^(1/(1-p)) = g x ^ q := by
    rw [← rpow_mul (g0 x).le, hq]
    congr 1
    rw [mul_one_div, neg_div, ← div_neg, neg_sub]
  have e := Hoelder.hoelder (μ := μ) (p := 1/p) (q := 1/(1-p))
    (f := fun x => (f x * g x)^p) (g := fun x => g x ^ (-p))
    ((one_lt_div h0).mpr h1) ((one_lt_div h2).mpr (by linarith))
    (by rw [one_div_one_div, one_div_one_div]; ring)
    ((mf.mul mg).pow_const p).aemeasurable (mg.pow_const _).aemeasurable
    (.of_forall fun x => rpow_nonneg (mul_nonneg (f0 x) (g0 x).le) _)
    (.of_forall fun x => rpow_nonneg (g0 x).le _)
    (by simpa only [FP] using hfg) (by simpa only [GQ] using hg)
  simp only [FG, FP, GQ, one_div_one_div] at e
  exact ⟨e.1, e.2.1⟩

/-- ana.inequalities-two.reverse-hoelder.proof -/
theorem reverse_hoelder (h0 : 0 < p) (h1 : p < 1) (hq : q = p/(p-1))
    (mf : Measurable f) (mg : Measurable g)
    (f0 : ∀ x, 0 ≤ f x) (g0 : ∀ x, 0 < g x) (hfg : Integrable (fun x => f x * g x) μ)
    (hg : Integrable (fun x => g x ^ q) μ) (B : 0 < ∫ x, g x ^ q ∂μ) :
    Integrable (fun x => f x ^ p) μ ∧
    (∫ x, f x ^ p ∂μ)^(1/p) * (∫ x, g x ^ q ∂μ)^(1/q) ≤ ∫ x, f x * g x ∂μ := by
  obtain ⟨i, e⟩ := usual h0 h1 hq mf mg f0 g0 hfg hg
  refine ⟨i, ?_⟩
  have A : 0 ≤ ∫ x, f x * g x ∂μ := integral_nonneg fun x => mul_nonneg (f0 x) (g0 x).le
  have r := rpow_le_rpow (integral_nonneg fun x => rpow_nonneg (f0 x) p) e (one_div_pos.mpr h0).le
  rw [mul_rpow (rpow_nonneg A _) (rpow_nonneg B.le _), one_div, rpow_rpow_inv A h0.ne',
    ← rpow_mul B.le] at r
  have ex : (1-p) * p⁻¹ = -(1/q) := by
    have : p - 1 ≠ 0 := by linarith
    rw [hq]; field_simp; ring
  rw [ex, rpow_neg B.le] at r
  rw [one_div p]
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_right r (rpow_nonneg B.le (1/q))
    _ = _ := by rw [mul_assoc, inv_mul_cancel₀ (rpow_pos_of_pos B _).ne', mul_one]

/-- The exponents: `1/p + 1/q = 1` and `q < 0`. -/
theorem exponents (h0 : 0 < p) (h1 : p < 1) (hq : q = p/(p-1)) : 1/p + 1/q = 1 ∧ q < 0 := by
  have : p - 1 ≠ 0 := by linarith
  refine ⟨by rw [hq]; field_simp; ring, hq ▸ div_neg_of_pos_of_neg h0 (by linarith)⟩

/-- The case `p = 1/2` in the statement. -/
theorem half (mf : Measurable f) (mg : Measurable g)
    (f0 : ∀ x, 0 ≤ f x) (g0 : ∀ x, 0 < g x) (hfg : Integrable (fun x => f x * g x) μ)
    (hg : Integrable (fun x => 1 / g x) μ) (B : 0 < ∫ x, 1 / g x ∂μ) :
    (∫ x, √(f x) ∂μ)^2 ≤ (∫ x, f x * g x ∂μ) * ∫ x, 1 / g x ∂μ := by
  have e := reverse_hoelder (μ := μ) (p := 1/2) (q := -1) (by norm_num) (by norm_num) (by norm_num)
    mf mg f0 g0 hfg (by simpa [rpow_neg_one] using hg) (by simpa [rpow_neg_one] using B)
  simp only [rpow_neg_one, ← sqrt_eq_rpow, one_div_one_div, rpow_two] at e
  have e' := e.2
  simp only [one_div] at B ⊢
  rw [show (1:ℝ) / -1 = -1 by norm_num, rpow_neg_one, ← div_eq_mul_inv, div_le_iff₀ B] at e'
  exact e'

end Arche.Lessons.InequalitiesTwo.ReverseHoelder
