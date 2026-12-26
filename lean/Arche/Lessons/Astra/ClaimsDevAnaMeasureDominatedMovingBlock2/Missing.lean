import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaMeasureDominatedMovingBlock2.Missing
open Set MeasureTheory Real Filter Topology
noncomputable section

def f (t x : ℝ) := t ^ 3 * Real.exp (-(t ^ 2) * x)
def slope (t x : ℝ) := (3 * t ^ 2 - 2 * t ^ 4 * x) * Real.exp (-(t ^ 2) * x)

private lemma derivative (t x : ℝ) : HasDerivAt (fun u => f u x) (slope t x) t := by
  have h := hasDerivAt_id' t
  convert (h.pow 3).mul (((h.pow 2).neg.mul_const x).exp) using 1
  · rfl
  · simp [slope]
    ring

private lemma areas (t : ℝ) :
    IntegrableOn (f t) (Ici 0) ∧ IntegrableOn (slope t) (Ici 0) ∧
    (∫ x in Ici 0, f t x) = t ∧ (∫ x in Ici 0, slope t x) = if t = 0 then 0 else 1 := by
  rw [integrableOn_Ici_iff_integrableOn_Ioi, integrableOn_Ici_iff_integrableOn_Ioi,
    integral_Ici_eq_integral_Ioi, integral_Ici_eq_integral_Ioi]
  by_cases ht : t = 0
  · subst t
    have h₁ : f 0 = fun _ => 0 := by ext; simp [f]
    have h₂ : slope 0 = fun _ => 0 := by ext; simp [slope]
    simp [h₁, h₂]
  have hp := sq_pos_of_ne_zero ht
  have a := integrableOn_exp_mul_Ioi (neg_neg_of_pos hp) 0
  have b : IntegrableOn (fun x => x * Real.exp (-(t ^ 2) * x)) (Ioi 0) := by
    simpa using integrableOn_rpow_mul_exp_neg_mul_rpow (s := 1) (p := 1) (by norm_num)
      (by norm_num) hp
  have B : (∫ x in Ioi 0, x * Real.exp (-(t ^ 2) * x)) = (1 / (t ^ 2)) ^ 2 := by
    simpa [Real.Gamma_two, Real.rpow_two, show (2:ℝ) - 1 = 1 by norm_num, neg_mul] using
      Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (by norm_num) hp
  have split : slope t = fun x => 3 * t ^ 2 * Real.exp (-(t ^ 2) * x) -
      2 * t ^ 4 * (x * Real.exp (-(t ^ 2) * x)) := by
    ext x; unfold slope; ring
  simp only [split, ht, ↓reduceIte]
  have A := integral_exp_mul_Ioi (neg_neg_of_pos hp) 0
  refine ⟨a.const_mul _, (a.const_mul _).sub (b.const_mul _), ?_, ?_⟩
  · unfold f
    rw [integral_const_mul, A, mul_zero, Real.exp_zero]
    field_simp
  · rw [integral_sub (a.const_mul _) (b.const_mul _), integral_const_mul, integral_const_mul,
      A, B, mul_zero, Real.exp_zero]
    field_simp
    ring

private lemma test (x : ℝ) (hx : 0 < x) : slope (1 / √x) x = 1 / (Real.exp 1 * x) := by
  have h : (1 / √x) ^ 2 = 1 / x := by rw [div_pow, one_pow, Real.sq_sqrt hx.le]
  unfold slope
  rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, h, neg_mul, one_div_mul_cancel hx.ne',
    Real.exp_neg]
  field_simp
  ring

private lemma noRoof : ¬∃ g : ℝ → ℝ, IntegrableOn g (Ici 0) ∧
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ≥ 0, |slope t x| ≤ g x := by
  rintro ⟨g, hg, h⟩
  have lim : Tendsto (fun x : ℝ => 1 / √x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
  obtain ⟨a, ha⟩ := eventually_atTop.mp ((eventually_gt_atTop (0 : ℝ)).and (lim.eventually h))
  have hg' := hg.mono_set (show Ioi a ⊆ Ici 0 from fun x hx => (ha x (le_of_lt hx)).1.le)
  apply not_integrableOn_Ioi_inv (a := a)
  refine Integrable.mono' (hg'.const_mul (Real.exp 1)) (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  obtain ⟨hx0, H⟩ := ha x (le_of_lt hx)
  have he := H x hx0.le
  rw [test x hx0, abs_of_pos (by positivity)] at he
  rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
  have he' := mul_le_mul_of_nonneg_left he (Real.exp_pos 1).le
  convert he' using 1
  field_simp

/-- Only the common integrable bound is missing. -/
theorem certificate :
    ContDiff ℝ ⊤ (fun p : ℝ × ℝ => f p.1 p.2) ∧
    (∀ t x, HasDerivAt (fun u => f u x) (slope t x) t) ∧
    (∀ t, IntegrableOn (f t) (Ici 0) ∧ IntegrableOn (slope t) (Ici 0) ∧
      (∫ x in Ici 0, f t x) = t ∧ (∫ x in Ici 0, slope t x) = if t = 0 then 0 else 1) ∧
    HasDerivAt (fun t => ∫ x in Ici 0, f t x) 1 0 ∧
    (∫ x in Ici 0, slope 0 x) = 0 ∧
    (∀ x > 0, slope (1 / √x) x = 1 / (Real.exp 1 * x)) ∧
    (¬∃ g : ℝ → ℝ, IntegrableOn g (Ici 0) ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ≥ 0, |slope t x| ≤ g x) := by
  refine ⟨by unfold f; fun_prop, derivative, areas, ?_, by simp [slope], test, noRoof⟩
  have h : (fun t => ∫ x in Ici 0, f t x) = fun t => t := funext fun t => (areas t).2.2.1
  rw [h]
  exact hasDerivAt_id' 0

end
end Arche.Lessons.Astra.ClaimsDevAnaMeasureDominatedMovingBlock2.Missing
