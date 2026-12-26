import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Tactic

/-! The escaping exponential in ana.integrate.false-parameter.witness. -/
noncomputable section
namespace Arche.Lessons.Astra.AnaIntegrateAnalysis2.Parameter
open Set Real Filter MeasureTheory
open scoped Topology ContDiff

def f (t x : ℝ) := t ^ 3 * exp (-(t ^ 2) * x)
def d (t x : ℝ) := (3 * t ^ 2 - 2 * t ^ 4 * x) * exp (-(t ^ 2) * x)
def F (t : ℝ) := ∫ x in Ici (0 : ℝ), f t x

private lemma derivative (t x : ℝ) : HasDerivAt (fun s => f s x) (d t x) t := by
  convert ((hasDerivAt_id' t).pow 3).mul
    ((((hasDerivAt_id' t).pow 2).neg.mul_const x).exp) using 1
  · rfl
  unfold d
  norm_num
  ring

private lemma values (t : ℝ) (ht : t ≠ 0) :
    F t = t ∧ (∫ x in Ici (0 : ℝ), d t x) = 1 := by
  have hp := sq_pos_of_ne_zero ht
  have h₀ : (∫ x : ℝ in Ioi 0, exp (-(t ^ 2) * x)) = 1 / t ^ 2 := by
    rw [integral_exp_mul_Ioi (neg_neg_of_pos hp)]
    simp
  have h₁ : (∫ x : ℝ in Ioi 0, x * exp (-(t ^ 2) * x)) = (1 / t ^ 2) ^ 2 := by
    have hg : Gamma 2 = 1 := by simp
    have h := integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (by norm_num) hp
    norm_num [hg, ← neg_mul] at h
    simpa only [one_div, inv_pow] using h
  have h₀' := Integrable.of_integral_ne_zero (h₀.trans_ne (by positivity))
  have h₁' := Integrable.of_integral_ne_zero (h₁.trans_ne (by positivity))
  have hd : d t = fun x => (3 * t ^ 2) * exp (-(t ^ 2) * x) -
      (2 * t ^ 4) * (x * exp (-(t ^ 2) * x)) := by
    ext x
    unfold d
    ring
  constructor
  · rw [F, integral_Ici_eq_integral_Ioi]
    unfold f
    rw [integral_const_mul, h₀]
    field_simp
  · rw [hd, integral_Ici_eq_integral_Ioi, integral_sub (h₀'.const_mul _) (h₁'.const_mul _),
      integral_const_mul, integral_const_mul, h₀, h₁]
    field_simp
    ring

private lemma onCurve (x : ℝ) (hx : 0 < x) :
    d (√x)⁻¹ x = 1 / (exp 1 * x) := by
  have h : (√x)⁻¹ ^ 2 = x⁻¹ := by rw [inv_pow, sq_sqrt hx.le]
  unfold d
  rw [show (√x)⁻¹ ^ 4 = ((√x)⁻¹ ^ 2) ^ 2 by ring, h, neg_mul, inv_mul_cancel₀ hx.ne', exp_neg]
  field_simp
  ring

private lemma noBound (U : Set ℝ) (hU : U ∈ 𝓝 (0 : ℝ)) (g : ℝ → ℝ)
    (hg : IntegrableOn g (Ici 0)) :
    ¬ ∀ᵐ x ∂volume.restrict (Ici 0), ∀ t ∈ U, |d t x| ≤ g x := by
  intro h
  have lim : Tendsto (fun x : ℝ => (√x)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_sqrt_atTop
  obtain ⟨a, ha⟩ := eventually_atTop.1 ((eventually_gt_atTop 0).and (lim.eventually hU))
  have sub : Ioi a ⊆ Ici (0 : ℝ) := fun x hx => (ha x hx.le).1.le
  have h' := ae_restrict_of_ae_restrict_of_subset sub h
  have bad : IntegrableOn (fun x : ℝ => x ^ (-1 : ℝ)) (Ioi a) := by
    apply Integrable.mono' ((hg.mono_set sub).const_mul (exp 1)) (by fun_prop)
    filter_upwards [h', ae_restrict_mem measurableSet_Ioi] with x hb hx
    obtain ⟨hpos, hu⟩ := ha x hx.le
    have b := hb _ hu
    rw [onCurve x hpos, abs_of_pos (by positivity)] at b
    rw [Real.norm_eq_abs, Real.rpow_neg_one, abs_of_pos (by positivity)]
    calc x⁻¹ = exp 1 * (1 / (exp 1 * x)) := by field_simp
         _ ≤ exp 1 * g x := by gcongr
  exact lt_irrefl _ (integrableAtFilter_rpow_atTop_iff.mp ⟨Ioi a, Ioi_mem_atTop _, bad⟩)

theorem witness :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => f p.1 p.2) ∧
    (∀ t x, HasDerivAt (fun s => f s x) (d t x) t) ∧
    (∀ t, IntegrableOn (f t) (Ici 0) ∧ F t = t ∧ HasDerivAt F 1 t) ∧
    (∀ x, d 0 x = 0) ∧
    (∀ t, IntegrableOn (d t) (Ici 0) ∧
      (∫ x in Ici (0 : ℝ), d t x) = if t = 0 then 0 else 1) ∧
    (∫ x in Ici (0 : ℝ), d 0 x) ≠ deriv F 0 ∧
    (∀ x : ℝ, 0 < x → d (√x)⁻¹ x = 1 / (exp 1 * x)) ∧
    (∀ U ∈ 𝓝 (0 : ℝ), ∀ g : ℝ → ℝ, IntegrableOn g (Ici 0) →
      ¬ ∀ᵐ x ∂volume.restrict (Ici 0), ∀ t ∈ U, |d t x| ≤ g x) := by
  have he : F = id := by
    ext t
    by_cases h : t = 0
    · simp [h, F, f]
    exact (values t h).1
  refine ⟨by unfold f; fun_prop, derivative, ?_, by simp [d], ?_, ?_, onCurve, noBound⟩
  · intro t
    refine ⟨?_, congrFun he t, he.symm ▸ hasDerivAt_id t⟩
    by_cases ht : t = 0
    · rw [ht, show f 0 = 0 by ext x; simp [f]]
      exact integrableOn_zero
    exact Integrable.of_integral_ne_zero ((values t ht).1.trans_ne ht)
  · intro t
    by_cases ht : t = 0
    · rw [ht, show d 0 = 0 by ext x; simp [d]]
      exact ⟨integrableOn_zero, by simp⟩
    have hi := (values t ht).2
    exact ⟨Integrable.of_integral_ne_zero (hi.trans_ne one_ne_zero), by simpa [ht] using hi⟩
  · simp [he, d]

end Arche.Lessons.Astra.AnaIntegrateAnalysis2.Parameter
