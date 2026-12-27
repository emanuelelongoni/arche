import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaSpreadShockTwoFilms1.Recovery
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal
noncomputable section

private def weight (a : ℝ) (f : ℝ → ℝ) (y : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (exp (-y^2/(4*a)) * f y)

private def weighted (a : ℝ) (f : ℝ → ℝ) := volume.withDensity (weight a f)

private lemma weight_cont (a : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (weight a f) := by
  unfold weight
  exact ENNReal.continuous_ofReal.comp (show Continuous (fun y => exp (-y^2/(4*a)) * f y) by fun_prop)

private lemma transform {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ} (hf : Continuous f)
    (pf : ∀ y, 0 < f y) (s : ℝ) :
    mgf id (weighted a f) s =
      exp (a*s^2) * ∫ y : ℝ, exp (-(2*a*s-y)^2/(4*a)) * f y := by
  unfold mgf weighted
  rw [integral_withDensity_eq_integral_toReal_smul (weight_cont a hf).measurable
    (by simp [weight]), ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [weight, ENNReal.toReal_ofReal (mul_pos (exp_pos _) (pf y)).le, smul_eq_mul, id]
  rw [mul_right_comm, ← exp_add, ← mul_assoc, ← exp_add]
  congr 2
  field_simp
  ring

private lemma finite_of_pos {μ : Measure ℝ} (h : 0 < mgf id μ 0) :
    IsFiniteMeasure μ ∧ μ ≠ 0 := by
  simp [mgf,measureReal_def] at h
  exact ⟨⟨(ENNReal.toReal_pos_iff.mp h).2⟩, by intro he; simp [he] at h⟩

theorem smooth {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ} (hf : Continuous f)
    (pf : ∀ y, 0 < f y)
    (pos : ∀ x : ℝ, 0 < ∫ y : ℝ, Real.exp (-(x-y)^2/(4*a)) * f y) :
    Differentiable ℝ (fun x : ℝ => ∫ y : ℝ, Real.exp (-(x-y)^2/(4*a)) * f y) := by
  have h (s : ℝ) : 0 < mgf id (weighted a f) s := by
    rw [transform ha hf pf]
    exact mul_pos (exp_pos _) (pos _)
  have hu : integrableExpSet id (weighted a f) = univ :=
    eq_univ_of_forall fun s => Integrable.of_integral_ne_zero (h s).ne'
  have hd : Differentiable ℝ (mgf id (weighted a f)) := fun _ => differentiableAt_mgf (by simp [hu])
  have eq : (fun x : ℝ => ∫ y : ℝ, Real.exp (-(x-y)^2/(4*a)) * f y) =
      fun x : ℝ => mgf id (weighted a f) (x/(2*a)) / exp (a*(x/(2*a))^2) := by
    funext x
    rw [transform ha hf pf, mul_div_cancel₀ _ (show 2*a ≠ 0 by positivity),
      mul_div_cancel_left₀ _ (exp_pos _).ne']
  rw [eq]
  exact (hd.comp (show Differentiable ℝ (fun x : ℝ => x/(2*a)) by fun_prop)).div
    (show Differentiable ℝ (fun x : ℝ => exp (a*(x/(2*a))^2)) by fun_prop)
    (fun _ => (exp_pos _).ne')

theorem injective {a : ℝ} (ha : 0 < a) {f g : ℝ → ℝ} (hf : Continuous f)
    (hg : Continuous g) (pf : ∀ y, 0 < f y) (pg : ∀ y, 0 < g y)
    (pos : ∀ x : ℝ, 0 < ∫ y : ℝ, Real.exp (-(x-y)^2/(4*a)) * f y)
    (eq : ∀ x : ℝ, (∫ y : ℝ, Real.exp (-(x-y)^2/(4*a)) * f y) =
      ∫ y : ℝ, Real.exp (-(x-y)^2/(4*a)) * g y) : f = g := by
  have h (s : ℝ) : 0 < mgf id (weighted a f) s := by
    rw [transform ha hf pf]
    exact mul_pos (exp_pos _) (pos _)
  have he : mgf id (weighted a f) = mgf id (weighted a g) := by
    funext s
    rw [transform ha hf pf,transform ha hg pg,eq]
  obtain ⟨hfμ,hf0⟩ := finite_of_pos (h 0)
  obtain ⟨hgμ,hg0⟩ := finite_of_pos (μ := weighted a g) (by rw [← he]; exact h 0)
  have hu : integrableExpSet id (weighted a f) = univ :=
    eq_univ_of_forall fun s => Integrable.of_integral_ne_zero (h s).ne'
  have hc := eqOn_complexMGF_of_mgf' he (iff_of_false hf0 hg0)
  have heq := Measure.ext_of_complexMGF_id_eq (funext fun z => hc (show z ∈ _ by simp [hu]))
  have hw := (withDensity_eq_iff_of_sigmaFinite (μ := volume)
    (weight_cont a hf).aemeasurable (weight_cont a hg).aemeasurable).mp heq
  have hwe := ((weight_cont a hf).ae_eq_iff_eq volume (weight_cont a hg)).mp hw
  funext y
  have hy := congrArg ENNReal.toReal (congrFun hwe y)
  simp only [weight, ENNReal.toReal_ofReal (mul_pos (exp_pos _) (pf y)).le,
    ENNReal.toReal_ofReal (mul_pos (exp_pos _) (pg y)).le] at hy
  exact mul_left_cancel₀ (exp_pos _).ne' hy

end
end Arche.Lessons.Astra.ClaimsDevAnaSpreadShockTwoFilms1.Recovery

