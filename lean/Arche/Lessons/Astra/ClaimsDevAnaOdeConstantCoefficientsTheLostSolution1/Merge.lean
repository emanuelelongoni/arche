import Mathlib


namespace Arche.Lessons.Astra.ClaimsDevAnaOdeConstantCoefficientsTheLostSolution1.Merge

open Filter Topology Complex

noncomputable def q (l m : ℂ) (t : ℝ) :=
  (exp (m*t) - exp (l*t)) / (m-l)

noncomputable def factor (m : ℂ) (y : ℝ → ℂ) (t : ℝ) := deriv y t - m * y t

lemma velocity (m : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => exp (m*s)) (exp (m*t)*m) t := by
  simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul m).cexp

theorem certificate (l : ℂ) :
    (∀ t : ℝ, Tendsto (fun m => q l m t) (𝓝[≠] l) (𝓝 (t * exp (l*t)))) ∧
    ∀ m : ℂ, m ≠ l → ContDiff ℝ ⊤ (q l m) ∧ factor l (factor m (q l m)) = 0 := by
  constructor
  · intro t
    have d : HasDerivAt (fun m : ℂ => exp (m*t)) (t * exp (l*t)) l := by
      simpa [mul_comm] using ((hasDerivAt_id' l).mul_const (t:ℂ)).cexp
    have e : (fun m => q l m t) = slope (fun m : ℂ => exp (m*t)) l := by
      funext m; rw [slope_def_field]; rfl
    rw [e]; exact d.tendsto_slope
  intro m ne
  have smooth : ContDiff ℝ ⊤ (fun x : ℝ => (x:ℂ)) := ofRealCLM.contDiff
  refine ⟨by unfold q; fun_prop,?_⟩
  have inner : factor m (q l m) = fun t : ℝ => exp (l*t) := by
    funext t
    have d := ((velocity m t).sub (velocity l t)).div_const (m-l)
    unfold factor q
    simp only [Pi.sub_apply] at d
    rw [d.deriv]
    field_simp [sub_ne_zero.mpr ne]
    ring
  rw [inner]
  funext t
  rw [factor,(velocity l t).deriv]
  simp [mul_comm]

end Arche.Lessons.Astra.ClaimsDevAnaOdeConstantCoefficientsTheLostSolution1.Merge
