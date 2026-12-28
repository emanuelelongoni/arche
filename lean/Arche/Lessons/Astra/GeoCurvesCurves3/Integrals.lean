import Arche.Lessons.Astra.GeoCurvesCurves3.Shared

/-! Evaluate x dy over the full parameter interval, retaining both terms of the double angle calculation for the astroid. -/

noncomputable section
namespace Arche.Lessons.Astra.GeoCurvesCurves3.Integrals

open Set Metric Filter Topology
open scoped unitInterval
open Real Function MeasureTheory Bornology Arche.Lessons.SecondProofs.Curves Shared
open scoped Classical
set_option maxHeartbeats 650000
set_option linter.unusedSectionVars false

lemma astroid :
    (∫ t in (0:ℝ)..2*π, cos t^3 * (3 * sin t^2 * cos t)) = 3*π/8 := by
  let f (t : ℝ) := sin t^2
  let g (t : ℝ) := sin t^2 * cos t
  have eq (t) : cos t^3 * (3 * sin t^2 * cos t) = 3/8 * (f (2*t) + g (2*t)) := by
    unfold f g
    rw [sin_two_mul,cos_two_mul]
    ring
  have a : Continuous (fun t => f (2*t)) := by unfold f; fun_prop
  have b : Continuous (fun t => g (2*t)) := by unfold g; fun_prop
  have z : sin (2*(2*π)) = 0 := by rw [sin_two_mul,sin_two_pi]; ring
  simp_rw [eq]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (a.intervalIntegrable _ _) (b.intervalIntegrable _ _),
    intervalIntegral.integral_comp_mul_left f two_ne_zero,
    intervalIntegral.integral_comp_mul_left g two_ne_zero,mul_zero]
  unfold f g
  rw [integral_sin_sq,integral_sin_sq_mul_cos,z,sin_zero]
  simp only [smul_eq_mul]
  ring

lemma oval (a b : ℝ) :
    (∫ t in (0:ℝ)..2*π, a * cos t * (b * cos t)) = π*a*b := by
  have e (t) : a * cos t * (b * cos t) = a*b * cos t ^ 2 := by ring
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul,integral_cos_sq,sin_two_pi,sin_zero]
  ring

lemma mkderiv {f g : ℝ → ℝ} {a b t : ℝ} (h : HasDerivAt f a t) (k : HasDerivAt g b t) :
    HasDerivAt (fun x => (⟨f x,g x⟩ : ℂ)) (⟨a,b⟩ : ℂ) t := by
  simp_rw [Complex.mk_eq_add_mul_I]
  exact h.ofReal_comp.add (k.ofReal_comp.mul_const _)

lemma smooth {f g : ℝ → ℝ} (h : ContDiff ℝ 1 f) (k : ContDiff ℝ 1 g) :
    ContDiff ℝ 1 (fun t => (⟨f t,g t⟩ : ℂ)) := by
  simp_rw [Complex.mk_eq_add_mul_I]
  exact (Complex.ofRealCLM.contDiff.comp h).add
    ((Complex.ofRealCLM.contDiff.comp k).mul contDiff_const)

lemma dstar (t : ℝ) :
    deriv starPath t = ⟨3*cos t^2 * -sin t,3*sin t^2 * cos t⟩ := by
  simpa only [Nat.cast_ofNat,Nat.reduceSub] using!
    (mkderiv ((hasDerivAt_cos t).pow 3) ((hasDerivAt_sin t).pow 3)).deriv

lemma dellipse (a b t : ℝ) :
    deriv (ellipse a b) t = ⟨a * -sin t,b*cos t⟩ :=
  (mkderiv ((hasDerivAt_cos t).const_mul a) ((hasDerivAt_sin t).const_mul b)).deriv

lemma tips (t : ℝ) : deriv starPath t = 0 ↔ cos t = 0 ∨ sin t = 0 := by
  rw [dstar,Complex.ext_iff]
  simp only [Complex.zero_re,Complex.zero_im,mul_eq_zero,neg_eq_zero,pow_eq_zero_iff (by decide : 2 ≠ 0)]
  constructor
  · intro h
    rcases h.1 with (g|g)|g
    · norm_num at g
    · exact .inl g
    · exact .inr g
  · rintro (a|a) <;> simp [a]

end Arche.Lessons.Astra.GeoCurvesCurves3.Integrals
