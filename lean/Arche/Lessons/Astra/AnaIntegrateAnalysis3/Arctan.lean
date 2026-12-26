import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

open Filter Topology Set
namespace Arche.Lessons.Astra.AnaIntegrateAnalysis3.Arctan

open MeasureTheory Real

noncomputable def f (t x : ℝ) := exp (-x) * (sin (t*x) / x)
noncomputable def g (t x : ℝ) := exp (-x) * cos (t*x)

lemma existsIntegral (t : ℝ) : IntegrableOn (f t) (Ioi 0) := by
  refine ((integrableOn_exp_neg_Ioi 0).mul_const |t|).mono' (by unfold f; fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have h : 0 < x := hx
  rw [f,Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _),abs_div,abs_of_pos h]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  apply (div_le_iff₀ h).mpr
  simpa [abs_mul,abs_of_pos h] using (abs_sin_le_abs (x := t*x))

lemma transform (t : ℝ) : (∫ x in Ioi (0 : ℝ), g t x) = 1/(1+t^2) := by
  let a : ℂ := -1 + t * Complex.I
  have ha : a.re < 0 := by simp [a]
  have E : g t = fun x : ℝ => RCLike.re (Complex.exp (a*x)) := by
    funext x
    simp [a,g,RCLike.re_to_complex,Complex.exp_re,Complex.mul_re,Complex.mul_im]
  rw [E, integral_re (integrableOn_exp_mul_complex_Ioi ha 0), integral_exp_mul_complex_Ioi ha]
  simp [a,RCLike.re_to_complex, Complex.div_re,Complex.normSq_apply,pow_two]

lemma derivative (t : ℝ) :
    HasDerivAt (fun s => ∫ x in Ioi (0 : ℝ), f s x) (1/(1+t^2)) t := by
  rw [← transform t]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := f) (F' := g)
    (s := univ) (Filter.univ_mem) (Eventually.of_forall fun s => by unfold f; fun_prop)
    (existsIntegral t) (by unfold g; fun_prop) ?_ (integrableOn_exp_neg_Ioi 0) ?_).2
  · filter_upwards with x
    intro s _
    rw [g,Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _)]
    exact mul_le_of_le_one_right (exp_pos _).le (abs_cos_le_one _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    intro s _
    have h : 0 < x := hx
    have d := ((((hasDerivAt_id' s).mul_const x).sin).div_const x).const_mul (exp (-x))
    simpa [g,f,mul_div_cancel_right₀ _ h.ne'] using d

theorem certificate (t : ℝ) :
    IntegrableOn (fun x : ℝ => exp (-x) * (sin (t*x) / x)) (Ioi 0) ∧
    (∫ x in Ioi (0 : ℝ), exp (-x) * (sin (t*x) / x)) = arctan t := by
  let D := fun s => (∫ x in Ioi (0 : ℝ), f s x) - arctan s
  have hd (s : ℝ) : HasDerivAt D 0 s := by
    simpa only [sub_self] using! (derivative s).sub (hasDerivAt_arctan s)
  have he := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  exact ⟨existsIntegral t, sub_eq_zero.mp (he.trans (by simp [D,f]))⟩

end Arche.Lessons.Astra.AnaIntegrateAnalysis3.Arctan
