import Arche.Lessons.Astra.ProbLine1.Kernel
import Arche.Lessons.Astra.ProbLine1.Tails
import Arche.Lessons.Astra.ProbLine1.Laws

namespace Arche.Lessons.Astra.ProbLine1.Student
open MeasureTheory ProbabilityTheory Set Shared Filter
open scoped ENNReal Topology

lemma scaled (s : Set ℝ) (hs : MeasurableSet s) (a : ℝ) (ha : 0 < a) :
    gaussianReal 0 1 ((fun z => z / a) ⁻¹' s) =
      ∫⁻ t in s, ENNReal.ofReal a * gaussianPDF 0 1 (a*t) := by
  have e : (fun z => z / a) ⁻¹' s = (fun t => a*t) '' s := by
    ext x
    constructor
    · intro hx
      exact ⟨x/a,hx,mul_div_cancel₀ _ ha.ne'⟩
    · rintro ⟨t,ht,rfl⟩
      simpa [ha.ne'] using ht
  rw [gaussianReal_apply _ one_ne_zero,e]
  simpa only [abs_of_pos ha] using lintegral_image_eq_lintegral_abs_deriv_mul
    (f := fun t => a*t) (f' := fun _ => a) hs
    (fun t _ => by simpa using ((hasDerivAt_id' t).const_mul a).hasDerivWithinAt (s := s))
    (fun _ _ _ _ h => mul_left_cancel₀ ha.ne' h) (gaussianPDF 0 1)

lemma density (k : ℕ) (hk : 0 < k) :
    student k = volume.withDensity (fun t => ENNReal.ofReal (Cauchy.pdf k t)) := by
  have : IsProbabilityMeasure (chi k) := Tails.chiProb k
  ext s hs
  have h : Measurable (fun p : ℝ × ℝ => p.1 / Real.sqrt (p.2 / k)) := by fun_prop
  rw [student,Measure.map_apply h hs,Measure.prod_apply_symm (h hs),withDensity_apply _ hs]
  let g (q t : ℝ) := ENNReal.ofReal (Real.sqrt (q/k)) *
    gaussianPDF 0 1 (Real.sqrt (q/k)*t)
  trans ∫⁻ q, ∫⁻ t in s, g q t ∂volume ∂chi k
  · apply lintegral_congr_ae
    filter_upwards [Laws.chiPos hk] with q hq
    exact scaled s hs (Real.sqrt (q/k)) (by positivity)
  have mg : Measurable (Function.uncurry g) := by
    unfold Function.uncurry g
    exact Measurable.mul (by fun_prop) ((measurable_gaussianPDF _ _).comp (by fun_prop))
  rw [lintegral_lintegral_swap mg.aemeasurable]
  apply lintegral_congr
  intro t
  rw [Chi.density k hk,gammaMeasure,lintegral_withDensity_eq_lintegral_mul_non_measurable _
    (show Measurable (gammaPDF ((k:ℝ)/2) (1/2)) from (measurable_gammaPDFReal _ _).ennreal_ofReal) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  trans ∫⁻ q, ENNReal.ofReal (Cauchy.pdf k t) *
    gammaPDF (((k:ℝ)+1)/2) ((1+t^2/k)/2) q
  · apply lintegral_congr_ae
    filter_upwards [volume.ae_ne (0:ℝ)] with q hq
    rcases hq.lt_or_gt with hn|hp
    · simp [gammaPDF_of_neg hn]
    exact Kernel.factor k hk t q hp
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_gammaPDF_eq_one (by positivity) (by positivity),mul_one]

theorem student_law :
    (∀ k : ℕ, 0 < k → student k = volume.withDensity (fun t => ENNReal.ofReal (Cauchy.pdf k t))) ∧
    (∀ k : ℕ, 0 < k → ∀ c : ℝ, 0 < c →
      (gaussianReal 0 1).real {z | c < |z|} < (student k).real {z | c < |z|}) ∧
    (∀ c : ℝ, 0 < c → Tendsto (fun k => (student k).real {z | c < |z|}) atTop
      (𝓝 ((gaussianReal 0 1).real {z | c < |z|}))) ∧
    (∀ t, Cauchy.pdf 1 t = 1/(Real.pi*(1+t^2))) ∧ ¬ Integrable id (student 1) :=
  ⟨density,Tails.strict,Tails.limit,Cauchy.cauchy (density 1 one_pos)⟩

end Arche.Lessons.Astra.ProbLine1.Student

