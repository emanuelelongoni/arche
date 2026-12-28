import Arche.Lessons.Astra.ClaimsDevGeoManifoldsRegularValueFourBars1.Shared

namespace Arche.Lessons.Astra.ClaimsDevGeoManifoldsRegularValueFourBars1.Diagonal
open Shared
noncomputable section
def liftPoint (e f t x : ℝ) : ℂ := ⟨(f^2-e^2-t)/(2*e),x/(2*e)⟩

lemma lift_spec {e f t x : ℝ} (he : e ≠ 0) (hf : 0 < f)
    (h : x^2 = (t-(f-e)^2)*((f+e)^2-t)) :
    ‖liftPoint e f t x‖^2 = t ∧ ‖liftPoint e f t x + e‖ = f ∧
      2*e*(liftPoint e f t x).im = x := by
  rw [← sq_eq_sq₀ (norm_nonneg (_ + _)) hf.le]
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.ofReal_re,Complex.ofReal_im,liftPoint,add_zero]
  refine ⟨?_,?_,?_⟩ <;> field_simp <;> linear_combination h

lemma project_spec {e f t : ℝ} {p : ℂ} (he : e ≠ 0) (ht : ‖p‖^2 = t)
    (hf : ‖p+e‖ = f) :
    (2*e*p.im)^2 = (t-(f-e)^2)*((f+e)^2-t) ∧ liftPoint e f t (2*e*p.im) = p := by
  have h := congrArg (fun x : ℝ => x^2) hf
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.ofReal_re,Complex.ofReal_im,add_zero] at h ht
  have g : f^2-e^2-t = 2*e*p.re := by linarith
  constructor
  · have k : (t-(f-e)^2)*((f+e)^2-t) = 4*e^2*t - (f^2-e^2-t)^2 := by ring
    rw [k,g,← ht]; ring
  · unfold liftPoint
    rw [g]
    ext <;> simp only <;> field_simp
end
end Arche.Lessons.Astra.ClaimsDevGeoManifoldsRegularValueFourBars1.Diagonal
