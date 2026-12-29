import Arche.Lessons.Astra.AnaOdeOSmallGapsAnalysis1.Rotation

namespace Arche.Lessons.Astra.AnaOdeOSmallGapsAnalysis1.Average
noncomputable section

open Set Function Filter Metric Real
open scoped Topology
open Arche.Lessons.Astra.AnaOdeOSmallGapsAnalysis1 Arche.Lessons.Astra.AnaOdeOSmallGapsAnalysis1.Shared
open Arche.Lessons.Astra.AnaContractionOSmallGapsAnalysis1
open Complex (I)

open Rotation intervalIntegral

def M : Mat := cols ((-π/4) • I) ((-π/4) • (1:ℂ))

lemma M_det : det M = -π^2/16 := by
  simp [M,det]
  ring

lemma entries (t : ℝ) :
    (K t 1).re = sin (4*t)/4 ∧
    (K t I).im = -(sin (4*t)/4) ∧
    (K t I).re = cos (2*t)/2 - cos (4*t)/4 - 1/4 ∧
    (K t 1).im = -cos (2*t)/2 - cos (4*t)/4 - 1/4 := by
  have h : sin (4*t) = 2*sin (2*t)*cos (2*t) := by
    rw [show 4*t=2*(2*t) by ring, Real.sin_two_mul]
  have g : cos (4*t) = 2*cos (2*t)^2-1 := by
    rw [show 4*t=2*(2*t) by ring, Real.cos_two_mul]
  have d := Real.cos_sq_add_sin_sq t
  simp only [K,scale_val,Complex.smul_re,Complex.smul_im,smul_eq_mul,N,mat_apply,
    first,second,cos_neg,sin_neg,B_apply,Complex.neg_re,Complex.neg_im,Complex.I_re,
    Complex.I_im,Complex.one_re,Complex.one_im,h,g,Real.sin_two_mul,Real.cos_two_mul]
  refine ⟨by ring,by ring,?_,by ring⟩
  linear_combination (2*cos t^2-1)*d

lemma trig (t : ℝ) :
    HasDerivAt (fun s => cos (4*s)) (-sin (4*t)*4) t ∧
    HasDerivAt (fun s => sin (4*s)) (cos (4*t)*4) t ∧
    HasDerivAt (fun s => sin (2*s)) (cos (2*t)*2) t := by
  exact ⟨by simpa using ((hasDerivAt_id' t).const_mul 4).cos,
    by simpa using ((hasDerivAt_id' t).const_mul 4).sin,
    by simpa using ((hasDerivAt_id' t).const_mul 2).sin⟩

lemma scalar_integrals :
    (∫ t in (0:ℝ)..π, (K t 1).re) = 0 ∧
    (∫ t in (0:ℝ)..π, (K t I).im) = 0 ∧
    (∫ t in (0:ℝ)..π, (K t I).re) = -π/4 ∧
    (∫ t in (0:ℝ)..π, (K t 1).im) = -π/4 := by
  have s4 : sin (4*π) = 0 := by
    rw [show 4*π=2*(2*π) by ring,Real.sin_two_mul,Real.sin_two_pi];ring
  have c4 : cos (4*π) = 1 := by
    rw [show 4*π=2*(2*π) by ring,Real.cos_two_mul,Real.cos_two_pi];ring
  have d (t : ℝ) : HasDerivAt (fun s => -cos (4*s)/16) ((K t 1).re) t := by
    refine ((trig t).1.neg.div_const 16).congr_deriv ?_
    rw [(entries t).1]
    ring
  have e (t : ℝ) : HasDerivAt (fun s => cos (4*s)/16) ((K t I).im) t := by
    refine ((trig t).1.div_const 16).congr_deriv ?_
    rw [(entries t).2.1]
    ring
  have l (t : ℝ) : HasDerivAt (fun s => sin (2*s)/4-sin (4*s)/16-s/4) ((K t I).re) t := by
    refine ((((trig t).2.2.div_const 4).sub ((trig t).2.1.div_const 16)).sub
      ((hasDerivAt_id' t).div_const 4)).congr_deriv ?_
    rw [(entries t).2.2.1]
    ring
  have r (t : ℝ) : HasDerivAt (fun s => -sin (2*s)/4-sin (4*s)/16-s/4) ((K t 1).im) t := by
    refine ((((trig t).2.2.neg.div_const 4).sub ((trig t).2.1.div_const 16)).sub
      ((hasDerivAt_id' t).div_const 4)).congr_deriv ?_
    rw [(entries t).2.2.2]
    ring
  refine ⟨?_,?_,?_,?_⟩
  · rw [integral_eq_sub_of_hasDerivAt (fun t _ => d t) (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp [c4]
  · rw [integral_eq_sub_of_hasDerivAt (fun t _ => e t) (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp [c4]
  · rw [integral_eq_sub_of_hasDerivAt (fun t _ => l t) (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp [s4,Real.sin_two_pi,neg_div]
  · rw [integral_eq_sub_of_hasDerivAt (fun t _ => r t) (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp [s4,Real.sin_two_pi,neg_div]

theorem average : (∫ t in (0:ℝ)..π, K t) = M := by
  have e (z : ℂ) (p : ℂ →L[ℝ] ℝ) :
      p ((∫ t in (0:ℝ)..π, K t) z) = ∫ t in (0:ℝ)..π, p (K t z) :=
    ((p.comp (ContinuousLinearMap.apply ℝ ℂ z)).intervalIntegral_comp_comm
      (K_cont.intervalIntegrable _ _)).symm
  obtain ⟨a,b,c,d⟩ := scalar_integrals
  apply mat_ext
  · apply Complex.ext
    · exact (e 1 Complex.reCLM).trans (a.trans (by simp [M]))
    · exact (e 1 Complex.imCLM).trans (d.trans (by simp [M]))
  · apply Complex.ext
    · exact (e I Complex.reCLM).trans (c.trans (by simp [M]))
    · exact (e I Complex.imCLM).trans (b.trans (by simp [M]))

end
end Arche.Lessons.Astra.AnaOdeOSmallGapsAnalysis1.Average
