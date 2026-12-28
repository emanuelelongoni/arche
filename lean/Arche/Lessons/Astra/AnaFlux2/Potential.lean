import Mathlib

noncomputable section
namespace Arche.Lessons.Astra.AnaFlux2.Potential

def det (z w : ℂ) : ℝ := z.re * w.im - z.im * w.re

/-- Relative angles are single-valued on the slit plane, even when the
absolute angle of the pin makes a full turn. -/
def H (a b c : ℝ) (z J e : ℂ) : ℝ :=
  a^2/2 * (Complex.log (J/z)).im + (b^2/2-b*c) * (Complex.log (e/z)).im - b/2 * det e J

variable {z J e : ℝ → ℂ} {v j u : ℂ} {S : Set ℝ} {t : ℝ}

lemma angle_slope (dz : HasDerivWithinAt z v S t) (dJ : HasDerivWithinAt J j S t)
    (hz : z t ≠ 0) (hJ : J t / z t ∈ Complex.slitPlane) :
    HasDerivWithinAt (fun r => (Complex.log (J r / z r)).im) (j / J t - v / z t).im S t := by
  have hn : J t ≠ 0 := by
    intro heq
    exact Complex.slitPlane_ne_zero hJ (by rw [heq, zero_div])
  have dh := (dJ.fun_div dz hz).clog_real hJ
  rw [show (j * z t - J t * v) / z t ^ 2 / (J t / z t) = j / J t - v / z t by
    field_simp] at dh
  exact Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt t dh

lemma det_slope (de : HasDerivWithinAt e u S t) (dJ : HasDerivWithinAt J j S t) :
    HasDerivWithinAt (fun r => det (e r) (J r)) (det u (J t) + det (e t) j) S t := by
  have hr := (Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t de).mul
    (Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt t dJ)
  have hi := (Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt t de).mul
    (Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t dJ)
  exact (hr.sub hi).congr_deriv (by simp [det]; ring)

lemma slope (a b c : ℝ) (dz : HasDerivWithinAt z v S t) (dJ : HasDerivWithinAt J j S t)
    (de : HasDerivWithinAt e u S t) (hz : z t ≠ 0) (hJ : J t / z t ∈ Complex.slitPlane)
    (he : e t / z t ∈ Complex.slitPlane) :
    HasDerivWithinAt (fun r => H a b c (z r) (J r) (e r))
      (a^2/2 * (j/J t - v/z t).im + (b^2/2-b*c) * (u/e t - v/z t).im -
        b/2 * (det u (J t) + det (e t) j)) S t :=
  (((angle_slope dz dJ hz hJ).const_mul (a^2/2)).add
    ((angle_slope dz de hz he).const_mul (b^2/2-b*c))).sub
      ((det_slope de dJ).const_mul (b/2))

end Arche.Lessons.Astra.AnaFlux2.Potential
