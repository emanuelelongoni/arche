import Arche.Lessons.Astra.ClaimsDevAnaSpreadShockTwoFilms1.Recovery
namespace Arche.Lessons.Astra.ClaimsDevAnaSpreadShockTwoFilms1.Memory
open MeasureTheory Real
noncomputable section

def start (e : ℝ) (f : ℝ → ℝ) (x : ℝ) := exp (-(∫ z in (0:ℝ)..x, f z)/(2*e))

def temp (e t : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  (√(4*π*(e*t)))⁻¹ * ∫ y : ℝ, exp (-(x-y)^2/(4*(e*t))) * start e f y

lemma ds {e : ℝ} {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    HasDerivAt (start e f) (exp (-(∫ z in (0:ℝ)..x, f z)/(2*e)) * (-f x/(2*e))) x :=
  (((intervalIntegral.integral_hasDerivAt_right
    (hf.intervalIntegrable 0 x) hf.aestronglyMeasurable.stronglyMeasurableAtFilter
    hf.continuousAt).neg).div_const (2*e)).exp


lemma cs (e : ℝ) {f : ℝ → ℝ} (hf : Continuous f) : Continuous (start e f) :=
  continuous_iff_continuousAt.mpr fun x => (ds (e := e) hf x).continuousAt

lemma positive {e t : ℝ} (he : 0 < e) (ht : 0 < t) {f : ℝ → ℝ}
    (hf : Continuous f) (hi : Integrable f) (x : ℝ) :
    0 < ∫ y : ℝ, exp (-(x-y)^2/(4*(e*t))) * start e f y := by
  have hg : Integrable (fun y : ℝ => exp (-(x-y)^2/(4*(e*t)))) := by
    convert! (integrable_exp_neg_mul_sq (b := (4*(e*t))⁻¹) (by positivity)).comp_sub_left x using 1
    ext y
    congr 1
    ring
  have hb (y : ℝ) : ‖start e f y‖ ≤ exp ((∫ z, ‖f z‖)/(2*e)) := by
    rw [start, Real.norm_eq_abs, abs_of_pos (exp_pos _), exp_le_exp]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact (neg_le_abs _).trans ((Real.norm_eq_abs _).ge.trans
      (intervalIntegral.norm_integral_le_integral_norm_uIoc.trans
        (setIntegral_le_integral hi.norm (ae_of_all _ fun z => norm_nonneg (f z)))))
  apply integral_pos_of_integrable_nonneg_nonzero (x := 0)
  · exact Continuous.mul (by fun_prop) (cs e hf)
  · simpa only [mul_comm] using hg.bdd_mul (cs e hf).aestronglyMeasurable (ae_of_all _ hb)
  · intro y
    exact (mul_pos (exp_pos _) (exp_pos _)).le
  · exact (mul_pos (exp_pos _) (exp_pos _)).ne'

end
end Arche.Lessons.Astra.ClaimsDevAnaSpreadShockTwoFilms1.Memory
