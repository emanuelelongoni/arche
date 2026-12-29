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
  apply integral_pos_of_integrable_nonneg_ne_zero (x := 0)
  · exact Continuous.mul (by fun_prop) (cs e hf)
  · simpa only [mul_comm] using hg.bdd_mul (cs e hf).aestronglyMeasurable (ae_of_all _ hb)
  · intro y
    exact (mul_pos (exp_pos _) (exp_pos _)).le
  · exact (mul_pos (exp_pos _) (exp_pos _)).ne'


theorem recover {e t : ℝ} (he : 0 < e) (ht : 0 < t) {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hi : Integrable f) (hj : Integrable g)
    (h : ∀ x, deriv (temp e t f) x / temp e t f x =
      deriv (temp e t g) x / temp e t g x) : f = g := by
  have df : Differentiable ℝ (temp e t f) :=
    (Recovery.smooth (mul_pos he ht) (cs e hf) (fun _ => exp_pos _)
      (positive he ht hf hi)).const_mul _
  have dg : Differentiable ℝ (temp e t g) :=
    (Recovery.smooth (mul_pos he ht) (cs e hg) (fun _ => exp_pos _)
      (positive he ht hg hj)).const_mul _
  have hk : 0 < (√(4*π*(e*t)))⁻¹ := by positivity
  have pf (x : ℝ) : 0 < temp e t f x := mul_pos hk (positive he ht hf hi x)
  have pg (x : ℝ) : 0 < temp e t g x := mul_pos hk (positive he ht hg hj x)
  let R := fun x => temp e t f x / temp e t g x
  have dr (x) : HasDerivAt R 0 x := by
    convert! (df x).hasDerivAt.fun_div (dg x).hasDerivAt (pg x).ne' using 1
    rw [sub_eq_zero.mpr (by simpa only [mul_comm] using
      (div_eq_div_iff (pf x).ne' (pg x).ne').mp (h x)), zero_div]
  have c : 0 < R 0 := div_pos (pf 0) (pg 0)
  have eq (x) : temp e t f x = R 0 * temp e t g x :=
    (div_eq_iff (pg x).ne').mp (is_const_of_deriv_eq_zero
      (fun z => (dr z).differentiableAt) (fun z => (dr z).deriv) x 0)
  have eqs : start e f = fun y => R 0 * start e g y := by
    apply Recovery.injective (mul_pos he ht) (cs e hf) (continuous_const.mul (cs e hg))
      (fun _ => exp_pos _) (fun _ => mul_pos c (exp_pos _)) (positive he ht hf hi)
    intro x
    have q := eq x
    unfold temp at q
    rw [mul_left_comm (R 0)] at q
    rw [mul_left_cancel₀ hk.ne' q, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun y => mul_left_comm _ _ _)
  have h0 : R 0 = 1 := by simpa [start] using (congrFun eqs 0).symm
  simp only [h0, one_mul] at eqs
  funext x
  have d := ds (e := e) hf x
  rw [eqs] at d
  have dh := d.unique (ds hg x)
  change start e f x * _ = start e g x * _ at dh
  rw [eqs] at dh
  exact neg_injective ((div_left_inj₀ (by positivity : (2:ℝ)*e ≠ 0)).mp
    (mul_left_cancel₀ (show start e g x ≠ 0 from (exp_pos _).ne') dh))

end
end Arche.Lessons.Astra.ClaimsDevAnaSpreadShockTwoFilms1.Memory
