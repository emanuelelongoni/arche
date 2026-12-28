import Mathlib
import Arche.Lessons.Astra.ClaimsDevAnaFluxShellAppleAndEarth1.Chord

set_option autoImplicit false
namespace Arche.Lessons.Astra.ClaimsDevAnaFluxShellAppleAndEarth1.Shell
noncomputable section

open Real Set intervalIntegral

def distQ (R d t : ℝ) := √(R^2 + d^2 - 2*R*d*t)
def axis (R d : ℝ) (k : ℕ) (t : ℝ) := (d - R*t) / distQ R d t ^ k

variable {R d : ℝ}

lemma sqpos (hd : 0 ≤ d) (hr : d < R) {t : ℝ} (ht : t ∈ Icc (-1:ℝ) 1) :
    0 < R^2 + d^2 - 2*R*d*t := by
  nlinarith [sq_pos_of_pos (sub_pos.mpr hr),
    mul_nonneg (mul_nonneg (hd.trans hr.le) hd) (sub_nonneg.mpr ht.2)]

lemma cont (hd : 0 ≤ d) (hr : d < R) (k : ℕ) :
    ContinuousOn (axis R d k) (Icc (-1) 1) := by
  unfold axis distQ
  fun_prop (disch := exact fun t ht => pow_ne_zero k (sqrt_pos_of_pos (sqpos hd hr ht)).ne')

lemma cancel (hd : 0 ≤ d) (hr : d < R) :
    (∫ t in (-1:ℝ)..1, axis R d 3 t) = 0 := by
  rcases hd.eq_or_lt with h|h
  · subst d
    simp [axis, distQ, intervalIntegral.integral_div, intervalIntegral.integral_const_mul, integral_id]
  let F (t : ℝ) := (d*t-R) / distQ R d t / d^2
  have der (t : ℝ) (ht : t ∈ uIcc (-1:ℝ) 1) : HasDerivAt F (axis R d 3 t) t := by
    rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at ht
    have hp := sqpos hd hr ht
    have hs := sqrt_pos_of_pos hp
    have hg := ((((hasDerivAt_id' t).const_mul (2*R*d)).const_sub
      (R^2+d^2)).sqrt hp.ne')
    have hf := ((((hasDerivAt_id' t).const_mul d).sub_const R).div hg hs.ne').div_const (d^2)
    convert hf using 1
    all_goals try rfl
    unfold axis distQ
    have eq := sq_sqrt hp.le
    generalize √(R^2+d^2-2*R*d*t) = s at eq hs ⊢
    field_simp
    nlinarith
  rw [integral_eq_sub_of_hasDerivAt der (by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)]
    exact cont hd hr 3)]
  have l : distQ R d (-1) = R+d := by
    unfold distQ
    rw [show R^2+d^2-2*R*d*(-1) = (R+d)^2 by ring, sqrt_sq (by linarith)]
  have r : distQ R d 1 = R-d := by
    unfold distQ
    rw [show R^2+d^2-2*R*d*1 = (R-d)^2 by ring, sqrt_sq (by linarith)]
  dsimp only [F]
  rw [l,r]
  have h₁ : 0 < R-d := by linarith
  have h₂ : 0 < R+d := by linarith
  field_simp
  ring

end
end Arche.Lessons.Astra.ClaimsDevAnaFluxShellAppleAndEarth1.Shell
