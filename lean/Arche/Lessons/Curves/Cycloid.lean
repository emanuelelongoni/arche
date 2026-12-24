import Mathlib

namespace Arche.Lessons.Curves.Cycloid
open Real Set
noncomputable section

def X (r t : ℝ) := r * (t + sin t)
def Y (r t : ℝ) := r * (1 - cos t)
def arc (r t : ℝ) := ∫ u in (0 : ℝ)..t,
  √((deriv (X r) u)^2 + (deriv (Y r) u)^2)
def height (r s : ℝ) := s^2 / (8*r)

lemma speed {r t : ℝ} (hr : 0 < r) (ht : t ∈ Icc (-π) π) :
    √((deriv (X r) t)^2 + (deriv (Y r) t)^2) = 2*r*cos (t/2) := by
  have hx : deriv (X r) t = r*(1+cos t) :=
    (((hasDerivAt_id' t).add (hasDerivAt_sin t)).const_mul r).deriv
  have hy : deriv (Y r) t = r*sin t := by
    unfold Y; simpa only [neg_neg] using
      (((hasDerivAt_cos t).const_sub 1).const_mul r).deriv
  have h : 1 + cos t = 2 * cos (t/2)^2 := by
    have d := cos_two_mul (t/2)
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at d
    linarith
  have hp := cos_nonneg_of_mem_Icc (x := t/2)
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rw [hx,hy,show (r*(1+cos t))^2 + (r*sin t)^2 = (2*r*cos (t/2))^2 by
    linear_combination r^2 * sin_sq_add_cos_sq t + 2*r^2*h]
  exact sqrt_sq (by positivity)

/-- geo.curves.cycloid.proof, step 1. Signed length and height on the closed arch. -/
theorem geometry {r t : ℝ} (hr : 0 < r) (ht : t ∈ Icc (-π) π) :
    arc r t = 4*r*sin (t/2) ∧ Y r t = height r (arc r t) := by
  have ha : arc r t = 4*r*sin (t/2) := by
    unfold arc
    rw [intervalIntegral.integral_congr (g := fun u => 2*r*cos (u/2))
      (fun u hu => speed hr (uIcc_subset_Icc ⟨neg_nonpos.mpr pi_pos.le,pi_pos.le⟩ ht hu))]
    have hd (u : ℝ) : HasDerivAt (fun x => 4*r*sin (x/2)) (2*r*cos (u/2)) u := by
      convert (((hasDerivAt_id' u).div_const 2).sin.const_mul (4*r)) using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp
  refine ⟨ha, ?_⟩
  unfold Y height
  rw [ha]
  have h := sin_sq_eq_half_sub (t/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h
  field_simp
  nlinarith

-- Resolve the two real modes of the constant coefficient equation.
lemma modes (s v : ℝ → ℝ) (w : ℝ) (hw : 0 < w)
    (ds : ∀ t, HasDerivAt s (v t) t)
    (dv : ∀ t, HasDerivAt v (-w^2*s t) t) (hv : v 0 = 0) (t : ℝ) :
    s t = s 0 * cos (w*t) := by
  let A := fun x => w*s x*cos (w*x) - v x*sin (w*x)
  let B := fun x => w*s x*sin (w*x) + v x*cos (w*x)
  have da (x : ℝ) : HasDerivAt A 0 x := by
    have d := (hasDerivAt_id' x).const_mul w
    convert (((ds x).const_mul w).mul d.cos).sub ((dv x).mul d.sin) using 1
    ring
  have db (x : ℝ) : HasDerivAt B 0 x := by
    have d := (hasDerivAt_id' x).const_mul w
    convert (((ds x).const_mul w).mul d.sin).add ((dv x).mul d.cos) using 1
    ring
  have a := is_const_of_deriv_eq_zero (fun x => (da x).differentiableAt)
    (fun x => (da x).deriv) t 0
  have b := is_const_of_deriv_eq_zero (fun x => (db x).differentiableAt)
    (fun x => (db x).deriv) t 0
  simp [A,B,hv] at a b
  apply mul_left_cancel₀ hw.ne'
  linear_combination cos (w*t)*a + sin (w*t)*b - w*s t*sin_sq_add_cos_sq (w*t)

/-- geo.curves.cycloid.proof, step 2. Gravity, the oscillation and its first zero. -/
theorem arrival {r g : ℝ} (hr : 0 < r) (hg : 0 < g) (s v : ℝ → ℝ)
    (ds : ∀ t, HasDerivAt s (v t) t)
    (dv : ∀ t, HasDerivAt v (-g * deriv (height r) (s t)) t)
    (hv : v 0 = 0) (hs : s 0 ≠ 0) :
    (∀ t, HasDerivAt v (-g/(4*r)*s t) t) ∧
    (∀ t, s t = s 0 * cos (√(g/r)/2*t)) ∧ s (π*√(r/g)) = 0 ∧
    ∀ t ∈ Ico 0 (π*√(r/g)), s t ≠ 0 := by
  have dh (x : ℝ) : deriv (height r) x = x/(4*r) := by
    unfold height
    convert (((hasDerivAt_id' x).pow 2).div_const (8*r)).deriv using 1
    ring
  have de (t : ℝ) : HasDerivAt v (-g/(4*r)*s t) t := by
    convert dv t using 1
    rw [dh]
    ring
  let w := √(g/r)/2
  have hw : 0 < w := by unfold w; positivity
  have hw2 : -w^2 = -g/(4*r) := by
    unfold w
    rw [div_pow, sq_sqrt (by positivity)]
    ring
  have sol := modes s v w hw ds (by rw [hw2]; exact de) hv
  have hz : w*(π*√(r/g)) = π/2 := by
    unfold w
    rw [show r/g = (g/r)⁻¹ by rw [inv_div], sqrt_inv]
    have : 0 < √(g/r) := by positivity
    field_simp
  refine ⟨de,sol,by rw [sol,hz,cos_pi_div_two,mul_zero],?_⟩
  intro t ht
  rw [sol]
  exact mul_ne_zero hs (cos_pos_of_mem_Ioo
    ⟨by linarith [mul_nonneg hw.le ht.1,pi_pos], hz ▸ mul_lt_mul_of_pos_left ht.2 hw⟩).ne'

end

end Arche.Lessons.Curves.Cycloid
