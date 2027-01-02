import Mathlib
namespace Arche.Lessons.Astra.PhysForce3.Motion
open Real
noncomputable section

def trajectory (a l : ℝ) (x v : ℝ → ℝ) : Prop :=
  x 0 = l ∧ v 0 = 0 ∧ ∀ t, HasDerivAt x (v t) t ∧ HasDerivAt v (-a * x t) t

private theorem unique {a l : ℝ} (ha : 0 < a) {x v y u : ℝ → ℝ}
    (h : trajectory a l x v) (k : trajectory a l y u) : x = y ∧ v = u := by
  let E := fun t => (v t - u t)^2 + a * (x t - y t)^2
  have d (t : ℝ) : HasDerivAt E 0 t := by
    have dx := (h.2.2 t).1.sub (k.2.2 t).1
    have dv := (h.2.2 t).2.sub (k.2.2 t).2
    convert (dv.pow 2).add ((dx.pow 2).const_mul a) using 1
    simp only [Pi.sub_apply]
    ring
  have z (t : ℝ) : E t = 0 := by
    rw [is_const_of_deriv_eq_zero (fun s => (d s).differentiableAt)
      (fun s => (d s).deriv) t 0]
    simp [E,h.1,k.1,h.2.1,k.2.1]
  constructor
  · funext t
    by_contra hn
    have pos := mul_pos ha (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))
    have := z t
    unfold E at this
    nlinarith [sq_nonneg (v t - u t)]
  · funext t
    by_contra hn
    have pos := sq_pos_of_ne_zero (sub_ne_zero.mpr hn)
    have := z t
    unfold E at this
    linarith [mul_nonneg ha.le (sq_nonneg (x t - y t))]

theorem motion (R g l : ℝ) (hr : 0 < R) (hg : 0 < g) (hl : 0 < l) :
    let w := √(g/R)
    let T := π * √(R/g)
    let X := fun t => l * cos (w*t)
    let V := fun t => -(l*w) * sin (w*t)
    trajectory (g/R) l X V ∧
    (∀ x v, trajectory (g/R) l x v → x = X ∧ v = V) ∧
    0 < T ∧ X T = -l ∧ (∀ t, 0 ≤ t → t < T → -l < X t) ∧
    (∀ t, |X t| ≤ l ∧ |V t| ≤ l*w) ∧ X (T/2) = 0 ∧ |V (T/2)| = l*w ∧
    R*w = √(g*R) := by
  intro w T X V
  have hw : 0 < w := by unfold w; positivity
  have hw2 : w^2 = g/R := Real.sq_sqrt (by positivity)
  have ht : 0 < T := by unfold T; positivity
  have phase : w*T = π := by
    unfold T w
    rw [mul_left_comm, ← Real.sqrt_mul (by positivity), show g/R*(R/g) = 1 by field_simp,
      Real.sqrt_one, mul_one]
  have sol : trajectory (g/R) l X V := by
    refine ⟨by simp [X], by simp [V], fun t => ?_⟩
    have dt := (hasDerivAt_id' t).const_mul w
    constructor
    · convert dt.cos.const_mul l using 1
      unfold V
      ring
    · convert dt.sin.const_mul (-(l*w)) using 1
      unfold X
      rw [← hw2]
      ring
  have mid : w*(T/2) = π/2 := by rw [← mul_div_assoc, phase]
  refine ⟨sol,fun _ _ h => unique (by positivity) h sol,ht,by simp [X,phase],
    ?_,?_,by simp [X,mid],by simp [V,mid,abs_of_pos (mul_pos hl hw)],?_⟩
  · intro t h0 hT
    have h := cos_lt_cos_of_nonneg_of_le_pi (mul_nonneg hw.le h0) le_rfl
      ((mul_lt_mul_of_pos_left hT hw).trans_eq phase)
    rw [cos_pi] at h
    simpa [X] using mul_lt_mul_of_pos_left h hl
  · intro t
    simp only [X,V,abs_mul,abs_neg,abs_of_pos hl,abs_of_pos hw]
    exact ⟨mul_le_of_le_one_right hl.le (abs_cos_le_one _),
      mul_le_of_le_one_right (mul_pos hl hw).le (abs_sin_le_one _)⟩
  · rw [← Real.sqrt_sq (mul_pos hr hw).le, mul_pow, hw2, show R^2*(g/R) = g*R by field_simp]
end
end Arche.Lessons.Astra.PhysForce3.Motion
