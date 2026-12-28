import Mathlib

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsDevPhysForceTwoPicturesBallInTheAir2.Crossing

open Real

abbrev Law := ℝ → ℝ → ℝ → ℝ

def Motion (f : Law) (x v : ℝ → ℝ) :=
  ∀ t, HasDerivAt x (v t) t ∧ HasDerivAt v (f t (x t) (v t)) t

/-- The motions share a state but no time shift identifies even their positions. -/
def Cross (f : Law) :=
  ∃ x v y w, Motion f x v ∧ Motion f y w ∧
    (∃ a b, x a = y b ∧ v a = w b) ∧ ¬ ∃ h : ℝ, ∀ t, x (t+h) = y t

lemma fixed {x : ℝ → ℝ} (d : ∀ t, HasDerivAt x 0 t) (a b : ℝ) : x a = x b :=
  is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt) (fun t => (d t).deriv) a b

/-- For autonomous laws, shift the first motion to synchronize the meeting. -/
lemma noCross (f : ℝ → ℝ → ℝ)
    (unique : ∀ (u r : ℝ → ℝ) (b : ℝ), u b = 0 → r b = 0 →
      (∀ t, HasDerivAt u (r t) t) →
      (∀ t, ∃ x v, HasDerivAt r (f (u t + x) (r t + v) - f x v) t) →
      ∀ t, u t = 0) : ¬ Cross (fun _ => f) := by
  rintro ⟨x,v,y,w,hx,hy,⟨a,b,ex,ev⟩,ne⟩
  let h := a-b
  let u := fun t => x (t+h) - y t
  let r := fun t => v (t+h) - w t
  have e : b+h = a := by unfold h; ring
  apply ne
  refine ⟨h, fun t => sub_eq_zero.mp (unique u r b (by simp [u,e,ex]) (by simp [r,e,ev]) ?_ ?_ t)⟩
  · intro s
    exact ((hx (s+h)).1.comp_add_const s h).sub (hy s).1
  · intro s
    refine ⟨y s,w s,?_⟩
    simp only [u,r,sub_add_cancel]
    exact ((hx (s+h)).2.comp_add_const s h).sub (hy s).2

lemma spring : ¬ Cross (fun _ x _ => -x) := by
  apply noCross
  intro u r b ub rb du dr t
  have de (s : ℝ) : HasDerivAt (fun z => u z ^ 2 + r z ^ 2) 0 s := by
    obtain ⟨x,v,h⟩ := dr s
    refine (((du s).pow 2).add (h.pow 2)).congr_deriv ?_
    norm_num
    ring
  have e := fixed de t b
  rw [ub,rb] at e
  nlinarith [sq_nonneg (r t)]

lemma drag (g : ℝ) : ¬ Cross (fun _ _ v => -g - v) := by
  apply noCross
  intro u r b ub rb du dr t
  have de (s : ℝ) : HasDerivAt (fun z => exp z * r z) 0 s := by
    obtain ⟨x,v,h⟩ := dr s
    refine ((hasDerivAt_exp s).mul h).congr_deriv ?_
    ring
  have rz (s : ℝ) : r s = 0 := by
    have e := fixed de s b
    rw [rb,mul_zero] at e
    exact (mul_eq_zero.mp e).resolve_left (exp_ne_zero _)
  exact (fixed (fun s => by simpa only [rz] using du s) t b).trans ub

lemma time : Cross (fun t _ _ => t) := by
  refine ⟨fun t => t^3 / 6, fun t => t^2 / 2,
    fun t => t^3 / 6 - t/2 + 1/3, fun t => t^2 / 2 - 1/2,
    ?_, ?_, ⟨0,1,by norm_num,by norm_num⟩, ?_⟩
  · intro t
    exact ⟨(((hasDerivAt_id' t).pow 3).div_const 6).congr_deriv (by norm_num; ring),
      (((hasDerivAt_id' t).pow 2).div_const 2).congr_deriv (by norm_num)⟩
  · intro t
    refine ⟨(((((hasDerivAt_id' t).pow 3).div_const 6).sub
      ((hasDerivAt_id' t).div_const 2)).add_const (1/3)).congr_deriv ?_,
      ((((hasDerivAt_id' t).pow 2).div_const 2).sub_const (1/2)).congr_deriv ?_⟩ <;>
      norm_num
    ring
  · rintro ⟨h,eq⟩
    have e : h = 0 := by linear_combination (eq 1 + eq (-1) - 2 * eq 0)
    have := eq 0
    norm_num [e] at this

lemma root : Cross (fun _ x _ => 12 * √|x|) := by
  refine ⟨fun _ => 0, fun _ => 0, fun t => t^4, fun t => 4*t^3,
    ?_, ?_, ⟨0,0,by norm_num,by norm_num⟩, ?_⟩
  · intro t
    simp only [abs_zero,sqrt_zero,mul_zero]
    exact ⟨hasDerivAt_const _ _,hasDerivAt_const _ _⟩
  · intro t
    refine ⟨((hasDerivAt_id' t).pow 4).congr_deriv ?_,
      (((hasDerivAt_id' t).pow 3).const_mul 4).congr_deriv ?_⟩
    · norm_num
    · dsimp only
      rw [abs_of_nonneg (by positivity : 0 ≤ t^4),show t^4 = (t^2)^2 by ring,
        sqrt_sq (sq_nonneg t)]
      norm_num
      ring
  · rintro ⟨h,e⟩
    have := e 1
    norm_num at this

theorem certificate (g : ℝ) :
    ¬ Cross (fun _ x _ => -x) ∧ Cross (fun t _ _ => t) ∧
    ¬ Cross (fun _ _ v => -g - v) ∧ Cross (fun _ x _ => 12 * √|x|) :=
  ⟨spring, time, drag g, root⟩

end Arche.Lessons.Astra.ClaimsDevPhysForceTwoPicturesBallInTheAir2.Crossing
