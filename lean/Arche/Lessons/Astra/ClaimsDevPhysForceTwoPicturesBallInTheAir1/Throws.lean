import Mathlib

set_option autoImplicit false
namespace Arche.Lessons.Astra.ClaimsDevPhysForceTwoPicturesBallInTheAir1.Throws
noncomputable section

def Motion (a x : ℝ → ℝ) : Prop :=
  Differentiable ℝ x ∧ ∀ t, HasDerivAt (deriv x) (a t) t

lemma same {x y a : ℝ → ℝ} {s : ℝ}
    (hx : ∀ t, HasDerivAt x (a t) t) (hy : ∀ t, HasDerivAt y (a t) t)
    (h : x s = y s) : x = y := by
  have d (t : ℝ) : HasDerivAt (x-y) 0 t := by
    simpa using (hx t).sub (hy t)
  funext t
  have e := is_const_of_deriv_eq_zero (fun r => (d r).differentiableAt)
    (fun r => (d r).deriv) t s
  simpa [h, sub_eq_zero] using e

lemma unique {x y a : ℝ → ℝ} {s : ℝ} (hx : Motion a x) (hy : Motion a y)
    (p : x s = y s) (v : deriv x s = deriv y s) : x = y := by
  have e := same hx.2 hy.2 v
  apply same (a := deriv x) _ _ p
  · exact fun t => (hx.1 t).hasDerivAt
  · rw [e]
    exact fun t => (hy.1 t).hasDerivAt

def ball (g b v t : ℝ) := b + v*t - g*t^2/2

lemma ballData (g b v : ℝ) :
    Motion (fun _ => -g) (ball g b v) ∧ ball g b v 0 = b ∧ deriv (ball g b v) 0 = v := by
  have d (t : ℝ) : HasDerivAt (ball g b v) (v - g*t) t := by
    convert (((hasDerivAt_id' t).const_mul v).const_add b).sub
      ((((hasDerivAt_id' t).pow 2).const_mul g).div_const 2) using 1
    all_goals first | rfl | ring
  have e : deriv (ball g b v) = fun t => v - g*t := funext fun t => (d t).deriv
  refine ⟨⟨fun t => (d t).differentiableAt, ?_⟩, by simp [ball], by simp [e]⟩
  rw [e]
  intro t
  simpa using ((hasDerivAt_id' t).const_mul g).const_sub v

theorem allThrows (g : ℝ) (x : ℝ → ℝ) :
    Motion (fun _ => -g) x ↔ ∃ b v, x = ball g b v := by
  constructor
  · intro hx
    obtain ⟨hy,p,v⟩ := ballData g (x 0) (deriv x 0)
    exact ⟨_, _, unique hx hy p.symm v.symm⟩
  · rintro ⟨b,v,rfl⟩
    exact (ballData g b v).1

def timed (s t : ℝ) := (t-s)^2 * (t+2*s) / 6

lemma timedData (s : ℝ) :
    Motion id (timed s) ∧ timed s s = 0 ∧ deriv (timed s) s = 0 := by
  have d (t : ℝ) : HasDerivAt (timed s) ((t^2-s^2)/2) t := by
    convert ((((hasDerivAt_id' t).sub_const s).pow 2).mul
      ((hasDerivAt_id' t).add_const (2*s))).div_const 6 using 1
    all_goals first | rfl | simp only [Pi.pow_apply]; ring
  have e : deriv (timed s) = fun t => (t^2-s^2)/2 := funext fun t => (d t).deriv
  refine ⟨⟨fun t => (d t).differentiableAt, ?_⟩, by simp [timed], by simp [e]⟩
  rw [e]
  intro t
  convert (((hasDerivAt_id' t).pow 2).sub_const (s^2)).div_const 2 using 1
  all_goals first | rfl | simp <;> ring

def starts (s : ℝ) (x : ℝ → ℝ) := Motion id x ∧ x s = 0 ∧ deriv x s = 0

theorem crossing :
    (∀ s : ℝ, ∃! x, starts s x) ∧
    (∀ x, starts 1 x → ∀ t, 1 < t → 0 < x t ∧ 0 < deriv (deriv x) t) ∧
    (∀ y, starts (-1) y → ∀ t, -1 < t → t < 2 → y t < 0) := by
  have h (s : ℝ) (x : ℝ → ℝ) (hx : starts s x) : x = timed s := by
    obtain ⟨hy,p,v⟩ := timedData s
    exact unique hx.1 hy (hx.2.1.trans p.symm) (hx.2.2.trans v.symm)
  refine ⟨fun s => ⟨timed s, timedData s, h s⟩, ?_, ?_⟩
  · intro x hx t ht
    constructor
    · rw [h 1 x hx, timed]
      have := sub_pos.mpr ht
      have : 0 < t := by linarith
      positivity
    · rw [(hx.1.2 t).deriv, id_eq]
      linarith
  · intro y hy t ht hu
    rw [h (-1) y hy, timed]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg
      (pow_pos (sub_pos.mpr ht) 2) (by linarith)) (by norm_num)

theorem twoPhotos (x₁ x₂ g T : ℝ) (hT : 0 < T) :
    ∃! v, x₁ + v*T - g*T^2/2 = x₂ := by
  refine ⟨(x₂-x₁+g*T^2/2)/T, ?_, ?_⟩
  · rw [div_mul_cancel₀ _ hT.ne']
    ring
  · intro w hw
    apply (eq_div_iff hT.ne').mpr
    linarith

theorem oneMeeting (x₀ g v w : ℝ) (h : v ≠ w) (t : ℝ) :
    ball g x₀ v t = ball g x₀ w t ↔ t = 0 := by
  simp only [ball, sub_left_inj, add_right_inj]
  rw [← sub_eq_zero, ← sub_mul, mul_eq_zero, or_iff_right (sub_ne_zero.mpr h)]


end
end Arche.Lessons.Astra.ClaimsDevPhysForceTwoPicturesBallInTheAir1.Throws
