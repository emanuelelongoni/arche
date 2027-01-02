import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaOdeExponentialBallOnTheIce1.Rooms

open Real Filter Topology

noncomputable section

def X (t : ℝ) := 10 * exp (-t) + 10 * exp (-3*t)
def Y (t : ℝ) := 10 * exp (-t) - 10 * exp (-3*t)

def solves (x y : ℝ → ℝ) :=
  x 0 = 20 ∧ y 0 = 0 ∧ ∀ t, HasDerivAt x (-2*x t + y t) t ∧
    HasDerivAt y (x t - 2*y t) t

lemma slope (c t : ℝ) : HasDerivAt (fun s => exp (c*s)) (exp (c*t)*c) t := by
  simpa using ((hasDerivAt_id' t).const_mul c).exp

lemma solution : solves X Y := by
  refine ⟨by norm_num [X],by norm_num [Y],fun t => ?_⟩
  have h := ((hasDerivAt_id' t).neg.exp).const_mul (10 : ℝ)
  have k := (slope (-3) t).const_mul (10 : ℝ)
  constructor
  · convert h.add k using 1
    · rfl
    · unfold X Y; simp only [Pi.neg_apply]; ring
  · convert h.sub k using 1
    · rfl
    · unfold X Y; simp only [Pi.neg_apply]; ring

lemma decay (u : ℝ → ℝ) (c : ℝ) (du : ∀ t, HasDerivAt u (-c * u t) t) (t : ℝ) :
    u t = u 0 * exp (-c*t) := by
  have d (s : ℝ) : HasDerivAt (fun v => u v * exp (c*v)) 0 s := by
    convert (du s).mul (slope c s) using 1
    ring
  have h := is_const_of_deriv_eq_zero (fun s => (d s).differentiableAt)
    (fun s => (d s).deriv) t 0
  simp only [mul_zero, exp_zero, mul_one] at h
  rw [neg_mul,exp_neg,← h,mul_assoc,mul_inv_cancel₀ (Real.exp_ne_zero _),mul_one]

lemma unique {x y : ℝ → ℝ} (h : solves x y) : x = X ∧ y = Y := by
  obtain ⟨hx,hy,d⟩ := h
  have add (s) : HasDerivAt (fun t => x t + y t) (-(1 : ℝ)*(x s+y s)) s := by
    convert (d s).1.add (d s).2 using 1; ring
  have sub (s) : HasDerivAt (fun t => x t - y t) (-(3 : ℝ)*(x s-y s)) s := by
    convert (d s).1.sub (d s).2 using 1; ring
  constructor <;> funext t <;>
    have a := decay _ _ add t <;>
    have b := decay _ _ sub t <;>
    simp only [hx,hy,neg_one_mul,add_zero,sub_zero] at a b <;>
    simp only [X,Y] <;> linarith

lemma limit (c : ℝ) (hc : 0 < c) :
    Tendsto (fun t => 10 * exp (-c*t)) atTop (𝓝 0) := by
  simpa [neg_mul] using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_id.const_mul_atTop hc)).const_mul (10 : ℝ)

theorem certificate :
    (∀ x y : ℝ → ℝ, solves x y ↔ x = X ∧ y = Y) ∧
    (∀ t, (X t + Y t)/2 = 10 * exp (-t) ∧ X t - Y t = 20 * exp (-3*t)) ∧
    Tendsto X atTop (𝓝 0) ∧ Tendsto Y atTop (𝓝 0) ∧
    Tendsto (fun t => (X t - Y t) / ((X t + Y t)/2)) atTop (𝓝 0) := by
  have a : Tendsto (fun t => 10 * exp (-t)) atTop (𝓝 0) := by simpa using limit 1 one_pos
  have b := limit 3 (by norm_num)
  refine ⟨fun x y => ⟨unique,by rintro ⟨rfl,rfl⟩; exact solution⟩,
    fun t => by unfold X Y; constructor <;> ring,?_,?_,?_⟩
  · unfold X; simpa using a.add b
  · unfold Y; simpa using a.sub b
  · have h (t : ℝ) : (X t - Y t) / ((X t + Y t)/2) = 2 * exp (-(2*t)) := by
      rw [show -(2*t) = -3*t - (-t) by ring,Real.exp_sub]
      unfold X Y
      field_simp
      ring
    simp_rw [h]
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2))).const_mul (2 : ℝ)
end
end Arche.Lessons.Astra.ClaimsDevAnaOdeExponentialBallOnTheIce1.Rooms
