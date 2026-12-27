import Mathlib

open Real Set MeasureTheory intervalIntegral
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaLaplaceAbelHillFromTimes1.Beta

theorem certificate {t : ℝ} (ht : 0 < t) :
    (∫ s in Ioo 0 t, 1 / √(s*(t-s))) = π := by
  let f := fun θ : ℝ => t * sin θ ^ 2
  let d := fun θ : ℝ => 2*t*sin θ*cos θ
  let g := fun s : ℝ => 1 / √(s*(t-s))
  have hp := Real.pi_div_two_pos
  have hd (θ : ℝ) (_ : θ ∈ Ioo (min 0 (π/2)) (max 0 (π/2))) :
      HasDerivAt f (d θ) θ := by
    convert! ((hasDerivAt_sin θ).pow 2).const_mul t using 1
    norm_num [d]
    ring
  have pos (θ : ℝ) (h : θ ∈ Ioo 0 (π/2)) : 0 < sin θ ∧ 0 < cos θ :=
    ⟨sin_pos_of_pos_of_lt_pi h.1 (by linarith [h.2]), cos_pos_of_mem_Ioo ⟨by linarith [h.1],h.2⟩⟩
  have hpos (θ : ℝ) (h : θ ∈ Ioo (min 0 (π/2)) (max 0 (π/2))) : 0 ≤ d θ := by
    rw [min_eq_left hp.le,max_eq_right hp.le] at h
    obtain ⟨hs,hc⟩ := pos θ h
    unfold d
    positivity
  have sub := integral_comp_mul_deriv_of_deriv_nonneg (g := g)
    (show ContinuousOn f _ from by unfold f; fun_prop) hd hpos
  rw [show f 0 = 0 by simp [f], show f (π/2) = t by simp [f],
    integral_of_le ht.le, integral_Ioc_eq_integral_Ioo,integral_of_le hp.le,
    integral_Ioc_eq_integral_Ioo] at sub
  change (∫ s in Ioo 0 t, g s) = π
  rw [← sub]
  calc
    _ = ∫ _ in Ioo (0:ℝ) (π/2), (2:ℝ) := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro θ h
      obtain ⟨hs,hc⟩ := pos θ h
      have e : f θ * (t-f θ) = (t*sin θ*cos θ)^2 := by
        unfold f
        rw [mul_pow (t*sin θ), cos_sq']
        ring
      simp only [Function.comp_apply,g,e,sqrt_sq (by positivity : 0 ≤ t*sin θ*cos θ),d]
      field_simp
    _ = π := by
      rw [← integral_Ioc_eq_integral_Ioo, ← integral_of_le hp.le,intervalIntegral.integral_const]
      simp

def s (r y : ℝ) := √(8*r*y)

private lemma split (r y : ℝ) (hr : 0 < r) : s r y = 2 * √2 * √r * √y := by
  unfold s
  rw [sqrt_mul (by positivity : 0 ≤ 8*r),sqrt_mul (by norm_num : (0:ℝ) ≤ 8),
    show (8:ℝ) = 2^2 * 2 by norm_num,sqrt_mul (by norm_num : (0:ℝ) ≤ 2^2),sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]

private lemma ds {r y : ℝ} (hr : 0 < r) (hy : 0 < y) :
    deriv (s r) y = √2 * √r / √y := by
  rw [show s r = fun z => 2*√2*√r*√z from funext fun z => split r z hr,
    ((hasDerivAt_sqrt hy.ne').const_mul (2*√2*√r)).deriv]
  ring

theorem valley {r a b g h : ℝ} (hr : 0 < r) (ha : 0 < a) (hb : 0 < b)
    (e : √a + √b = 2*√r) (hg : 0 < g) (hh : 0 < h) :
    (∀ y, s a y + s b y = 2*s r y) ∧
    2/√(2*g) * (∫ y in Ioo 0 h, (deriv (s a) y + deriv (s b) y)/√(h-y)) =
      4*π*√(r/g) := by
  constructor
  · intro y
    rw [split _ _ ha,split _ _ hb,split _ _ hr]
    linear_combination 2 * √2 * √y * e
  have eq : (∫ y in Ioo 0 h, (deriv (s a) y + deriv (s b) y)/√(h-y)) =
      ∫ y in Ioo 0 h, (2*√2*√r)*(1 / √(y*(h-y))) := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro y hy
    dsimp only
    rw [ds ha hy.1,ds hb hy.1,sqrt_mul hy.1.le, ← add_div, ← mul_add,e]
    ring
  rw [eq, MeasureTheory.integral_const_mul,certificate hh, sqrt_mul (by norm_num : (0:ℝ) ≤ 2),
    sqrt_div hr.le]
  field_simp <;> ring

end Arche.Lessons.Astra.ClaimsDevAnaLaplaceAbelHillFromTimes1.Beta
