import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open Real MeasureTheory

namespace Arche.Lessons.Astra.ClaimsDevAnaSphereOneFactorHalfAGlobe2.GreatCircles

noncomputable section

abbrev Point := ℝ × ℝ × ℝ

def dot (u v : Point) : ℝ := u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2

structure Frame where
  u : Point
  v : Point
  uu : dot u u = 1
  vv : dot v v = 1
  uv : dot u v = 0

def point (B : Frame) (t : ℝ) : Point :=
  (B.u.1 * cos t + B.v.1 * sin t, B.u.2.1 * cos t + B.v.2.1 * sin t,
    B.u.2.2 * cos t + B.v.2.2 * sin t)

theorem point_dot_self (B : Frame) (t : ℝ) : dot (point B t) (point B t) = 1 := by
  have uu := B.uu
  have vv := B.vv
  have uv := B.uv
  have ht := sin_sq_add_cos_sq t
  dsimp [dot, point] at *
  linear_combination cos t ^ 2 * uu + sin t ^ 2 * vv + 2 * cos t * sin t * uv + ht

def average (B : Frame) (f : Point → ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..(2 * π), f (point B t)) / (2 * π)

private theorem continuous_point (B : Frame) : Continuous (point B) := by
  unfold point
  fun_prop

private theorem average_odd (B : Frame) {f : Point → ℝ} (hc : Continuous f)
    (odd : ∀ x : Point, f (-x) = -f x) : average B f = 0 := by
  let g (t : ℝ) := f (point B t)
  have periodic_neg (t : ℝ) : g (t + π) = -g t := by
    have e : point B (t + π) = -point B t := by
      simp only [point, cos_add_pi, sin_add_pi, Prod.neg_mk, mul_neg, ← neg_add]
    exact (congrArg f e).trans (odd _)
  have gc : Continuous g := hc.comp (continuous_point B)
  have hs : (∫ t in π..(2 * π), g t) = -(∫ t in (0 : ℝ)..π, g t) := by
    simpa [periodic_neg, intervalIntegral.integral_neg, two_mul] using
      (intervalIntegral.integral_comp_add_right (a := 0) (b := π) g π).symm
  have hi := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (gc.intervalIntegrable (0 : ℝ) π) (gc.intervalIntegrable π (2 * π))
  rw [hs, add_neg_cancel] at hi
  change (∫ t in (0 : ℝ)..(2 * π), g t) / (2 * π) = 0
  rw [← hi, zero_div]

def affineOdd (p : Point) : ℝ := p.1 + 2 * p.2.1
def xy (p : Point) : ℝ := p.1 * p.2.1
def xyz (p : Point) : ℝ := p.1 * p.2.1 * p.2.2
def cubicOdd (p : Point) : ℝ := p.2.2 ^ 3 - p.2.2
def heightPattern (p : Point) : ℝ := 3 * p.2.2 ^ 2 - 1

private theorem integral_full_cos_sq :
    (∫ t in (0 : ℝ)..(2 * π), cos t ^ 2) = π := by
  rw [integral_cos_sq]
  simp [Real.sin_two_pi]

def equator : Frame :=
  ⟨(1,0,0), (0,1,0), by norm_num [dot], by norm_num [dot], by norm_num [dot]⟩

def meridian (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) : Frame :=
  ⟨(0,0,1), (a,b,0), by norm_num [dot], by simpa [dot, pow_two] using h, by norm_num [dot]⟩

theorem two_circles :
    average equator heightPattern = -1 ∧
    ∀ a b (h : a ^ 2 + b ^ 2 = 1), average (meridian a b h) heightPattern = 1 / 2 := by
  have hn : (2 * π : ℝ) ≠ 0 := by positivity
  constructor
  · simp [average, equator, point, heightPattern, intervalIntegral.integral_const, hn]
  · intro a b h
    have he : (fun t => heightPattern (point (meridian a b h) t)) =
        fun t => 3 * cos t ^ 2 - 1 := by
      funext t
      simp [heightPattern, point, meridian]
    rw [average, he, intervalIntegral.integral_sub
      (by exact (continuous_const.mul (continuous_cos.pow 2)).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const_mul,
      integral_full_cos_sq, intervalIntegral.integral_const]
    simp
    field_simp
    ring

private def diagonal : Frame where
  u := (Real.sqrt 2 / 2, Real.sqrt 2 / 2, 0)
  v := (0,0,1)
  uu := by
    have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    dsimp [dot]
    nlinarith
  vv := by norm_num [dot]
  uv := by norm_num [dot]

private theorem diagonal_average : average diagonal xy = 1 / 4 := by
  have he : (fun t => xy (point diagonal t)) = fun t => (1 / 2 : ℝ) * cos t ^ 2 := by
    funext t
    have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    simp [xy, point, diagonal]
    linear_combination cos t ^ 2 / 4 * h
  rw [average, he, intervalIntegral.integral_const_mul, integral_full_cos_sq]
  field_simp
  norm_num

theorem hidden_from_circles :
    (∀ B : Frame, average B affineOdd = 0) ∧
    ¬ (∀ B : Frame, average B xy = 0) ∧
    (∀ B : Frame, average B xyz = 0) ∧
    (∀ B : Frame, average B cubicOdd = 0) := by
  refine ⟨fun B => average_odd B (by unfold affineOdd; fun_prop) ?_, ?_,
    fun B => average_odd B (by unfold xyz; fun_prop) ?_,
    fun B => average_odd B (by unfold cubicOdd; fun_prop) ?_⟩
  · intro p
    simp [affineOdd]
    ring
  · intro h
    have e := h diagonal
    rw [diagonal_average] at e
    norm_num at e
  · intro p
    simp [xyz]
  · intro p
    simp [cubicOdd]
    ring

end

end Arche.Lessons.Astra.ClaimsDevAnaSphereOneFactorHalfAGlobe2.GreatCircles
