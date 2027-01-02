import Arche.Lessons.Next.N10Roads.Closing
import Mathlib.Analysis.Convex.Hull

set_option autoImplicit false

/-! Certificate for `geo.roads.own-lane.proof`. -/

open Real MeasureTheory Set
noncomputable section
namespace Arche.Lessons.Next.N10Roads.OwnLane
open SharedB Closing

variable {ϱ : ℝ → ℝ}

/-- The convex hull of the points of the road. -/
def hull (ϱ : ℝ → ℝ) : Set ℂ := convexHull ℝ (range (road ϱ))

/-- The values of `⟨x, N(θ)⟩` for `x ∈ K`. -/
def heights (K : Set ℂ) (θ : ℝ) : Set ℝ := (fun x => dot x (N θ)) '' K

/-- The width of `K` in the direction `N(θ)`: the greatest minus the smallest value of
`⟨x, N(θ)⟩`. -/
def width (K : Set ℂ) (θ : ℝ) : ℝ := sSup (heights K θ) - sInf (heights K θ)

theorem dot_sub (x y z : ℂ) : dot (x - y) z = dot x z - dot y z := by simp [dot]; ring
theorem dot_neg (x y : ℂ) : dot x (-y) = -dot x y := by simp [dot]; ring

/-- On the hull the extreme values are the same: a lower bound on the curve is one on the hull. -/
theorem hull_ge {S : Set ℂ} {n : ℂ} {m : ℝ} (h : ∀ x ∈ S, m ≤ dot x n) :
    ∀ x ∈ convexHull ℝ S, m ≤ dot x n := by
  refine convexHull_min (t := {x | m ≤ dot x n}) h ?_
  intro x hx y hy a b ha hb hab
  simp only [mem_ofPred_eq] at *
  have e : dot (a • x + b • y) n = a * dot x n + b * dot y n := by simp [dot]; ring
  have k : m = a * m + b * m := by rw [← add_mul, hab, one_mul]
  rw [e]
  linarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb]

theorem least (c : Continuous ϱ) (pos : ∀ t, 0 < ϱ t) (cl : Function.Periodic (road ϱ) (2 * π))
    (θ : ℝ) : IsLeast (heights (hull ϱ) θ) (dot (road ϱ θ) (N θ)) := by
  refine ⟨⟨_, subset_convexHull ℝ _ ⟨θ, rfl⟩, rfl⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  refine hull_ge ?_ x hx
  rintro _ ⟨t, rfl⟩
  have := (left c pos cl θ t).1
  rw [dot_sub] at this
  linarith

theorem greatest (c : Continuous ϱ) (pos : ∀ t, 0 < ϱ t)
    (cl : Function.Periodic (road ϱ) (2 * π)) (θ : ℝ) :
    IsGreatest (heights (hull ϱ) θ) (dot (road ϱ (θ + π)) (N θ)) := by
  refine ⟨⟨_, subset_convexHull ℝ _ ⟨θ + π, rfl⟩, rfl⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have := (least c pos cl (θ + π)).2 ⟨x, hx, rfl⟩
  simp only [N_pi, dot_neg] at this
  linarith

/-- The way across. -/
def D (ϱ : ℝ → ℝ) (θ : ℝ) : ℂ := road ϱ (θ + π) - road ϱ θ

/-- Step 1: `w = ⟨D, N⟩`. -/
theorem width_eq (c : Continuous ϱ) (pos : ∀ t, 0 < ϱ t)
    (cl : Function.Periodic (road ϱ) (2 * π)) (θ : ℝ) :
    width (hull ϱ) θ = dot (D ϱ θ) (N θ) := by
  rw [width, (greatest c pos cl θ).csSup_eq, (least c pos cl θ).csInf_eq, D, dot_sub]

theorem hasDerivAt_N (θ : ℝ) : HasDerivAt N (-T θ) θ := by
  have h := (hasDerivAt_T θ).const_mul Complex.I
  rw [show N = fun θ => Complex.I * T θ from funext N_eq]
  refine h.congr_deriv ?_
  rw [N_eq, ← mul_assoc, Complex.I_mul_I, neg_one_mul]

/-- `D' = -(ϱ(θ) + ϱ(θ + π)) T`. -/
theorem hasDerivAt_D (c : Continuous ϱ) (θ : ℝ) :
    HasDerivAt (D ϱ) (-(ϱ θ + ϱ (θ + π)) • T θ) θ := by
  refine (((hasDerivAt_road c (θ + π)).comp_add_const θ π).sub (hasDerivAt_road c θ)).congr_deriv ?_
  rw [T_pi]
  module

theorem dots (θ : ℝ) : dot (T θ) (T θ) = 1 ∧ dot (T θ) (N θ) = 0 := by
  simp only [dot, T, N]
  exact ⟨by linarith [sin_sq_add_cos_sq θ], by ring⟩

theorem dot_smul_left (a : ℝ) (x y : ℂ) : dot (a • x) y = a * dot x y := by simp [dot]; ring

/-- `w' = -⟨D, T⟩`. -/
theorem width_deriv (c : Continuous ϱ) (pos : ∀ t, 0 < ϱ t)
    (cl : Function.Periodic (road ϱ) (2 * π)) (θ : ℝ) :
    HasDerivAt (width (hull ϱ)) (-dot (D ϱ θ) (T θ)) θ := by
  rw [funext (width_eq c pos cl)]
  refine (hasDerivAt_dot (hasDerivAt_D c θ) (hasDerivAt_N θ)).congr_deriv ?_
  rw [dot_smul_left, (dots θ).2, dot_neg, mul_zero, zero_add]

/-- `w'' = ϱ(θ) + ϱ(θ + π) - ⟨D, N⟩`. -/
theorem width_deriv₂ (c : Continuous ϱ) (θ : ℝ) :
    HasDerivAt (fun θ => -dot (D ϱ θ) (T θ)) (ϱ θ + ϱ (θ + π) - dot (D ϱ θ) (N θ)) θ := by
  refine (hasDerivAt_dot (hasDerivAt_D c θ) (hasDerivAt_T θ)).neg.congr_deriv ?_
  rw [dot_smul_left, (dots θ).1]
  ring

/-- Step 2. -/
theorem length_eq (c : Continuous ϱ) (pos : ∀ t, 0 < ϱ t)
    (cl : Function.Periodic (road ϱ) (2 * π)) :
    length (road ϱ) 0 (2 * π) = ∫ θ in (0 : ℝ)..π, width (hull ϱ) θ := by
  have i (a b : ℝ) : IntervalIntegrable ϱ volume a b := c.intervalIntegrable a b
  have cw : Continuous (width (hull ϱ)) :=
    continuous_iff_continuousAt.2 fun θ => (width_deriv c pos cl θ).continuousAt
  have c2 : Continuous fun θ => ϱ θ + ϱ (θ + π) - width (hull ϱ) θ := by fun_prop
  have e₁ : (∫ θ in (0 : ℝ)..2 * π, ϱ θ) = ∫ θ in (0 : ℝ)..π, (ϱ θ + ϱ (θ + π)) := by
    rw [intervalIntegral.integral_add (i _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_comp_add_right, zero_add, ← two_mul,
      intervalIntegral.integral_add_adjacent_intervals (i _ _) (i _ _)]
  -- `w'` has the period `π`, so the integral of `w''` is `0`
  have e₂ : (∫ θ in (0 : ℝ)..π, (ϱ θ + ϱ (θ + π) - width (hull ϱ) θ)) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun θ _ => (width_deriv₂ c θ).congr_deriv (by rw [width_eq c pos cl]))
      (c2.intervalIntegrable _ _)]
    have t : T π = -T 0 := by simpa using T_pi 0
    have d : D ϱ π = -D ϱ 0 := by
      have := cl 0
      rw [zero_add] at this
      simp only [D, zero_add, ← two_mul, this, neg_sub]
    rw [t, d]
    simp [dot]
  rw [length_road c pos, e₁, ← sub_eq_zero, ← intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (by fun_prop) _ _) (cw.intervalIntegrable _ _), e₂]

/-- The solutions of `g'' + g = 0`. -/
theorem oscillation {g g' : ℝ → ℝ} (h : ∀ x, HasDerivAt g (g' x) x)
    (h' : ∀ x, HasDerivAt g' (-g x) x) : ∃ p q, ∀ x, g x = p * cos x + q * sin x := by
  have a (x : ℝ) : HasDerivAt (fun x => g x * cos x - g' x * sin x) 0 x :=
    (((h x).mul (hasDerivAt_cos x)).sub ((h' x).mul (hasDerivAt_sin x))).congr_deriv (by ring)
  have b (x : ℝ) : HasDerivAt (fun x => g x * sin x + g' x * cos x) 0 x :=
    (((h x).mul (hasDerivAt_sin x)).add ((h' x).mul (hasDerivAt_cos x))).congr_deriv (by ring)
  refine ⟨g 0, g' 0, fun x => ?_⟩
  have ea := is_const_of_deriv_eq_zero (fun x => (a x).differentiableAt) (fun x => (a x).deriv) x 0
  have eb := is_const_of_deriv_eq_zero (fun x => (b x).differentiableAt) (fun x => (b x).deriv) x 0
  simp only [cos_zero, sin_zero, mul_one, mul_zero, sub_zero, zero_add] at ea eb
  linear_combination cos x * ea + sin x * eb - g x * sin_sq_add_cos_sq x

/-- `geo.roads.own-lane.proof`. Let `ϱ > 0` be continuous with the period `2π`, let its road be
closed, let `K` be the convex hull of the road and `w` its width. (a) The extreme values of
`⟨x, N(θ)⟩` on `K` are taken at `γ(θ)` and `γ(θ + π)`; the formula for `w`; `w` is twice
differentiable and `w'' + w = ϱ(θ) + ϱ(θ + π)`. (b) The length is the integral of the width.
(c) The three descriptions of constant width, and the length. That `ϱ` has the period `2π` is not
used, because it follows from the period of the road. -/
theorem own_lane (c : Continuous ϱ) (pos : ∀ t, 0 < ϱ t)
    (cl : Function.Periodic (road ϱ) (2 * π)) :
    (∀ θ, IsLeast (heights (hull ϱ) θ) (dot (road ϱ θ) (N θ)) ∧
      IsGreatest (heights (hull ϱ) θ) (dot (road ϱ (θ + π)) (N θ)) ∧
      width (hull ϱ) θ = dot (road ϱ (θ + π) - road ϱ θ) (N θ) ∧
      DifferentiableAt ℝ (width (hull ϱ)) θ ∧ DifferentiableAt ℝ (deriv (width (hull ϱ))) θ ∧
      deriv (deriv (width (hull ϱ))) θ + width (hull ϱ) θ = ϱ θ + ϱ (θ + π)) ∧
    length (road ϱ) 0 (2 * π) = (∫ θ in (0 : ℝ)..π, width (hull ϱ) θ) ∧
    ∀ w₀ : ℝ,
      List.TFAE [∀ θ, width (hull ϱ) θ = w₀, ∀ θ, ϱ θ + ϱ (θ + π) = w₀,
        ∀ θ, road ϱ (θ + π) = road ϱ θ + w₀ • N θ] ∧
      ((∀ θ, width (hull ϱ) θ = w₀) → length (road ϱ) 0 (2 * π) = π * w₀) := by
  have d₁ := width_deriv c pos cl
  have e₁ : deriv (width (hull ϱ)) = fun θ => -dot (D ϱ θ) (T θ) := funext fun θ => (d₁ θ).deriv
  have wper (θ : ℝ) : width (hull ϱ) (θ + π) = width (hull ϱ) θ := by
    rw [width_eq c pos cl, width_eq c pos cl, N_pi, dot_neg, D, D, add_assoc, ← two_mul, cl θ,
      dot_sub, dot_sub]
    ring
  refine ⟨fun θ => ⟨least c pos cl θ, greatest c pos cl θ, width_eq c pos cl θ,
    (d₁ θ).differentiableAt, ?_, ?_⟩, length_eq c pos cl, fun w₀ => ⟨?_, fun h => ?_⟩⟩
  · rw [e₁]
    exact (width_deriv₂ c θ).differentiableAt
  · rw [e₁, (width_deriv₂ c θ).deriv, width_eq c pos cl]
    ring
  · have r13 (h : ∀ θ, width (hull ϱ) θ = w₀) (θ : ℝ) :
        ϱ θ + ϱ (θ + π) = w₀ ∧ road ϱ (θ + π) = road ϱ θ + w₀ • N θ := by
      have ew : width (hull ϱ) = fun _ => w₀ := funext h
      have z (x : ℝ) : -dot (D ϱ x) (T x) = 0 := by
        rw [← (d₁ x).deriv, ew, deriv_const]
      constructor
      · have z₂ := (width_deriv₂ c θ).deriv
        rw [funext z, deriv_const, ← width_eq c pos cl, h] at z₂
        linarith
      · have h₁ := z θ
        have h₂ := h θ
        rw [width_eq c pos cl] at h₂
        have k := sin_sq_add_cos_sq θ
        have : D ϱ θ = w₀ • N θ := by
          simp only [dot, T, N] at h₁ h₂
          apply Complex.ext <;> simp only [N, Complex.smul_re, Complex.smul_im, smul_eq_mul]
          · linear_combination (-cos θ) * h₁ - sin θ * h₂ - (D ϱ θ).re * k
          · linear_combination (-sin θ) * h₁ + cos θ * h₂ - (D ϱ θ).im * k
        rw [← this, D]
        ring
    tfae_have 1 → 2 := fun h θ => (r13 h θ).1
    tfae_have 1 → 3 := fun h θ => (r13 h θ).2
    tfae_have 3 → 1 := by
      intro h θ
      rw [width_eq c pos cl, D, h θ, add_sub_cancel_left, dot_smul_left]
      simp only [dot, N]
      linear_combination w₀ * sin_sq_add_cos_sq θ
    tfae_have 2 → 1 := by
      intro h
      obtain ⟨p, q, hg⟩ := oscillation (g := fun θ => width (hull ϱ) θ - w₀)
        (fun θ => (d₁ θ).sub_const w₀) (fun θ => (width_deriv₂ c θ).congr_deriv (by
          rw [h, ← width_eq c pos cl]; ring))
      intro θ
      have h₁ := hg θ
      have h₂ := hg (θ + π)
      simp only [wper, cos_add_pi, sin_add_pi] at h₁ h₂
      linarith
    tfae_finish
  · rw [length_eq c pos cl]
    simp [h]

end Arche.Lessons.Next.N10Roads.OwnLane
