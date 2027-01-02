import Arche.Lessons.Next.N10Roads.Oval
import Arche.Lessons.Next.N10Roads.OwnLane

set_option autoImplicit false

/-! Certificate for `geo.roads.six-vertices.proof`. -/

open Real MeasureTheory Set
noncomputable section
namespace Arche.Lessons.Next.N10Roads.SixVertices
open SharedB Closing Oval OwnLane

variable {ϱ : ℝ → ℝ}

/-- If `g` changes its sign after `π` and `k` has the period `π`, the parts of the integral of `g k`
from `0` to `π` and from `π` to `2π` cancel. -/
theorem cancel {g k : ℝ → ℝ} (cg : Continuous g) (ck : Continuous k)
    (hg : ∀ θ, g (θ + π) = -g θ) (hk : ∀ θ, k (θ + π) = k θ) :
    (∫ t in (0 : ℝ)..2 * π, g t * k t) = 0 := by
  have i (a b : ℝ) : IntervalIntegrable (fun t => g t * k t) volume a b :=
    (cg.mul ck).intervalIntegrable a b
  have e : (∫ t in π..2 * π, g t * k t) = -∫ t in (0 : ℝ)..π, g t * k t := by
    have := intervalIntegral.integral_comp_add_right (a := 0) (b := π) (fun t => g t * k t) π
    rw [zero_add, ← two_mul] at this
    rw [← this, ← intervalIntegral.integral_neg]
    simp only [hg, hk, neg_mul]
  rw [← intervalIntegral.integral_add_adjacent_intervals (i 0 π) (i π (2 * π)), e, add_neg_cancel]

/-- By `geo.roads.own-lane` (c) the slope of the radius changes its sign after `π`. -/
theorem slope_pi (h : ContDiff ℝ 1 ϱ) {w₀ : ℝ} (hw : ∀ θ, ϱ θ + ϱ (θ + π) = w₀) (θ : ℝ) :
    deriv ϱ (θ + π) = -deriv ϱ θ := by
  have d (t : ℝ) : HasDerivAt ϱ (deriv ϱ t) t := (h.differentiable one_ne_zero t).hasDerivAt
  have := ((d θ).add ((d (θ + π)).comp_add_const θ π)).deriv
  rw [show (ϱ + fun x => ϱ (x + π)) = fun _ => w₀ from funext hw, deriv_const] at this
  linarith

/-- `geo.roads.six-vertices.proof`. For a closed road of constant width whose radius of curvature
`ϱ > 0` is continuously differentiable and not constant there are six points
`θ₁ < ⋯ < θ₆ < θ₁ + 2π` at which `ϱ'` is not `0` and has alternating signs. -/
theorem six_vertices (h : ContDiff ℝ 1 ϱ) (pos : ∀ t, 0 < ϱ t)
    (per : Function.Periodic ϱ (2 * π)) (nc : ∃ a b, ϱ a ≠ ϱ b)
    (cl : Function.Periodic (road ϱ) (2 * π)) (cw : ∃ w₀, ∀ θ, width (hull ϱ) θ = w₀) :
    ∃ θ : Fin 6 → ℝ, StrictMono θ ∧ θ 5 < θ 0 + 2 * π ∧ (∀ i, deriv ϱ (θ i) ≠ 0) ∧
      ∀ i : Fin 5, deriv ϱ (θ i.castSucc) * deriv ϱ (θ i.succ) < 0 := by
  obtain ⟨w₀, hw⟩ := cw
  have hs := (((own_lane h.continuous pos cl).2.2 w₀).1.out 1 2).1 hw
  have cd : Continuous (deriv ϱ) := h.continuous_deriv le_rfl
  obtain ⟨o, oc, os⟩ := slope_perp h per cl
  obtain ⟨θ, nz, alt, last⟩ := changes cd (slope_periodic per) (slope_ne h nc) 2 (by
    intro k hk
    interval_cases k
    · simpa using o
    · simpa using ⟨oc, os⟩
    · have t (θ : ℝ) : 2 * (θ + π) = 2 * θ + 2 * π := by ring
      exact ⟨cancel cd (by fun_prop) (slope_pi h hs) fun θ => by simp [t],
        cancel cd (by fun_prop) (slope_pi h hs) fun θ => by simp [t]⟩)
  refine ⟨fun i => θ i, Fin.strictMono_iff_lt_succ.2 fun i => ?_, last, fun i => nz i i.2,
    fun i => ?_⟩
  · exact (alt i (by have := i.2; omega)).1
  · exact (alt i (by have := i.2; omega)).2

end Arche.Lessons.Next.N10Roads.SixVertices
