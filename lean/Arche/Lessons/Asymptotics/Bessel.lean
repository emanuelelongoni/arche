import Mathlib
import Arche.Lessons.Asymptotics.StationaryPhase

open MeasureTheory Complex Filter Topology Set Asymptotics
open scoped Real

namespace Arche.Lessons.Asymptotics.Bessel
noncomputable section

open scoped ContDiff

def edge (t : ℝ) := Real.smoothTransition ((3*π/4-t)/(π/2))
def g₁ (t : ℝ) := edge t * edge (-t)
def g₂ (t : ℝ) := (1-edge t)*(1-edge (2*π-t))

lemma flat {t : ℝ} (h : t ≤ π/4) : edge t = 1 :=
  Real.smoothTransition.one_of_one_le ((le_div_iff₀ (by positivity : 0 < π/2)).2
    (by linarith))

lemma off {t : ℝ} (h : 3*π/4 ≤ t) : edge t = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
    (by linarith) (by positivity))

/-- x.ana.asymptotics.bessel.solution, step 1. Smooth cutoffs and their plateaus. -/
theorem cutoffs :
    ContDiff ℝ ∞ g₁ ∧ ContDiff ℝ ∞ g₂ ∧ (∀ t, g₁ (-t) = g₁ t) ∧
    (∀ t, |t| ≤ π/4 → g₁ t = 1) ∧ (∀ t, 3*π/4 ≤ |t| → g₁ t = 0) ∧
    (∀ t, |t-π| ≤ π/4 → g₂ t = 1) ∧ (∀ t, 3*π/4 ≤ |t-π| → g₂ t = 0) := by
  have he : ContDiff ℝ ∞ edge :=
    Real.smoothTransition.contDiff.comp (by fun_prop : ContDiff ℝ ∞ (fun t : ℝ => (3*π/4-t)/(π/2)))
  refine ⟨he.mul (he.comp contDiff_neg), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (contDiff_const.sub he).mul (contDiff_const.sub (he.comp (contDiff_const.sub contDiff_id)))
  · intro t
    simp [g₁, mul_comm]
  · intro t ht
    obtain ⟨h,k⟩ := abs_le.mp ht
    rw [g₁, flat k, flat (by linarith : -t ≤ π/4), one_mul]
  · intro t ht
    rcases le_abs.mp ht with h|h
    · simp [g₁, off h]
    · simp [g₁, off (by linarith : 3*π/4 ≤ -t)]
  · intro t ht
    obtain ⟨h,k⟩ := abs_le.mp ht
    simp [g₂, off (by linarith : 3*π/4 ≤ t), off (by linarith : 3*π/4 ≤ 2*π-t)]
  · intro t ht
    rcases le_abs.mp ht with h|h
    · simp [g₂, flat (by linarith : 2*π-t ≤ π/4)]
    · simp [g₂, flat (by linarith : t ≤ π/4)]

/-- x.ana.asymptotics.bessel.solution, step 1. Unwrap the even cutoff around zero. -/
theorem partition (t : ℝ) :
    (0 ≤ t → t ≤ π → g₂ t = 1-g₁ t) ∧
    (π ≤ t → t ≤ 2*π → g₂ t = 1-g₁ (t-2*π)) := by
  have := Real.pi_pos
  constructor
  · intro h k
    simp [g₂, g₁, flat (by linarith : -t ≤ π/4), off (by linarith : 3*π/4 ≤ 2*π-t)]
  · intro h k
    simp [g₂, g₁, flat (by linarith : t-2*π ≤ π/4), off (by linarith : 3*π/4 ≤ t),
      show -(t-2*π) = 2*π-t by ring]

/-- x.ana.asymptotics.bessel.solution, step 2. Locate both critical points. -/
theorem stationary (t : ℝ) :
    deriv Real.cos t = -Real.sin t ∧ deriv (deriv Real.cos) t = -Real.cos t ∧
    (|t| ≤ 3*π/4 → (deriv Real.cos t = 0 ↔ t = 0)) ∧
    (|t-π| ≤ 3*π/4 → (deriv Real.cos t = 0 ↔ t = π)) := by
  have := Real.pi_pos
  rw [Real.deriv_cos]
  refine ⟨rfl, ?_, ?_, ?_⟩
  · rw [show deriv Real.cos = -Real.sin from funext fun _ => Real.deriv_cos]
    exact (Real.hasDerivAt_sin t).neg.deriv
  · intro h
    obtain ⟨l,u⟩ := abs_le.mp h
    exact neg_eq_zero.trans (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith) (by linarith))
  · intro h
    obtain ⟨l,u⟩ := abs_le.mp h
    have e := Real.sin_eq_zero_iff_of_lt_of_lt (show -π < t-π by linarith) (by linarith)
    simpa [Real.sin_sub_pi, sub_eq_zero] using e

/-- The mean of the wave `e^{ir cos θ}` over the circle. -/
def J (r : ℝ) : ℂ := 1/(2*π) * ∫ θ in (0:ℝ)..2*π, exp (I*r*Real.cos θ)

/-- x.ana.asymptotics.bessel.solution, step 1. One period of the integrand, cut into two parts
that live on overlapping intervals. -/
theorem split (r : ℝ) : 2*π*J r =
    (∫ θ : ℝ, (g₁ θ : ℂ) * exp (I*r*Real.cos θ)) + ∫ θ : ℝ, (g₂ θ : ℂ) * exp (I*r*Real.cos θ) := by
  have hp := Real.pi_pos
  obtain ⟨c1, c2, -, -, z1, -, z2⟩ := cutoffs
  let f := fun θ : ℝ => exp (I*r*Real.cos θ)
  have cf : Continuous f := by unfold f; fun_prop
  have per (θ : ℝ) : f (θ + 2*π) = f θ := by simp only [f, Real.cos_add_two_pi]
  let u := fun θ : ℝ => (g₁ θ : ℂ) * f θ
  let v := fun θ : ℝ => (g₂ θ : ℂ) * f θ
  have cu : Continuous u := (continuous_ofReal.comp c1.continuous).mul cf
  have cv : Continuous v := (continuous_ofReal.comp c2.continuous).mul cf
  have iu (a b : ℝ) : IntervalIntegrable u volume a b := cu.intervalIntegrable a b
  have iv (a b : ℝ) : IntervalIntegrable v volume a b := cv.intervalIntegrable a b
  have hu : (∫ θ : ℝ, u θ) = ∫ θ in (-π)..π, u θ := by
    symm
    apply intervalIntegral.integral_eq_integral_of_support_subset
    intro θ hθ
    by_contra h
    apply hθ
    have : 3*π/4 ≤ |θ| := by
      by_contra! k
      obtain ⟨a, b⟩ := abs_lt.mp k
      exact h ⟨by linarith, by linarith⟩
    simp [u, z1 θ this]
  have hv : (∫ θ : ℝ, v θ) = ∫ θ in (0:ℝ)..2*π, v θ := by
    symm
    apply intervalIntegral.integral_eq_integral_of_support_subset
    intro θ hθ
    by_contra h
    apply hθ
    have : 3*π/4 ≤ |θ-π| := by
      by_contra! k
      obtain ⟨a, b⟩ := abs_lt.mp k
      exact h ⟨by linarith, by linarith⟩
    simp [v, z2 θ this]
  have shift : (∫ θ in (-π)..0, u θ) = ∫ θ in π..2*π, u (θ-2*π) := by
    rw [intervalIntegral.integral_comp_sub_right u (2*π)]
    congr 1 <;> ring
  have cs : Continuous fun θ => u (θ-2*π) := cu.comp (continuous_id.sub continuous_const)
  have left : (∫ θ in (0:ℝ)..π, f θ) = (∫ θ in (0:ℝ)..π, u θ) + ∫ θ in (0:ℝ)..π, v θ := by
    rw [← intervalIntegral.integral_add (iu _ _) (iv _ _)]
    apply intervalIntegral.integral_congr
    intro θ hθ
    rw [uIcc_of_le hp.le] at hθ
    simp only [u, v, (partition θ).1 hθ.1 hθ.2]
    push_cast; ring
  have right : (∫ θ in π..2*π, f θ) = (∫ θ in π..2*π, u (θ-2*π)) + ∫ θ in π..2*π, v θ := by
    rw [← intervalIntegral.integral_add (cs.intervalIntegrable _ _) (iv _ _)]
    apply intervalIntegral.integral_congr
    intro θ hθ
    rw [uIcc_of_le (by linarith)] at hθ
    have e : f (θ-2*π) = f θ := by rw [← per (θ-2*π), sub_add_cancel]
    simp only [u, v, (partition θ).2 hθ.1 hθ.2, e]
    push_cast; ring
  have whole : 2*π*J r = ∫ θ in (0:ℝ)..2*π, f θ := by
    have : (π:ℂ) ≠ 0 := ofReal_ne_zero.mpr hp.ne'
    unfold J f
    field_simp
  change 2*π*J r = (∫ θ : ℝ, u θ) + ∫ θ : ℝ, v θ
  rw [whole, hu, hv,
    ← intervalIntegral.integral_add_adjacent_intervals (cf.intervalIntegrable 0 π) (cf.intervalIntegrable π (2*π)),
    ← intervalIntegral.integral_add_adjacent_intervals (iu (-π) 0) (iu 0 π),
    ← intervalIntegral.integral_add_adjacent_intervals (iv 0 π) (iv π (2*π)), left, right, shift]
  ring

/-- x.ana.asymptotics.bessel.solution, step 2. Combine the two phases. -/
theorem pair (r : ℝ) :
    exp (I*r-I*π/4) + exp (-I*r+I*π/4) = 2*↑(Real.cos (r-π/4)) := by
  rw [ofReal_cos, Complex.cos]
  push_cast
  ring_nf

/-- x.ana.asymptotics.bessel.solution. The two contributions of the certified theorem
on stationary phase add up to a cosine. -/
theorem bessel : (fun r : ℝ => J r - √(2/(π*r)) * Real.cos (r-π/4)) =O[atTop] (fun r => 1/r) := by
  have hp := Real.pi_pos
  obtain ⟨c1, c2, -, one1, z1, one2, z2⟩ := cutoffs
  have sc : ContDiff ℝ ∞ Real.cos := Real.contDiff_cos
  have first := (StationaryPhase.stationaryPhase (A := -(3*π/4)) (B := 3*π/4) sc
    (ofRealCLM.contDiff.comp c1) (fun t ht => by
      have : 3*π/4 ≤ |t| := by
        by_contra! k; exact ht (abs_le.mp k.le)
      simp [z1 t this])).1 0 ⟨by linarith, by linarith⟩
    (fun t ht => (stationary t).2.2.1 (abs_le.mpr ht)) (by rw [(stationary 0).2.1]; simp)
  have second := (StationaryPhase.stationaryPhase (A := π-3*π/4) (B := π+3*π/4) sc
    (ofRealCLM.contDiff.comp c2) (fun t ht => by
      have : 3*π/4 ≤ |t-π| := by
        by_contra! k
        obtain ⟨a, b⟩ := abs_lt.mp k
        exact ht ⟨by linarith, by linarith⟩
      simp [z2 t this])).1 π ⟨by linarith, by linarith⟩
    (fun t ht => (stationary t).2.2.2 (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩))
    (by rw [(stationary π).2.1]; simp)
  rw [(stationary 0).2.1] at first
  rw [(stationary π).2.1] at second
  have v1 : g₁ 0 = 1 := one1 0 (by simp; positivity)
  have v2 : g₂ π = 1 := one2 π (by simp; positivity)
  have sum := (first.add second).const_mul_left (1/(2*(π:ℂ)))
  refine sum.congr' ?_ (Eventually.of_forall fun _ => rfl)
  filter_upwards [eventually_gt_atTop 0] with r hr
  have hc : (π:ℂ) ≠ 0 := ofReal_ne_zero.mpr hp.ne'
  have rt : √(2*π/r) = π * √(2/(π*r)) := by
    rw [← Real.sqrt_sq hp.le, ← Real.sqrt_mul (by positivity), Real.sqrt_sq hp.le]
    congr 1; field_simp
  have e := split r
  have pr := pair r
  have J' : J r = 1/(2*(π:ℂ)) * (2*π*J r) := by field_simp
  simp only [Function.comp_apply, ofRealCLM_apply, v1, v2, Real.cos_zero, Real.cos_pi, neg_neg,
    abs_neg, abs_one, mul_one, Real.sign_one, Real.sign_neg, ofReal_one, ofReal_neg, one_mul, rt]
  rw [J', e, ofReal_mul]
  have p1 : exp (I*r + -1*I*π/4) = exp (I*r-I*π/4) := by congr 1; ring
  have p2 : exp (I*r*(-1) + I*π/4) = exp (-I*r+I*π/4) := by congr 1; ring
  rw [← p1, ← p2] at pr
  have hi : (π:ℂ)*(π:ℂ)⁻¹ = 1 := mul_inv_cancel₀ hc
  linear_combination (-(√(2/(π*r)) : ℂ)/2) * pr - (√(2/(π*r)) : ℂ)/2 *
    (exp (I*r + -1*I*π/4) + exp (I*r*(-1) + I*π/4)) * hi

end
end Arche.Lessons.Asymptotics.Bessel

