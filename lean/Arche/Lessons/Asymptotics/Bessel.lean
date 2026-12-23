import Mathlib

open MeasureTheory Complex Filter Topology Set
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

/-- x.ana.asymptotics.bessel.solution, step 2. Combine the two phases. -/
theorem pair (r : ℝ) :
    exp (I*r-I*π/4) + exp (-I*r+I*π/4) = 2*↑(Real.cos (r-π/4)) := by
  rw [ofReal_cos, Complex.cos]
  push_cast
  ring_nf

end
end Arche.Lessons.Asymptotics.Bessel

