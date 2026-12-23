import Mathlib

open MeasureTheory Complex Filter Topology Set
open scoped Real

namespace Arche.Lessons.Asymptotics.Airy
noncomputable section

def phase (x z : ℂ) := z^3/3-x*z

/-- ana.asymptotics.airy.proof, step 1. Vertical line with complex parameter. -/
theorem vertical (c y : ℝ) (x : ℂ) :
    (phase x (c+y*I)).re = c^3/3-c*y^2-x.re*c+x.im*y := by
  simp [phase, pow_succ, div_eq_mul_inv]
  ring

/-- ana.asymptotics.airy.proof, step 2. Positive saddle with x = a². -/
theorem positivePath (a y : ℝ) :
    phase ((a : ℂ)^2) (a+y*I) =
      -2*(a : ℂ)^3/3-a*y^2-I*y^3/3 := by
  apply Complex.ext <;> simp [phase, pow_succ, div_eq_mul_inv] <;> ring

def scaled (s u : ℝ) := exp (-(u : ℂ)^2-I*s*u^3/3)

lemma continuousS (u : ℝ) : Continuous (fun s => scaled s u) := by
  exact Complex.continuous_exp.comp (continuous_const.sub (((continuous_const.mul
    continuous_ofReal).mul continuous_const).div_const _))

/-- ana.asymptotics.airy.proof, step 2. With s = x^(-3/4), the rescaled
integral tends to the Gaussian mass. -/
theorem scaledLimit :
    Tendsto (fun s => ∫ u : ℝ, scaled s u) (𝓝 0) (𝓝 (↑(Real.sqrt π) : ℂ)) := by
  have mass : (∫ u : ℝ, scaled 0 u) = (↑(Real.sqrt π) : ℂ) := by
    have h := integral_gaussian (1:ℝ)
    rw [div_one] at h
    rw [← h, ← integral_complex_ofReal]
    simp [scaled]
  rw [← mass]
  refine tendsto_integral_filter_of_dominated_convergence (F := scaled) (f := scaled 0) (fun u => Real.exp (-1*u^2))
    (Eventually.of_forall fun s => Continuous.aestronglyMeasurable (by unfold scaled; fun_prop))
    ?_ (integrable_exp_neg_mul_sq zero_lt_one) ?_
  · filter_upwards with s
    filter_upwards with u
    unfold scaled
    rw [norm_exp]
    apply le_of_eq
    congr 1
    simp [pow_succ, div_eq_mul_inv]
  · filter_upwards with u
    exact (continuousS u).tendsto 0

def upper (r : ℝ) : ℂ := I + r*((1+I)/↑(Real.sqrt 2))
def lower (r : ℝ) : ℂ := -I + r*((1-I)/↑(Real.sqrt 2))

/-- ana.asymptotics.airy.proof, step 3. The two rays join at -1. -/
theorem junction : upper (-Real.sqrt 2) = -1 ∧ lower (-Real.sqrt 2) = -1 := by
  have hn : (↑(Real.sqrt 2) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity : Real.sqrt 2 ≠ 0)
  unfold upper lower
  push_cast
  constructor <;> field_simp <;> ring

/-- ana.asymptotics.airy.proof, step 3. Both horizontal connectors. -/
theorem connector (u R : ℝ) (hu : 0 ≤ u) (hr : u ≤ |R|) :
    (phase (-1) (u+R*I)).re ≤ u-2/3*u*R^2 := by
  rw [vertical]
  simp
  have h := pow_le_pow_left₀ hu hr 2
  rw [sq_abs] at h
  nlinarith [mul_le_mul_of_nonneg_left h hu]

/-- ana.asymptotics.airy.proof, step 4. Gaussian decay along the upper ray. -/
theorem rayBound (r : ℝ) (hr : -Real.sqrt 2 ≤ r) :
    (phase (-1) (upper r)).re ≤ -2/3*r^2 := by
  let t := r / Real.sqrt 2
  have hs : 0 < Real.sqrt 2 := by positivity
  have ht : -1 ≤ t := (le_div_iff₀ hs).mpr (by simpa)
  have he : r^2 = 2*t^2 := by
    unfold t
    rw [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    ring
  have hw : upper r = (t:ℂ) + ↑(1+t)*I := by
    unfold upper t
    push_cast
    ring
  rw [hw, vertical, he]
  simp
  nlinarith [mul_nonneg (sq_nonneg t) (show 0 ≤ t+1 by linarith)]

end
end Arche.Lessons.Asymptotics.Airy

