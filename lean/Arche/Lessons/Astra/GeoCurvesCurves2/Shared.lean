import Mathlib
import Arche.Lessons.EntirePaths.ResiduePaths
import Arche.Lessons.PlaneFlows.Shared
import Arche.Lessons.SecondProofs.Curves

namespace Arche.Lessons.Astra.GeoCurvesCurves2.Shared
noncomputable section
open _root_.MeasureTheory Set Filter Topology Metric Complex ComplexConjugate Bornology
open scoped Real ENNReal
open Arche.Lessons.EntirePaths.ResiduePaths
open Arche.Lessons.SecondProofs.Curves hiding side

variable {z w : ℂ} {t : ℝ}

def γ (t : ℝ) : ℂ := Real.sin t + (Real.sin t * Real.cos t : ℝ) * I
def y (t : ℝ) : ℝ := Real.sin t * Real.cos t
def v (t : ℝ) : ℂ := Real.cos t + Real.cos (2*t) * I

abbrev J := trace γ 0 (2*π)
def F (z : ℂ) : ℝ := z.im ^ 2 - z.re ^ 2 * (1 - z.re ^ 2)
def R : Set ℂ := {z | 0 < z.re ∧ F z < 0}
def L : Set ℂ := {z | z.re < 0 ∧ F z < 0}
def enclosed (S : Set ℂ) := ⋃ U ∈ {U ∈ components Sᶜ | Bornology.IsBounded U}, U
def W := wind γ 0 (2*π)
def signed := ∫ t : ℝ in 0..2*π, (γ t).re * deriv (fun s => (γ s).im) t

@[simp] lemma re (t : ℝ) : (γ t).re = Real.sin t := by simp [γ, -ofReal_sin, -ofReal_cos]
@[simp] lemma im (t : ℝ) : (γ t).im = Real.sin t * Real.cos t := by simp [γ, -ofReal_sin, -ofReal_cos]
@[simp] lemma Fneg (z : ℂ) : F (-z) = F z := by simp [F]
lemma cF : Continuous F := by unfold F; fun_prop

lemma smooth : ContDiff ℝ ⊤ γ := by
  change ContDiff ℝ ⊤ (fun t => ofRealCLM (Real.sin t) +
    ofRealCLM (Real.sin t * Real.cos t) * I)
  fun_prop

lemma dy (t : ℝ) : HasDerivAt y (Real.cos (2*t)) t := by
  refine ((Real.hasDerivAt_sin t).mul (Real.hasDerivAt_cos t)).congr_deriv ?_
  rw [Real.cos_two_mul]
  nlinarith [Real.sin_sq_add_cos_sq t]

lemma velocity (t : ℝ) : HasDerivAt γ (v t) t :=
  (Real.hasDerivAt_sin t).ofReal_comp.add ((dy t).ofReal_comp.mul_const I)

lemma closed : Closed γ 0 (2*π) := by
  refine ⟨smooth.continuous.continuousOn, by simp [γ], 1,
    fun i : ℕ => i * (2*π), ?_, by simp, by simp, fun _ _ => ?_⟩
  · intro i j h; dsimp; gcongr
  · exact (smooth.of_le (by simp : (1 : WithTop ℕ∞) ≤ ⊤)).contDiffOn

theorem cancellation : signed = 0 := by
  have h (t) : deriv (fun s => (γ s).im) t = Real.cos (2*t) := by
    simp only [im]
    exact (dy t).deriv
  unfold signed
  simp_rw [h,re]
  have reflection := intervalIntegral.integral_comp_sub_left (a := 0) (b := 2*π)
    (fun t => Real.sin t * Real.cos (2*t)) (2*π)
  have e (t : ℝ) : Real.cos (2*(2*π-t)) = Real.cos (2*t) := by
    rw [show 2*(2*π-t) = (2*π-2*t)+2*π by ring, Real.cos_add_two_pi, Real.cos_two_pi_sub]
  simp only [sub_self, sub_zero, Real.sin_two_pi_sub, e, neg_mul,
    intervalIntegral.integral_neg] at reflection
  linarith

lemma forward (t : ℝ) : F (γ t) = 0 := by
  rw [F, re, im, mul_pow, show 1 - Real.sin t ^ 2 = Real.cos t ^ 2 by
    linarith [Real.sin_sq_add_cos_sq t], sub_self]

/-- Recover an angle in the given parameter interval, also for negative x. -/
theorem curve : J = {z | F z = 0} := by
  ext z
  constructor
  · rintro ⟨t,_,rfl⟩
    exact forward t
  intro hz
  have e : z.im ^ 2 = z.re ^ 2 * (1 - z.re ^ 2) := sub_eq_zero.mp hz
  by_cases hx : z.re = 0
  · have hy : z.im = 0 := by simp [hx] at e; exact e
    exact ⟨0,⟨le_rfl,by positivity⟩,Complex.ext (by simp [hx]) (by simp [hy])⟩
  let u : ℂ := ⟨z.im / z.re, z.re⟩
  have n : ‖u‖ = 1 := by
    have ns : ‖u‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, normSq_apply]; dsimp [u]
      field_simp
      nlinarith
    nlinarith [norm_nonneg u]
  have nz := norm_ne_zero_iff.mp (by rw [n]; exact one_ne_zero)
  have s : Real.sin u.arg = z.re := by rw [sin_arg, n, div_one]
  have c : Real.cos u.arg = z.im / z.re := by rw [cos_arg nz, n, div_one]
  have point : γ u.arg = z := by
    apply Complex.ext
    · rw [re, s]
    · rw [im, s, c]; field_simp
  rcases le_or_gt 0 u.arg with h|h
  · exact ⟨u.arg, ⟨h,by linarith [arg_le_pi u,Real.pi_pos]⟩,point⟩
  · refine ⟨u.arg + 2*π, ⟨by linarith [neg_pi_lt_arg u,Real.pi_pos],by linarith⟩, ?_⟩
    simpa [γ, Real.sin_add_two_pi, Real.cos_add_two_pi] using point
end
end Arche.Lessons.Astra.GeoCurvesCurves2.Shared

