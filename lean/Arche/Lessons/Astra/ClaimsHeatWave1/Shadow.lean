import Mathlib
namespace Arche.Lessons.Astra.ClaimsHeatWave1.Shadow
open Complex MeasureTheory Metric Set
open scoped Real ComplexConjugate
noncomputable section

def w (t : ℝ) := exp ((t : ℂ) * I)
def P (z u : ℂ) := (1 - ‖z‖^2) / ‖u-z‖^2
def second (z u : ℂ) := (z-u)/(1-conj z*u)
def L (z : ℂ) (t : ℝ) := 1 - z / w t
def φ (z : ℂ) (t : ℝ) := t + π + 2 * (log (L z t)).im

@[simp] lemma norm_w (t : ℝ) : ‖w t‖ = 1 := norm_exp_ofReal_mul_I t

lemma den {z u : ℂ} (hu : ‖u‖ = 1) : 1-conj z*u = u * conj (u-z) := by
  rw [map_sub, mul_sub, mul_conj, normSq_eq_norm_sq, hu]
  simp [mul_comm]

lemma ne {z u : ℂ} (hz : ‖z‖ < 1) (hu : ‖u‖ = 1) : u - z ≠ 0 :=
  sub_ne_zero.mpr (by rintro rfl; linarith)

lemma den_ne {z u : ℂ} (hz : ‖z‖ < 1) (hu : ‖u‖ = 1) : 1-conj z*u ≠ 0 := by
  rw [den hu]
  exact mul_ne_zero (norm_ne_zero_iff.mp (by rw [hu]; norm_num)) (by simpa using ne hz hu)

lemma unit {z u : ℂ} (hz : ‖z‖ < 1) (hu : ‖u‖ = 1) : ‖second z u‖ = 1 := by
  rw [second, den hu, norm_div, norm_mul, norm_conj, hu, one_mul, norm_sub_rev]
  exact div_self (norm_ne_zero_iff.mpr (ne hz hu))

lemma pos {z u : ℂ} (hz : ‖z‖ < 1) (hu : ‖u‖ = 1) : 0 < P z u := by
  have h := norm_pos_iff.mpr (ne hz hu)
  exact div_pos (by nlinarith [norm_nonneg z]) (by positivity)

lemma chord {z u : ℂ} (hz : ‖z‖ < 1) (hu : ‖u‖ = 1) :
    second z u - z = -(P z u : ℂ)*(u-z) := by
  have h := ne hz hu
  have h' : conj (u-z) ≠ 0 := by simpa using h
  have h₀ : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; norm_num)
  rw [second, P, ofReal_div, ofReal_sub, ofReal_one, ← normSq_eq_norm_sq,
    ← normSq_eq_norm_sq, ← mul_conj, ← mul_conj, div_sub' (den_ne hz hu)]
  rw [show z-u-(1-conj z*u)*z = -(1-z*conj z)*u by ring, den hu]
  field_simp

lemma twice {z u : ℂ} (hz : ‖z‖ < 1) (hu : ‖u‖ = 1) :
    second z (second z u) = u := by
  rw [second, div_eq_iff (den_ne hz (unit hz hu)), second]
  have hd := den_ne hz hu
  field_simp
  <;> ring

lemma slit {z : ℂ} (hz : ‖z‖ < 1) (t : ℝ) : L z t ∈ slitPlane := by
  simpa [L, sub_eq_add_neg] using mem_slitPlane_of_norm_lt_one
    (z := -(z / w t)) (by simp [norm_div, hz])

lemma period (t : ℝ) : w (t+2*π) = w t := by
  simp [w, add_mul, exp_add, exp_two_pi_mul_I]

lemma shift (z : ℂ) (t : ℝ) : φ z (t+2*π) = φ z t + 2*π := by
  simp only [φ, L, period]
  ring

lemma lift {z : ℂ} (hz : ‖z‖ < 1) (t : ℝ) : w (φ z t) = second z (w t) := by
  have h₀ : w t ≠ 0 := by simp [w]
  have hu : conj (w t) = (w t)⁻¹ := by
    rw [eq_inv_iff_mul_eq_one, mul_comm, mul_conj, normSq_eq_norm_sq, norm_w]
    simp
  have e (v : ℂ) : 2 * (v.im : ℂ) * I = v - conj v := by
    apply Complex.ext <;> simp <;> ring
  unfold φ
  rw [w, ofReal_add, ofReal_add, ofReal_mul, ofReal_ofNat, add_mul, add_mul, exp_add,
    exp_add, exp_pi_mul_I, e, exp_sub, exp_conj, exp_log (slitPlane_ne_zero (slit hz t))]
  change w t * -1 * (L z t / conj (L z t)) = _
  rw [L, map_sub, map_one, map_div₀, hu, div_inv_eq_mul, second]
  have hd := den_ne hz (norm_w t)
  field_simp
  <;> ring

#check intervalIntegral.integral_eq_sub_of_hasDerivAt
#check poissonKernel_def
#check Complex.imCLM.hasFDerivAt
