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
  exact mul_ne_zero (norm_ne_zero_iff.mp (by rw [hu]; norm_num)) (by rw [← norm_ne_zero_iff, norm_conj]; exact norm_ne_zero_iff.mpr (ne hz hu))

lemma unit {z u : ℂ} (hz : ‖z‖ < 1) (hu : ‖u‖ = 1) : ‖second z u‖ = 1 := by
  rw [second, den hu, norm_div, norm_mul, norm_conj, hu, one_mul, norm_sub_rev]
  exact div_self (norm_ne_zero_iff.mpr (ne hz hu))

lemma pos {z u : ℂ} (hz : ‖z‖ < 1) (hu : ‖u‖ = 1) : 0 < P z u := by
  have h := norm_pos_iff.mpr (ne hz hu)
  exact div_pos (by nlinarith [norm_nonneg z]) (by positivity)

lemma chord {z u : ℂ} (hz : ‖z‖ < 1) (hu : ‖u‖ = 1) :
    second z u - z = -(P z u : ℂ)*(u-z) := by
  have h := ne hz hu
  have h' : conj (u-z) ≠ 0 := by rw [← norm_ne_zero_iff, norm_conj]; exact norm_ne_zero_iff.mpr h
  have h₀ : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; norm_num)
  rw [second, P, ofReal_div, ofReal_sub, ofReal_one, ← normSq_eq_norm_sq,
    ← normSq_eq_norm_sq, ← mul_conj, ← mul_conj, div_sub' (den_ne hz hu)]
  rw [show z-u-(1-conj z*u)*z = -(1-z*conj z)*u by ring, den hu]
  field_simp

lemma twice {z u : ℂ} (hz : ‖z‖ < 1) (hu : ‖u‖ = 1) :
    second z (second z u) = u := by
  rw [second, div_eq_iff (den_ne hz (unit hz hu)), second]
  have hd := den_ne hz hu
  have he := div_mul_cancel₀ (z-u) hd
  linear_combination -he

lemma slit {z : ℂ} (hz : ‖z‖ < 1) (t : ℝ) : L z t ∈ slitPlane := by
  simpa [L, sub_eq_add_neg] using mem_slitPlane_of_norm_lt_one
    (z := -(z / w t)) (by simp [hz])

lemma period (t : ℝ) : w (t+2*π) = w t := by
  simp [w, add_mul, exp_add, exp_two_pi_mul_I]

lemma shift (z : ℂ) (t : ℝ) : φ z (t+2*π) = φ z t + 2*π := by
  simp only [φ, L, period]
  ring

lemma lift {z : ℂ} (hz : ‖z‖ < 1) (t : ℝ) : w (φ z t) = second z (w t) := by
  have h₀ : w t ≠ 0 := by simp [w]
  have hu : conj (w t) = (w t)⁻¹ := by
    rw [← one_div, eq_div_iff h₀, mul_comm, mul_conj, normSq_eq_norm_sq, norm_w]
    simp
  have e (v : ℂ) : 2 * (v.im : ℂ) * I = v - conj v := by
    apply Complex.ext <;> simp; ring
  unfold φ
  rw [w, ofReal_add, ofReal_add, ofReal_mul, ofReal_ofNat, add_mul, add_mul, exp_add,
    exp_add, exp_pi_mul_I, e, exp_sub, exp_conj, exp_log (slitPlane_ne_zero (slit hz t))]
  change w t * -1 * (L z t / conj (L z t)) = _
  rw [L, map_sub, map_one, map_div₀, hu, div_inv_eq_mul, second]
  have hd := den_ne hz (norm_w t)
  field_simp
  ring

lemma kernel {z u : ℂ} (hu : ‖u‖ = 1) : P z u = poissonKernel 0 z u := by
  simp [P, poissonKernel_def, hu]

lemma derivLift {z : ℂ} (hz : ‖z‖ < 1) (t : ℝ) : HasDerivAt (φ z) (P z (w t)) t := by
  have h₀ : w t ≠ 0 := by simp [w]
  have h₁ := ne hz (norm_w t)
  have dw : HasDerivAt w (w t * I) t := by
    simpa [w] using! ((ofRealCLM.hasDerivAt (x := t)).mul_const I).cexp
  have dl : HasDerivAt (fun s => log (L z s)) (I * (z/(w t-z))) t := by
    have d := (((hasDerivAt_const t z).div dw h₀).const_sub (1 : ℂ)).clog_real (slit hz t)
    convert d using 1
    · rfl
    simp only [Pi.div_apply]
    rw [show 1 - z / w t = (w t-z)/w t by field_simp]
    field_simp
    ring
  have di : HasDerivAt (fun s => (log (L z s)).im) (I * (z/(w t-z))).im t :=
    imCLM.hasFDerivAt.comp_hasDerivAt t dl
  have he : (w t+z)/(w t-z) = 1+2*(z/(w t-z)) := by field_simp; ring
  convert ((hasDerivAt_id' t).add_const π).add (di.const_mul 2) using 1
  · rfl
  rw [kernel (norm_w t), poissonKernel_eq_re_herglotzRieszKernel, Function.comp_apply,
    herglotzRieszKernel_def, sub_zero, sub_zero, he]
  simp

lemma cont {z : ℂ} (hz : ‖z‖ < 1) : Continuous (fun t => P z (w t)) := by
  unfold P
  apply Continuous.div
  · fun_prop
  · exact ((show Continuous w by unfold w; fun_prop).sub continuous_const).norm.pow 2
  · exact fun t => pow_ne_zero 2 (norm_ne_zero_iff.mpr (ne hz (norm_w t)))

theorem certificate {z : ℂ} (hz : ‖z‖ < 1) {a b : ℝ} (hab : a < b) (hba : b < a + 2*π) :
    (∀ u : ℂ, ‖u‖ = 1 → ‖second z u‖ = 1 ∧ 0 < P z u ∧
      second z u - z = -(P z u : ℂ)*(u-z)) ∧
    ∃ α β : ℝ, α < β ∧ β < α + 2*π ∧ w α = second z (w a) ∧ w β = second z (w b) ∧
      (β - α)/(2*π) = (2*π)⁻¹ * ∫ t in a..b, P z (w t) := by
  have mono : StrictMono (φ z) := strictMono_of_deriv_pos fun t => by
    rw [(derivLift hz t).deriv]
    exact pos hz (norm_w t)
  refine ⟨fun u hu => ⟨unit hz hu, pos hz hu, chord hz hu⟩,
    φ z a, φ z b, mono hab, by rw [← shift]; exact mono hba, lift hz a, lift hz b, ?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => derivLift hz x)
    ((cont hz).intervalIntegrable a b), div_eq_inv_mul]

end
end Arche.Lessons.Astra.ClaimsHeatWave1.Shadow
