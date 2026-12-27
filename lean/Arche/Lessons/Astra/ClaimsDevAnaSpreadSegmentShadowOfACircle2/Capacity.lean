import Arche.Lessons.Potential.Disc

open MeasureTheory Set Filter Real Metric
open scoped Topology ENNReal ComplexConjugate
open Arche.Lessons.Potential.Energy
open Arche.Lessons.Potential.Capacity
open Arche.Lessons.Potential.Disc

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaSpreadSegmentShadowOfACircle2.Capacity

private def U := {w : ℂ | ‖w‖ = 1}
private def shadow (a b w : ℂ) := a + (b-a)/4 * (2+w+conj w)

private theorem image (a b : ℂ) : shadow a b '' U = segment ℝ a b := by
  rw [segment_eq_image']
  have he (z : ℂ) (t : ℝ) (h : z.re = 2*t-1) :
      shadow a b z = a + t • (b-a) := by
    have hz : z + conj z = ((2*t-1 : ℝ):ℂ) * 2 := by
      ext <;> simp [h] <;> ring
    unfold shadow
    rw [add_assoc,hz,Complex.real_smul]
    push_cast
    ring
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    have h : |z.re| ≤ 1 := (Complex.abs_re_le_norm z).trans_eq hz
    exact ⟨(z.re+1)/2,⟨by linarith [(abs_le.mp h).1],by linarith [(abs_le.mp h).2]⟩,
      (he z _ (by ring)).symm⟩
  · rintro ⟨t,ht,rfl⟩
    let z : ℂ := ⟨2*t-1, √(1-(2*t-1)^2)⟩
    refine ⟨z,?_,he z t rfl⟩
    change ‖z‖ = 1
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [Complex.sq_norm,Complex.normSq_apply]
    change (2*t-1)*(2*t-1) + √(1-(2*t-1)^2)*√(1-(2*t-1)^2) = _
    rw [Real.mul_self_sqrt (by nlinarith [ht.1,ht.2])]
    ring

private theorem chord_product (a b z w : ℂ) (hz : z ∈ U) (hw : w ∈ U) :
    ‖shadow a b z - shadow a b w‖ = ‖b-a‖ / 4 * (‖z-w‖ * ‖conj z-w‖) := by
  have hz' : z * conj z = 1 := by rw [Complex.mul_conj,← Complex.sq_norm,show ‖z‖ = 1 from hz]; simp
  have hw' : w * conj w = 1 := by rw [Complex.mul_conj,← Complex.sq_norm,show ‖w‖ = 1 from hw]; simp
  have he : (shadow a b z - shadow a b w) * w = -((b-a)/4 * ((z-w)*(conj z-w))) := by
    unfold shadow
    linear_combination ((b-a)/4)*hz' - ((b-a)/4)*hw'
  rw [← mul_one ‖shadow a b z - shadow a b w‖, ← (show ‖w‖ = 1 from hw), ← norm_mul, he,
    norm_neg,norm_mul,norm_mul,norm_div]
  norm_num

private lemma charge : ∀ᵐ z ∂unif 1, z ∈ U := by
  rw [ae_iff]
  exact (unifUniform zero_lt_one).2.1

private lemma potential (z : ℂ) (hz : z ∈ U) :
    (∫⁻ w, L 2 z w ∂unif 1) = ENNReal.ofReal (Real.log 2) := by
  obtain ⟨hi,he⟩ := partA zero_lt_one (show ‖z‖ ≤ 1 from le_of_eq hz)
  have h : ∀ᵐ w ∂unif 1, L 2 z w =
      ENNReal.ofReal (Real.log 2 + Real.log (1/‖z-w‖)) ∧
      0 ≤ Real.log 2 + Real.log (1/‖z-w‖) := by
    filter_upwards [charge,noAtom zero_lt_one z] with w hw hn
    have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
    rw [← Real.log_mul (by norm_num) (by positivity),mul_one_div]
    exact ⟨by simp [L,hn], Real.log_nonneg ((one_le_div hp).mpr
      ((norm_sub_le z w).trans (by rw [show ‖w‖ = 1 from hw,show ‖z‖ = 1 from hz];norm_num)))⟩
  have hi' : Integrable (fun w => Real.log 2 + Real.log (1/‖z-w‖)) (unif 1) :=
    (integrable_const _).add hi
  rw [lintegral_congr_ae (h.mono fun _ h => h.1),
      ← ofReal_integral_eq_lintegral_ofReal hi' (h.mono fun _ h => h.2),
      integral_add (integrable_const _) hi, he]
  simp

