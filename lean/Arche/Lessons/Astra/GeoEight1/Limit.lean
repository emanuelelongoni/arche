import Arche.Lessons.Astra.GeoEight1.Identities
import Arche.Lessons.Astra.GeoEight1.Eisen

set_option autoImplicit false
open Complex Filter Topology
open scoped Real
open Arche.Lessons.ModularForms
noncomputable section

namespace Arche.Lessons.Astra.GeoEight1.Limit
open Identities Eisen Level
open Paths hiding U

def G (z : ℂ) := U z^3 * (2*U z^2 + 5*U z*W z + 5*W z^2)
def R (t : ℝ) : ℝ := (A (ray t)^2 / G (ray t)).re

lemma invA (z : ℂ) (hz : z ∈ H) :
    A (invS z) = z^6 * A z + 6*z^5/(π*I) * e4 z := by
  have hi : invS z ∈ H := by simpa [invS, H, div_eq_mul_inv] using (UpperHalfPlane.mk z hz).im_inv_neg_coe_pos
  have two : e2 (invS z) = z^2 * e2 z + 6*z/(π*I) := FourSquaresEisenstein.invert z hz
  have four' : e4 (invS z) = z^4 * e4 z := by
    rw [four _ hi, four _ hz, invU z hz, invW z hz]
    ring
  have six' : e6 (invS z) = z^6 * e6 z := by
    rw [six _ hi, six _ hz, invU z hz, invW z hz]
    ring
  rw [A, two, four', six', A]
  ring

private def B (z : ℂ) := W z^3 * (2*W z^2 + 5*W z*U z + 5*U z^2)

private lemma invG (z : ℂ) (hz : z ∈ H) : G (invS z) = -z^10 * B z := by
  rw [G, invU z hz, invW z hz, B]
  ring

private lemma ratio (t : ℝ) (ht : 0 < t) :
    R t⁻¹ = (((6 / (π : ℂ) * e4 (ray t) - t * A (ray t))^2) / B (ray t)).re := by
  have h : ray t ∈ H := by simpa [H, ray]
  have hi : ray t⁻¹ = invS (ray t) := by
    simp [ray, invS, div_eq_mul_inv, inv_I, mul_comm]
  have h6 : (ray t)^6 = -(t : ℂ)^6 := by
    rw [ray, mul_pow, show I ^ 6 = -1 by rw [show 6 = 2*3 by rfl, pow_mul, I_sq]; norm_num]
    ring
  have h5 : (ray t)^5 = I * (t : ℂ)^5 := by
    rw [ray, mul_pow, show I ^ 5 = I by rw [pow_succ, show 4 = 2*2 by rfl, pow_mul, I_sq]; norm_num]
  have h10 : (ray t)^10 = -(t : ℂ)^10 := by
    rw [show 10 = 5*2 by rfl, pow_mul, h5, mul_pow, I_sq, ← pow_mul]
    ring
  have ha : A (ray t⁻¹) = (t : ℂ)^5 * (6 / (π : ℂ) * e4 (ray t) - t * A (ray t)) := by
    rw [hi, invA _ h, h5, h6]
    have hn : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp
    ring
  have hn := pow_ne_zero 10 (ofReal_ne_zero.mpr ht.ne')
  rw [R, ha, hi, invG _ h, h10, neg_neg, mul_pow, ← pow_mul, mul_div_mul_left _ _ hn]

theorem boundary : Tendsto R (𝓝[>] 0) (𝓝 (18/Real.pi^2)) := by
  have hr : Tendsto ray atTop FourSquaresTheta.up := by
    rw [tendsto_comap_iff]
    simpa [Function.comp_def, ray] using (show Tendsto (fun t : ℝ => t) atTop atTop from tendsto_id)
  have hw := limW.comp hr
  have hu := limU.comp hr
  have hb : Tendsto (fun t => B (ray t)) atTop (𝓝 2) := by
    simpa using! (hw.pow 3).mul ((((hw.pow 2).const_mul 2).add
      ((hw.const_mul 5).mul hu)).add ((hu.pow 2).const_mul 5))
  have hx := (((e4_lim.const_mul (6 / (π : ℂ))).sub A_lim).pow 2).div hb (by norm_num)
  have he : (6 / (π : ℂ) * 1 - 0)^2 / 2 = ((18 / π^2 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [he] at hx
  have hy := Complex.continuous_re.continuousAt.tendsto.comp hx
  rw [ofReal_re] at hy
  have hf : Tendsto (fun t : ℝ => R t⁻¹) atTop (𝓝 (18/π^2)) := by
    apply hy.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact (ratio t ht).symm
  simpa [Function.comp_def] using hf.comp tendsto_inv_nhdsGT_zero

end Arche.Lessons.Astra.GeoEight1.Limit
