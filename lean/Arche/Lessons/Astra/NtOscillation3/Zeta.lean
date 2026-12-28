import Arche.Lessons.AnalyticPrimes.ThetaContinuation

/-! Regularizing the denominator in the Möbius transform. -/
noncomputable section
namespace Arche.Lessons.Astra.NtOscillation3.Zeta

open Filter Set Complex MeasureTheory
open scoped Topology
open Arche.Lessons.AnalyticPrimes
open ThetaContinuation (k k_holo k_eq k_ne)

/-- The continuation of (s−1)sζ(s) to Re s > 0. -/
def D (s : ℂ) : ℂ := k s * s

@[simp] lemma D_one : D 1 = 1 := by simp [D, k]

private lemma regular : AnalyticOnNhd ℂ k {s | 0 < s.re} :=
  DifferentiableOn.analyticOnNhd (fun _ hs => (k_holo hs).differentiableWithinAt)
    (isOpen_lt continuous_const continuous_re)

lemma analytic {s : ℂ} (hs : 0 < s.re) : AnalyticAt ℂ D s :=
  (regular s hs).mul analyticAt_id

lemma D_eq {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1) :
    D s = (s-1)*s*riemannZeta s := by
  have E : k =ᶠ[𝓝 2] riemannZeta₁ := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
      (show (2 : ℂ) ∈ {z : ℂ | 1 < z.re} by simp)] with z hz
    have hz' : z ≠ 1 := by rintro rfl; simp at hz
    rw [k_eq hz', ZetaStrip.continuation, ← ZetaStrip.formula hz, riemannZeta_eq_inv_sub_mul hz',
      ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hz'), one_mul]
  have e := regular.eqOn_of_preconnected_of_eventuallyEq
    (fun z _ => differentiable_riemannZeta₁.analyticAt z)
    (convex_halfSpace_re_gt 0).isPreconnected (show (2 : ℂ) ∈ {z : ℂ | 0 < z.re} by simp) E hs
  rw [D, e, riemannZeta_eq_inv_sub_mul h1]
  have := sub_ne_zero.mpr h1
  field_simp

/-- On the real interval (0,1), the fractional-part integral is nonnegative,
so the regularized factor x − x(x−1)J(x) is strictly positive. -/
lemma nonzero {x : ℝ} (hx : 0 < x) : D x ≠ 0 := by
  refine mul_ne_zero ?_ (ofReal_ne_zero.mpr hx.ne')
  rcases le_or_gt 1 x with h | h
  · exact k_ne h
  let r : ℝ := ∫ t in Ioi (1:ℝ), Int.fract t * t ^ (-x-1)
  have hr : 0 ≤ r := setIntegral_nonneg measurableSet_Ioi fun t ht =>
    mul_nonneg (Int.fract_nonneg _) (Real.rpow_nonneg (zero_le_one.trans (le_of_lt ht)) _)
  have e : ZetaStrip.J x = (r : ℂ) := by
    unfold ZetaStrip.J r
    rw [← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht' : 0 ≤ t := zero_le_one.trans (le_of_lt ht)
    rw [ZetaStrip.K, ofReal_mul, ofReal_cpow ht', ofReal_sub, ofReal_neg, ofReal_one]
  rw [k, e, ← ofReal_one, ← ofReal_sub, ← ofReal_mul, ← ofReal_mul, ← ofReal_sub]
  exact ofReal_ne_zero.mpr (sub_pos.mpr
    ((mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hx.le
      (sub_nonpos.mpr h.le)) hr).trans_lt hx)).ne'

/-- The functional equation reflects a zero inside the strip. -/
lemma reflect {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) (hz : riemannZeta s = 0) :
    riemannZeta (1 - s) = 0 := by
  have hn (n : ℕ) : s ≠ -(n : ℂ) := by
    rintro rfl
    simp only [neg_re, natCast_re] at h0
    linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [riemannZeta_one_sub hn (by rintro rfl; simp at h1), hz, mul_zero]

end Arche.Lessons.Astra.NtOscillation3.Zeta
