import Arche.Lessons.Astra.NtOscillation1.Link

namespace Arche.Lessons.Astra.NtOscillation1.Shared
noncomputable section
open MeasureTheory Set Filter Topology Complex
open Landau

abbrev Conv (g : ℝ → ℝ) (z : ℂ) := IntegrableOn (kernel g z) (Ici 0)

def shift (z : ℂ) : ℂ := z + ((1/2 : ℝ) : ℂ)
@[simp] lemma shift_re (z : ℂ) : (shift z).re = z.re + 1/2 := by simp [shift]

def tilt (r : ℝ → ℝ) (u : ℝ) := r u * Real.exp (-(1/2) * u)
def moment (b : ℝ → ℝ) (u : ℝ) := u * b u

lemma ker (r : ℝ → ℝ) (z : ℂ) (u : ℝ) :
    kernel (tilt r) z u = (r u : ℂ) * exp (-shift z * u) := by
  simp only [kernel, tilt, ofReal_mul, ofReal_exp, ofReal_neg, shift]
  rw [mul_assoc, ← exp_add]
  ring_nf

lemma nker (r : ℝ → ℝ) (z : ℂ) (u : ℝ) :
    ‖kernel r z u‖ = |r u| * Real.exp (-z.re*u) := by simp [kernel,norm_exp]

lemma expBound {r : ℝ → ℝ} (hm : Measurable r) {C a : ℝ}
    (h : ∀ u, 0 ≤ u → |r u| ≤ C * Real.exp (a*u)) {z : ℂ} (hz : a < z.re) :
    Conv r z := by
  have hi : IntegrableOn (fun u : ℝ => Real.exp ((a-z.re)*u)) (Ici 0) := by
    rw [IntegrableOn, Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
    exact integrableOn_exp_mul_Ioi (sub_neg.mpr hz) _
  refine (hi.const_mul C).mono' (by unfold kernel; fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with u hu
  rw [nker, show (a-z.re)*u = a*u + -z.re*u by ring, Real.exp_add, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h u hu) (Real.exp_pos _).le

lemma da {r : ℝ → ℝ} {a : ℝ} (hc : ∀ z : ℂ, a < z.re → Conv r z)
    {z : ℂ} (hz : a < z.re) :
    Conv (moment r) z ∧ HasDerivAt (laplace r) (-laplace (moment r) z) z := by
  obtain ⟨b, hb, hb'⟩ := exists_between hz
  exact firstMoment (b := b) (hc b hb) hb'

lemma affine (K c : ℝ) (r : ℝ → ℝ) {z : ℂ} (hz : 0 < z.re) (h : Conv r z) :
    Conv (fun u => K + c * r u) z ∧
    laplace (fun u => K + c * r u) z = (K:ℂ)/z + c * laplace r z := by
  have hn : (-z).re < 0 := by simp [hz]
  have hx : IntegrableOn (fun u : ℝ => exp (-z*u)) (Ici 0) := by
    rw [IntegrableOn, Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
    exact integrableOn_exp_mul_complex_Ioi hn 0
  have e : kernel (fun u => K + c * r u) z =
      fun u : ℝ => (K:ℂ) * exp (-z*u) + (c:ℂ) * kernel r z u := by
    funext u
    simp only [kernel, ofReal_add, ofReal_mul, add_mul, mul_assoc]
  unfold Conv laplace
  rw [e, integral_add (hx.const_mul _) (h.const_mul _), integral_const_mul, integral_const_mul,
    integral_Ici_eq_integral_Ioi, integral_exp_mul_complex_Ioi hn, ofReal_zero, mul_zero,
    exp_zero, neg_div_neg_eq]
  exact ⟨(hx.const_mul _).add (h.const_mul _), by ring⟩

lemma unaffine {K c : ℝ} (hc : c ≠ 0) {r : ℝ → ℝ} {z : ℂ} (hz : 0 < z.re)
    (h : Conv (fun u => K + c * r u) z) : Conv r z := by
  have hh := (affine (-K/c) (1/c) _ hz h).1
  rwa [show (fun u => -K / c + 1 / c * (K + c * r u)) = r by
    funext u; field_simp; ring] at hh
end
end Arche.Lessons.Astra.NtOscillation1.Shared
