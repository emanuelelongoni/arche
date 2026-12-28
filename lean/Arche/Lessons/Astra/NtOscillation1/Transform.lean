import Arche.Lessons.Astra.NtOscillation1.Count
import Arche.Lessons.Astra.NtOscillation1.Primitive
import Arche.Lessons.Astra.NtOscillation1.Powers

namespace Arche.Lessons.Astra.NtOscillation1.Transform
noncomputable section
open MeasureTheory Set Filter Topology Complex
open Shared Arche.Lessons.Astra.NtOscillation1.Count Regular Landau Powers Primitive

def C (z : ℂ) := laplace (tilt correction) z - 2 * H (2 * shift z) - 1 / z
def Q (z : ℂ) := H (shift z) + C z
def F (z : ℂ) := shift z * laplace b z

lemma nz {z : ℂ} (h : 0 < z.re) : z ≠ 0 := by
  rintro rfl
  exact lt_irrefl _ h

lemma snz {z : ℂ} (hz : 0 < z.re) : shift z ≠ 0 :=
  nz (by rw [shift_re]; linarith)

private lemma balance (u : ℝ) (hu : 0 ≤ u) :
    k u - tilt (accum raw) u =
      Mellin.err (1/2) u + (-1 + -1 * square u) + tilt correction u := by
  have he : Real.exp (u/2) * Real.exp (-(1/2)*u) = 1 := by
    rw [← Real.exp_add, show u/2 + -(1/2)*u = 0 by ring, Real.exp_zero]
  have es : square u = Chebyshev.psi (Real.exp (u/2)) * Real.exp (-(1/2)*u) - 1 := by
    rw [square, Mellin.err, show (-1:ℝ)*(u/2) = -(1/2)*u by ring, sub_mul, he]
  rw [k, moment, b, tilt, tilt, ← mul_assoc, ← sub_mul, accum, abel hu, es]
  unfold Mellin.err tilt correction oddPowers
  ring

lemma initial {z : ℂ} (h : 1/2 < z.re) :
    Conv k z ∧ laplace k z - laplace b z / shift z = Q z := by
  have hz : 0 < z.re := by linarith
  have hs : 1 < (shift z).re := by simp; linarith
  have hk : Conv k z := (da (a := 1/2) (fun _ hw => init hw) h).1
  obtain ⟨ha, he⟩ := Primitive.transform meas_raw (zero_lt_one.trans hs) (init h)
  obtain ⟨hi, ht⟩ := Mellin.transform (a := 1/2) (z := z) (by linarith)
  have he' : laplace (Mellin.err (1/2)) z = H (shift z) :=
    ht.trans (eqH hs).symm
  obtain ⟨hsq, tsq⟩ := affine (-1) (-1) square hz (square_conv hz)
  have hc := Powers.conv (z := z) (by linarith)
  have eq : kernel k z - kernel (tilt (accum raw)) z =ᵐ[volume.restrict (Ici 0)]
      kernel (Mellin.err (1/2)) z + kernel (fun u => -1 + -1 * square u) z +
        kernel (tilt correction) z := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with u hu
    simp only [Pi.sub_apply, Pi.add_apply, kernel, ← sub_mul, ← ofReal_sub, balance u hu,
      ofReal_add, add_mul]
  have it := integral_congr_ae eq
  rw [integral_sub' hk ha, integral_add' (hi.add hsq) hc, integral_add' hi hsq] at it
  refine ⟨hk, ?_⟩
  rw [b, ← he]
  unfold laplace at he' tsq ⊢
  rw [it, he', tsq]
  unfold Q C laplace
  have e := square_eq hz
  unfold laplace at e
  rw [e]
  push_cast
  ring

lemma ds (z : ℂ) : HasDerivAt shift 1 z :=
  (hasDerivAt_id' z).add_const _

lemma derivative {z : ℂ} {a : ℝ} (hc : ∀ w : ℂ, a < w.re → Conv b w) (hz : a < z.re) :
    HasDerivAt F (laplace b z - shift z * laplace k z) z := by
  convert (ds z).mul (da hc hz).2 using 1
  · rfl
  rw [k]
  ring

lemma dF {z : ℂ} (hz : 1/2 < z.re) : HasDerivAt F (-(shift z) * Q z) z := by
  have h := (initial hz).2
  have hs := snz (z := z) (by linarith)
  rw [← h, show -(shift z) * (laplace k z - laplace b z / shift z) =
    laplace b z - shift z * laplace k z by field_simp; ring]
  exact derivative (fun _ hw => init hw) hz
end
end Arche.Lessons.Astra.NtOscillation1.Transform
