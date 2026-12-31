import Arche.Lessons.Astra.ClaimsDevAnaSphereOneFactorHalfAGlobe1.Moments
import Arche.Lessons.Astra.ClaimsDevAnaSphereOneFactorHalfAGlobe1.Primitive
import Arche.Lessons.Astra.ClaimsDevAnaSphereOneFactorHalfAGlobe1.Harmonic

/-! The cap mean on every harmonic polynomial, including the constant order. -/

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaSphereOneFactorHalfAGlobe1.Caps

open MeasureTheory Set Metric Filter
open scoped RealInnerProductSpace Topology ENNReal

set_option maxHeartbeats 600000

open Arche.Lessons.Astra.ClaimsDevAnaSphereOneFactorHalfAGlobe1.Shared
open Arche.Lessons.Approximation.Legendre
open Arche.Lessons.Astra.AnaSphereBallAndSquare2


theorem eigen_mean {f : S → ℂ} {l : ℕ} (hf : Eigen l f) {c : ℝ} (hc : -1 < c) (hd : c < 1)
    (a : S) : avg c f a = (Shared.factor l c : ℂ) * f a := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h1 : (1:ℂ)-c ≠ 0 := by exact_mod_cast (sub_pos.mpr hd).ne'
  unfold avg Shared.factor
  rw [Moments.project hf, Surface.zonal_int l a hc.le hd.le, Surface.area a hc.le hd.le]
  push_cast
  field_simp

theorem certificate (l : ℕ) {c : ℝ} (hc : -1 < c) (hd : c < 1) (p : S → ℂ)
    (hp : Pattern l p) :
    (∀ a, avg c p a = (Shared.factor l c : ℂ) * p a) ∧
    Shared.factor l c = (1-c)⁻¹ * (∫ t in c..1, (P l).eval t) ∧
    (1 ≤ l → Shared.factor l c =
      ((P (l-1)).eval c - (P (l+1)).eval c) / ((2*l+1:ℝ)*(1-c))) :=
  ⟨eigen_mean (Harmonic.eigen hp) hc hd, by simp only [Shared.factor, G, div_eq_inv_mul],
    fun hl => Primitive.alternate hl c⟩

end Arche.Lessons.Astra.ClaimsDevAnaSphereOneFactorHalfAGlobe1.Caps
