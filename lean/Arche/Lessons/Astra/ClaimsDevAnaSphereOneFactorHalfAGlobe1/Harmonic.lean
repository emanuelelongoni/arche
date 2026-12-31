import Arche.Lessons.Astra.ClaimsDevAnaSphereOneFactorHalfAGlobe1.Shared

/-! On homogeneous harmonic polynomials the angular operator is scalar. -/

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaSphereOneFactorHalfAGlobe1.Harmonic

open MeasureTheory Set Metric Filter
open scoped RealInnerProductSpace Topology ENNReal

set_option maxHeartbeats 600000

open Arche.Lessons.Astra.ClaimsDevAnaSphereOneFactorHalfAGlobe1.Shared
open MvPolynomial

def Euler (p : Poly) := ∑ i, X i * pderiv i p
def rr : Poly := X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2

lemma expand (p : Poly) :
    angular p = rr * lap p - Euler (Euler p) - Euler p := by
  simp only [angular, L, Euler, rr, lap, Fin.sum_univ_three, map_add, map_sub,
    pderiv_mul, pderiv_X, Pi.single_apply]
  norm_num
  ring

lemma scalar (p : Poly) {l : ℕ} (hh : p.IsHomogeneous l) (hz : lap p = 0) :
    angular p = -((l:Poly) * (l+1)) * p := by
  have he : Euler p = (l:Poly) * p := by
    exact hh.sum_X_mul_pderiv.trans (nsmul_eq_mul ..)
  have he' : Euler ((l:Poly) * p) = (l:Poly) * Euler p := by
    rw [← map_natCast (C : ℂ →+* Poly)]
    simp only [Euler, pderiv_C_mul, Finset.mul_sum, mul_left_comm (X _)]
  rw [expand, hz, he, he', he]
  ring

lemma eigen {l : ℕ} {f : S → ℂ} (h : Pattern l f) : Eigen l f := by
  obtain ⟨p, hh, hz, rfl⟩ := h
  exact ⟨p, rfl, fun x => by simp [value, scalar p hh hz]⟩

end Arche.Lessons.Astra.ClaimsDevAnaSphereOneFactorHalfAGlobe1.Harmonic
