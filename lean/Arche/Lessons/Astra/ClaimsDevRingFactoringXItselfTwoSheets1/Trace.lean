import Arche.Lessons.Next.N1Factoring.XItself

namespace Arche.Lessons.Astra.ClaimsDevRingFactoringXItselfTwoSheets1.Trace

open Polynomial Arche.Lessons.Next.N1Factoring.XItself
variable {R : Type*} [CommRing R]

theorem extract {f g : R[X]} (h : X = f*g) :
    let e := f.coeff 0 * g.coeff 1
    e^2 = e ∧ 1-e = f.coeff 1 * g.coeff 0 ∧
    (e = 1 → IsUnit f) ∧ (e = 0 → IsUnit g) := by
  obtain ⟨_,sum,idemp⟩ := step1 h
  refine ⟨by simpa only [pow_two] using idemp, ?_, step2 h, ?_⟩
  · linear_combination -sum
  · intro he
    apply step2 (h.trans (mul_comm f g))
    rw [he,zero_add] at sum
    exact (mul_comm _ _).trans sum

theorem construct (e : R) (he : e^2 = e) :
    let f := C e * X + C (1-e)
    let g := C (1-e) * X + C e
    X = f*g ∧ (e ≠ 0 → e ≠ 1 → ¬ IsUnit f ∧ ¬ IsUnit g) := by
  rw [pow_two] at he
  refine ⟨Arche.Lessons.Next.N1Factoring.XItself.split he, fun h0 h1 =>
    ⟨fun u => h0 (not_unit_factor he u), fun u => ?_⟩⟩
  have hc : (1-e)*(1-e) = 1-e := by linear_combination he
  exact h1 (sub_eq_zero.mp (not_unit_factor hc (by rwa [sub_sub_cancel]))).symm

end Arche.Lessons.Astra.ClaimsDevRingFactoringXItselfTwoSheets1.Trace
