import Arche.Lessons.Astra.ClaimsDevRingCircleSphereOneMinusHeight3.Section
import Arche.Lessons.Astra.ClaimsDevRingCircleSphereOneMinusHeight3.Conic
import Arche.Lessons.Astra.ClaimsDevRingCircleSphereOneMinusHeight3.RealCircle
import Arche.Lessons.Astra.ClaimsDevRingCircleSphereOneMinusHeight3.ComplexCircle
import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevRingCircleSphereOneMinusHeight3.Height

open Arche.Lessons.Next.N1Circle SphereDegree
open MvPolynomial (X C)

lemma pole (c : ℂ) (hc : c^2 = 1) : ¬ Prime (mk (C c - X 2)) := by
  intro hp
  obtain ⟨e,_,_⟩ := two_factorisations Complex.I_mul_I
  have no (b : ℂ) : ¬ mk (C c - X 2) ∣ mk (linear 0 1 b 0) := by
    rw [show mk (C c - X 2) = mk (linear c 0 0 (-1)) by simp [linear,sub_eq_add_neg]]
    intro d
    obtain ⟨k,_,bad,_,_⟩ := linear_dvd (by simp) (by simp) d
    simp at bad
  refine (hp.dvd_or_dvd ⟨mk (C c + X 2), e.trans ?_⟩).elim (no Complex.I) (no (-Complex.I))
  have h : (C c : MvPolynomial (Fin 3) ℂ)^2 = 1 := by rw [← map_pow,hc,map_one]
  rw [← map_mul,← map_mul]
  congr 1
  simp only [linear,map_one,map_neg,map_zero]
  linear_combination -h

theorem certificate (c : ℝ) :
    Prime (mk (C c - X 2)) ∧
    (Prime (mk (C (c:ℂ) - X 2)) ↔ c ≠ 1 ∧ c ≠ -1) ∧
    (Prime (CircleRings.mk (C c - X 1)) ↔ 1 < c ∨ c < -1) ∧
    ¬ Prime (CircleRings.mk (C (c:ℂ) - X 1)) := by
  refine ⟨Section.at_height _ ?_,⟨?_,?_⟩, RealCircle.real_circle c,ComplexCircle.complex_circle c⟩
  · by_cases hz : 1-c^2 = 0
    · rw [hz,map_zero,sub_zero]
      exact Sphere.cone_prime
    exact Conic.conic _ hz
  · intro hp
    constructor <;> intro h <;> subst c <;> exact pole _ (by norm_num) hp
  · rintro ⟨a,b⟩
    apply Section.at_height
    apply Conic.conic
    have h : 1-c^2 ≠ 0 := by
      rw [show 1-c^2 = -(c-1)*(c-(-1)) by ring]
      exact mul_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr a)) (sub_ne_zero.mpr b)
    exact_mod_cast h

end Arche.Lessons.Astra.ClaimsDevRingCircleSphereOneMinusHeight3.Height
