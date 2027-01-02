import Arche.Lessons.Next.N1Circle.Sphere

namespace Arche.Lessons.Astra.ClaimsDevRingCircleSphereOneMinusHeight2.Units

open Arche.Lessons.Next.N1Circle CircleRings
open MvPolynomial (X C)

private theorem circle_real : ¬ IsUnit (mk (X 0) + mk (X 1) : Circ ℝ) := by
  let a := Real.sqrt 2 / 2
  have ha : a ^ 2 + (-a) ^ 2 = 1 := by
    unfold a
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  let v := MvPolynomial.eval ![a, -a]
  let e : Circ ℝ →+* ℝ := Ideal.Quotient.lift _ v (by
    intro f hf
    obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton.mp hf
    simp [v, show a ^ 2 + a ^ 2 = 1 by simpa using ha])
  intro hu
  apply (hu.map e).ne_zero
  rw [map_add]
  change v (X 0) + v (X 1) = 0
  simp [v]

private theorem pole {K : Type*} [Field K] (a : K) :
    ¬ IsUnit (SphereDegree.mk (X 0) + SphereDegree.mk (C a) * SphereDegree.mk (X 1)) := by
  let v := MvPolynomial.eval ![(0 : K), 0, 1]
  let e : SphereDegree.S K →+* K := Ideal.Quotient.lift _ v (by
    intro f hf
    obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton.mp hf
    simp [v, SphereDegree.h])
  intro hu
  apply (hu.map e).ne_zero
  rw [map_add, map_mul]
  change v (X 0) + v (C a) * v (X 1) = 0
  simp [v]

/-- The extra identities in the explanation. -/
theorem identities :
    (mk (X 0) + const Complex.I * mk (X 1)) * (mk (X 0) - const Complex.I * mk (X 1)) = 1 ∧
    (let x : SphereDegree.S ℂ := SphereDegree.mk (X 0)
     let y : SphereDegree.S ℂ := SphereDegree.mk (X 1)
     let z : SphereDegree.S ℂ := SphereDegree.mk (X 2)
     let i := SphereDegree.mk (C Complex.I)
     (x + i * y) * (x - i * y) = 1 - z ^ 2) ∧
    (∀ f : SphereDegree.S ℂ, IsUnit f ↔ ∃ c : ℂ, c ≠ 0 ∧ f = SphereDegree.mk (C c)) := by
  refine ⟨uUnit.val_inv, ?_, SphereDegree.isUnit_iff⟩
  have hi : SphereDegree.mk (C Complex.I) * SphereDegree.mk (C Complex.I) = -1 := by
    rw [← map_mul, ← map_mul, Complex.I_mul_I, map_neg, map_one, map_neg, map_one]
  dsimp only
  linear_combination SphereDegree.sphere_eq (K := ℂ) - SphereDegree.mk (X 1) ^ 2 * hi

/-- Classify the four units in option order. -/
theorem units_of_four_rings :
    ¬ IsUnit (mk (X 0) + mk (X 1) : Circ ℝ) ∧
    IsUnit (mk (X 0) + const Complex.I * mk (X 1)) ∧
    ¬ IsUnit (SphereDegree.mk (X 0) + SphereDegree.mk (C Complex.I) * SphereDegree.mk (X 1)) ∧
    ¬ IsUnit (SphereDegree.mk (X 0) + SphereDegree.mk (X 1) : SphereDegree.S ℝ) := by
  refine ⟨circle_real, uUnit.isUnit, pole Complex.I, ?_⟩
  simpa using pole (1 : ℝ)

end Arche.Lessons.Astra.ClaimsDevRingCircleSphereOneMinusHeight2.Units
