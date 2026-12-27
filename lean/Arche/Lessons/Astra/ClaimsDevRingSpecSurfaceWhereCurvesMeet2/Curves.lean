import Arche.Lessons.MissingAlgebra.Primary.EgIntegerPolynomials

namespace Arche.Lessons.Astra.ClaimsDevRingSpecSurfaceWhereCurvesMeet2.Curves

open Polynomial PrimeSpectrum Arche.Lessons.MissingAlgebra.Primary.IntegerPolynomials
open Arche.Lessons.MissingAlgebra.Primary.EgIntegerPolynomials
noncomputable section

def ClosedPoint (J : Ideal ℤ[X]) := ∃ P : PrimeSpectrum ℤ[X], P.asIdeal = J ∧ IsClosed {P}

lemma criterion (J : Ideal ℤ[X]) : ClosedPoint J ↔ Shape 3 J := by
  constructor
  · rintro ⟨P,rfl,h⟩
    exact (Arche.Lessons.MissingAlgebra.Primary.EgIntegerPolynomials.closed_points P).mp h
  · intro h
    exact ⟨⟨J,shape_prime h⟩,rfl,
      (Arche.Lessons.MissingAlgebra.Primary.EgIntegerPolynomials.closed_points _).mpr h⟩

abbrev point (p : ℕ) (f : ℤ[X]) := Ideal.span {C (p : ℤ), f}

lemma minus : Shape 3 (point 5 (X - 2)) := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine ⟨5, X-2, by decide, by simpa using monic_X_sub_C (2 : ℤ), ?_, rfl⟩
  rw [show (X - 2 : ℤ[X]) = X + C (-2) by rw [C_neg,C_ofNat,sub_eq_add_neg]]
  exact irreducible_linear 5 _

lemma quad {p : ℕ} (hp : Nat.Prime p) (h : ∀ a : ZMod p, a^2 + 1 ≠ 0) :
    Shape 3 (point p F) := by
  let : Fact p.Prime := ⟨hp⟩
  refine ⟨p,F,hp,F_monic,?_,rfl⟩
  rw [show red p F = X ^ 2 + 1 by simp]
  exact irreducible_sq h

theorem closed_points :
    ¬ ClosedPoint (Ideal.span {C (5:ℤ)}) ∧ ClosedPoint (point 5 (X-2)) ∧
    ¬ ClosedPoint (Ideal.span {F}) ∧ ClosedPoint (point 3 F) ∧ ClosedPoint (point 7 X) := by
  simp only [criterion]
  refine ⟨fun h => ?_,minus,fun h => ?_,quad Nat.prime_three no_root, ?_⟩
  · exact absurd (shape_unique (show Shape 1 _ from ⟨5,by decide,rfl⟩) h) (by decide)
  · have hz : Shape 2 (Ideal.span {F}) :=
      ⟨F, by rw [F_natDegree]; decide, F_irreducible, F_monic.isPrimitive,rfl⟩
    exact absurd (shape_unique hz h) (by decide)
  · let : Fact (Nat.Prime 7) := ⟨by decide⟩
    exact ⟨7,X,by decide,monic_X,by simpa using (irreducible_X (R := ZMod 7)),rfl⟩

end
end Arche.Lessons.Astra.ClaimsDevRingSpecSurfaceWhereCurvesMeet2.Curves
