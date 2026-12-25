import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Vandermonde

set_option autoImplicit false

namespace Arche.Developments.SeventySevenYears.Claim3

/-!
Certificate for the claim `m3` of `dev.lin.det.clever.seventy-seven-years`, stated in the section
"A matrix of powers" and in the proof from memory.

The points are numbered 0, ..., n - 1, so column `j` holds the values of a polynomial of degree `j`.
The degree of the polynomial 0 is less than every number.
-/

open Polynomial

/-- The claim `m3`. -/
theorem certificate :
    -- exactly one polynomial of degree less than `n` with given values at `n` different points
    (∀ (K : Type*) [Field K] (n : ℕ) (_ : 1 ≤ n) (x : Fin n → K), Function.Injective x →
      ∀ y : Fin n → K, ∃! p : K[X], p.degree < n ∧ ∀ i, p.eval (x i) = y i) ∧
    -- monic polynomials of the degrees 0, ..., n - 1 in place of the powers
    (∀ (R : Type*) [CommRing R] (n : ℕ) (x : Fin n → R) (p : Fin n → R[X]),
      (∀ j, (p j).Monic) → (∀ j, (p j).natDegree = j) →
      (Matrix.of fun i j => (p j).eval (x i)).det =
        (Matrix.of fun i j : Fin n => x i ^ (j : ℕ)).det) := by
  refine ⟨fun K _ n _ x hx y => ?_, fun R _ n x p hm hd => ?_⟩
  · classical
    have hinj : Set.InjOn x (Finset.univ : Finset (Fin n)) := hx.injOn
    refine ⟨Lagrange.interpolate Finset.univ x y, ⟨?_, fun i => ?_⟩, ?_⟩
    · simpa using Lagrange.degree_interpolate_lt y hinj
    · exact Lagrange.eval_interpolate_at_node y hinj (Finset.mem_univ i)
    · rintro q ⟨hq, hv⟩
      exact (Lagrange.eq_interpolate_iff y hinj).1 ⟨by simpa using hq, fun i _ => hv i⟩
  · exact (Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde x p hd hm).symm

end Arche.Developments.SeventySevenYears.Claim3
