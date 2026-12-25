import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Nilpotent.Lemmas
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! # Which polynomials have an inverse?

Certificate for `ring.spec.polynomial-units.proof`. The coefficients are read modulo one prime ideal
at a time. -/

namespace Arche.Lessons.Next.N1Shape.PolynomialUnits

open Polynomial

variable {R : Type*} [CommRing R]

/-- Step 1: the constant term of a unit is a unit. -/
theorem constant {f g : R[X]} (h : f * g = 1) : f.coeff 0 * g.coeff 0 = 1 := by
  rw [← mul_coeff_zero, h, coeff_one, ite_eq_left rfl]

/-- Step 2: modulo a prime ideal a unit is constant. -/
theorem mem_prime {f : R[X]} (hf : IsUnit f) (P : Ideal R) (hP : P.IsPrime) {i : ℕ} (hi : i ≠ 0) :
    f.coeff i ∈ P := by
  have hu : IsUnit (f.map (Ideal.Quotient.mk P)) := hf.map (mapRingHom (Ideal.Quotient.mk P))
  have hd : (f.map (Ideal.Quotient.mk P)).natDegree = 0 := natDegree_eq_zero_of_isUnit hu
  have h0 : (f.map (Ideal.Quotient.mk P)).coeff i = 0 :=
    coeff_eq_zero_of_natDegree_lt (by rw [hd]; exact Nat.pos_of_ne_zero hi)
  rwa [coeff_map, Ideal.Quotient.eq_zero_iff_mem] at h0

/-- Step 2: an element of all prime ideals is nilpotent. -/
theorem nilpotent {f : R[X]} (hf : IsUnit f) {i : ℕ} (hi : i ≠ 0) : IsNilpotent (f.coeff i) :=
  nilpotent_iff_mem_prime.2 fun P hP => mem_prime hf P hP hi

/-- Step 3: a unit plus a sum of nilpotent terms is a unit. -/
theorem converse (n : ℕ) (a : ℕ → R) (h0 : IsUnit (a 0))
    (h : ∀ i, 1 ≤ i → i ≤ n → IsNilpotent (a i)) :
    IsUnit (∑ i ∈ Finset.range (n + 1), C (a i) * X ^ i) := by
  have term : ∀ i ∈ Finset.range n, C (a (i + 1)) * X ^ (i + 1) ∈ nilradical R[X] := by
    intro i hi
    have hn : IsNilpotent (C (a (i + 1))) :=
      (h (i + 1) (by omega) (by have := Finset.mem_range.1 hi; omega)).map C
    exact (nilradical R[X]).mul_mem_right _ (mem_nilradical.2 hn)
  have hsum : IsNilpotent (∑ i ∈ Finset.range n, C (a (i + 1)) * X ^ (i + 1)) :=
    mem_nilradical.1 (Ideal.sum_mem _ term)
  rw [Finset.sum_range_succ', pow_zero, mul_one]
  exact hsum.isUnit_add_right_of_commute (h0.map C) (Commute.all _ _)

/-- Certifies `ring.spec.polynomial-units.proof`: `a₀ + a₁X + ⋯ + aₙXⁿ` is a unit if and only if
`a₀` is a unit and `a₁, …, aₙ` are nilpotent; and the example `1 + 2X` modulo `4`. -/
theorem polynomial_units :
    (∀ (R : Type*) [CommRing R] (n : ℕ) (a : ℕ → R),
      IsUnit (∑ i ∈ Finset.range (n + 1), C (a i) * X ^ i) ↔
        IsUnit (a 0) ∧ ∀ i, 1 ≤ i → i ≤ n → IsNilpotent (a i)) ∧
    (1 + 2 * X : (ZMod 4)[X]) * (1 + 2 * X) = 1 := by
  refine ⟨fun R _ n a => ⟨fun h => ?_, fun h => converse n a h.1 h.2⟩, ?_⟩
  · have coeff : ∀ i ≤ n, (∑ j ∈ Finset.range (n + 1), C (a j) * X ^ j).coeff i = a i := by
      intro i hi
      simp only [finsetSum_coeff, coeff_C_mul_X_pow]
      rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.2 (by omega))]
    refine ⟨?_, fun i h1 hi => ?_⟩
    · obtain ⟨g, hg⟩ := h.exists_right_inv
      have := constant hg
      rw [coeff 0 n.zero_le] at this
      exact IsUnit.of_mul_eq_one _ this
    · rw [← coeff i hi]
      exact nilpotent h (by omega)
  · have four : (4 : (ZMod 4)[X]) = 0 := by
      rw [← C_ofNat, show (OfNat.ofNat 4 : ZMod 4) = 0 from by decide, C_0]
    linear_combination (X + X ^ 2) * four

end Arche.Lessons.Next.N1Shape.PolynomialUnits
