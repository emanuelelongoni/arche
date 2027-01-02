import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.ZeroEverywhere.Claim3

/-!
Certificate for the claim `m3` of `dev.ring.spec.radical.zero-everywhere`, the second proof, with one
more letter. Mathlib's theorem on the nilpotent elements is not used: the three steps are those of the
reading.
-/

open Polynomial

variable {R : Type*} [CommRing R] {a : R}

/-- First step. The elements of `R` in a prime ideal `Q` of `R[X]` form a prime ideal, so `a` is in `Q`.
If `1 - aX` were in `Q` too, then `1` would be. -/
theorem no_prime (ha : ∀ P : Ideal R, P.IsPrime → a ∈ P) (Q : Ideal R[X]) (hQ : Q.IsPrime) :
    1 - C a * X ∉ Q := fun h => by
  have hP : (Q.comap (C : R →+* R[X])).IsPrime := hQ.comap _
  have hC : C a ∈ Q := ha _ hP
  refine hQ.ne_top ((Ideal.eq_top_iff_one _).2 ?_)
  simpa using Q.add_mem h (Q.mul_mem_right X hC)

/-- Second step. An element that lies in no maximal ideal has an inverse, because the ideal of its
multiples is then the whole ring. This is where maximal ideals are used, and that they are prime. -/
theorem inverse {A : Type*} [CommRing A] {f : A} (h : ∀ Q : Ideal A, Q.IsPrime → f ∉ Q) :
    ∃ g, f * g = 1 := by
  by_contra hn
  have hne : Ideal.span {f} ≠ ⊤ := fun ht => hn (by
    obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.1 ((Ideal.eq_top_iff_one _).1 ht)
    exact ⟨g, hg.symm⟩)
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
  exact h M hM.isPrime (hle (Ideal.mem_span_singleton_self f))

/-- Third step, by comparing coefficients: the inverse has the coefficients `aⁱ`, and it stops. -/
theorem power {g : R[X]} (h : (1 - C a * X) * g = 1) : a ^ (g.natDegree + 1) = 0 := by
  have key : ∀ i, g.coeff i = a ^ i := fun i => by
    induction i with
    | zero => simpa [sub_mul, mul_assoc] using congrArg (fun f : R[X] => f.coeff 0) h
    | succ i ih =>
      have := congrArg (fun f : R[X] => f.coeff (i + 1)) h
      simp only [sub_mul, one_mul, mul_assoc, coeff_sub, coeff_C_mul, coeff_X_mul, coeff_one,
        Nat.succ_ne_zero, ite_false, ih] at this
      rw [pow_succ]
      linear_combination this
  rw [← key, coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _)]

/-- The claim `m3`. -/
theorem certificate {R : Type*} [CommRing R] (a : R) (ha : ∀ P : Ideal R, P.IsPrime → a ∈ P) :
    -- 1 - aX lies in no prime ideal of R[X]
    (∀ Q : Ideal R[X], Q.IsPrime → 1 - C a * X ∉ Q) ∧
    -- it has an inverse
    (∃ g : R[X], (1 - C a * X) * g = 1) ∧
    -- a is nilpotent
    ∃ n : ℕ, 1 ≤ n ∧ a ^ n = 0 := by
  obtain ⟨g, hg⟩ := inverse (no_prime ha)
  exact ⟨no_prime ha, ⟨g, hg⟩, g.natDegree + 1, by omega, power hg⟩

end Arche.Developments.ZeroEverywhere.Claim3
