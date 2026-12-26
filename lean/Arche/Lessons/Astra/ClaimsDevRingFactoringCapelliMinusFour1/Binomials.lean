import Arche.Lessons.Next.N1Factoring.Capelli

open Polynomial Arche.Lessons.Next.N1Factoring.Capelli

namespace Arche.Lessons.Astra.ClaimsDevRingFactoringCapelliMinusFour1.Binomials

/-- The identity holds for any pair of ring elements, in particular for X and C b
in a polynomial ring. The rational factorization requires two positive degrees. -/
theorem minus_four :
    (∀ (R : Type*) [CommRing R] (x b : R), x^4 + 4*b^4 =
      (x^2 - 2*b*x + 2*b^2) * (x^2 + 2*b*x + 2*b^2)) ∧
    ∀ n : ℕ, 1 ≤ n →
      ((∃ g h : ℚ[X], 0 < g.natDegree ∧ 0 < h.natDegree ∧ X^n + 4 = g*h) ↔ 4 ∣ n) := by
  constructor
  · intro R _ x b
    ring
  intro n hn
  have e : (X^n + 4 : ℚ[X]) = X^n - C (-4) := by rw [C_neg, sub_neg_eq_add]; rfl
  change Arche.Lessons.Next.N1Factoring.Quartic.Factors (X^n + 4 : ℚ[X]) ↔ _
  rw [e, factors_iff_not_irreducible hn, ← e, capelli.{0}.2 n hn, not_not]


/-- The existing proof extracts a power from a monic factor's constant term
and uses the coprime exponents. -/
theorem prime_case {K : Type*} [Field K] {a : K} {q : ℕ} (hq : q.Prime)
    (ha : ¬ ∃ x : K, a = x ^ q) : Irreducible (X ^ q - C a : K[X]) :=
  prime_exponent hq ha

end Arche.Lessons.Astra.ClaimsDevRingFactoringCapelliMinusFour1.Binomials
