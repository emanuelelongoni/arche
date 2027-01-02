import Arche.Lessons.Next.N1Factoring.Values

set_option autoImplicit false

namespace Arche.Developments.ReadTheDigits.Claim2

/-!
Certificate for the claim `m2` of `dev.ring.factoring.prime-digits.read-the-digits`: more than `2n`
prime values prove that a polynomial of degree `n` is irreducible.
-/

open Polynomial
open Arche.Lessons.Next.N1Factoring

/-- The claim `m2`. First part: `f` has integer coefficients and degree `n ≥ 1`, and `S` is a finite
set of more than `2n` integers `m` for which `|f(m)|`, written `natAbs`, is a prime number; then `f` is irreducible in
`ℤ[X]`. Second part: the same when `|f(m)|` is prime for infinitely many `m`. Third part:
`(X - 1)(X - 5)` has degree `2` and the values `5, -3, -3, 5` at `0, 2, 4, 6`, and it is not
irreducible. -/
theorem certificate :
    (∀ (f : ℤ[X]) (n : ℕ), f.natDegree = n → 1 ≤ n → ∀ S : Finset ℤ,
      (∀ m ∈ S, (f.eval m).natAbs.Prime) → 2 * n < S.card → Irreducible f) ∧
    (∀ f : ℤ[X], 1 ≤ f.natDegree → {m : ℤ | (f.eval m).natAbs.Prime}.Infinite → Irreducible f) ∧
    (((X - 1) * (X - 5) : ℤ[X]).natDegree = 2 ∧
      ((X - 1) * (X - 5) : ℤ[X]).eval 0 = 5 ∧ ((X - 1) * (X - 5) : ℤ[X]).eval 2 = -3 ∧
      ((X - 1) * (X - 5) : ℤ[X]).eval 4 = -3 ∧ ((X - 1) * (X - 5) : ℤ[X]).eval 6 = 5 ∧
      ¬ Irreducible ((X - 1) * (X - 5) : ℤ[X])) := by
  obtain ⟨h1, -, h2, h3, h4, h5, h6, -, h7⟩ := Values.primeValues
  refine ⟨h1, fun f hf inf => ?_, h2, h3, h4, h5, h6, h7⟩
  obtain ⟨S, hS, card⟩ := inf.exists_subset_card_eq (2 * f.natDegree + 1)
  exact h1 f _ rfl hf S (fun m hm => hS hm) (by omega)

end Arche.Developments.ReadTheDigits.Claim2
