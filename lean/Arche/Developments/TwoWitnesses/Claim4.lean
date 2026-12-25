import Arche.Lessons.Next.N1Factoring.OddSquares

set_option autoImplicit false

namespace Arche.Developments.TwoWitnesses.Claim4

/-!
Certificate for the claim `m4` of `dev.ring.factoring.degree-patterns.two-witnesses`, stated in the
section "Does this always work?".
-/

open Polynomial
open Arche.Lessons.Next.N1Factoring

/-- The claim `m4`. The last part gives the factors that the page writes down modulo `2`, `3`, `5`
and `7`. -/
theorem certificate :
    (∀ p : ℕ, p.Prime → p ≠ 2 → ∀ g : (ZMod p)[X], Irreducible g →
      g ∣ (X ^ 4 + 1 : ℤ[X]).map (Int.castRingHom (ZMod p)) →
        g.natDegree = 1 ∨ g.natDegree = 2) ∧
    Irreducible (X ^ 4 + 1 : ℤ[X]) ∧
    (∀ p : ℕ, p.Prime → ∃ g k : (ZMod p)[X], g.natDegree = 2 ∧ k.natDegree = 2 ∧
      (X ^ 4 + 1 : ℤ[X]).map (Int.castRingHom (ZMod p)) = g * k) ∧
    ((X ^ 4 + 1 : (ZMod 2)[X]) = (X ^ 2 + 1) * (X ^ 2 + 1) ∧
      (X ^ 4 + 1 : (ZMod 3)[X]) = (X ^ 2 + X - 1) * (X ^ 2 - X - 1) ∧
      (X ^ 4 + 1 : (ZMod 5)[X]) = (X ^ 2 - 2) * (X ^ 2 + 2) ∧
      (X ^ 4 + 1 : (ZMod 7)[X]) = (X ^ 2 - 3 * X + 1) * (X ^ 2 + 3 * X + 1)) := by
  have zero (p : ℕ) : (p : (ZMod p)[X]) = 0 := CharP.cast_eq_zero _ p
  refine ⟨fun p hp h2 g hg hd => ?_, OddSquares.irreducible_one,
    fun p hp => (OddSquares.everywhere_split.2 p hp).2.1, ?_, ?_, ?_, ?_⟩
  · have : Fact p.Prime := ⟨hp⟩
    have h := OddSquares.factor_one h2 hg (by simpa using hd)
    have := hg.natDegree_pos
    omega
  · have h := zero 2
    push_cast at h
    linear_combination -X ^ 2 * h
  · have h := zero 3
    push_cast at h
    linear_combination X ^ 2 * h
  · have h := zero 5
    push_cast at h
    linear_combination h
  · have h := zero 7
    push_cast at h
    linear_combination X ^ 2 * h

end Arche.Developments.TwoWitnesses.Claim4
