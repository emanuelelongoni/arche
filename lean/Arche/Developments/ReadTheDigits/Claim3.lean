import Arche.Lessons.Next.N1Factoring.Values

set_option autoImplicit false

namespace Arche.Developments.ReadTheDigits.Claim3

/-!
Certificate for the claim `m3` of `dev.ring.factoring.prime-digits.read-the-digits`: the example
`X² + X + 17`.
-/

open Polynomial
open Arche.Lessons.Next.N1Factoring

/-- The claim `m3`: `X² + X + 17` has degree `2` and the values `17, 19, 23, 29, 37` at
`0, 1, 2, 3, 4`, these are prime numbers, and the polynomial is irreducible in `ℤ[X]`. -/
theorem certificate :
    (X ^ 2 + X + 17 : ℤ[X]).natDegree = 2 ∧
    ((X ^ 2 + X + 17 : ℤ[X]).eval 0 = 17 ∧ (X ^ 2 + X + 17 : ℤ[X]).eval 1 = 19 ∧
      (X ^ 2 + X + 17 : ℤ[X]).eval 2 = 23 ∧ (X ^ 2 + X + 17 : ℤ[X]).eval 3 = 29 ∧
      (X ^ 2 + X + 17 : ℤ[X]).eval 4 = 37) ∧
    (Nat.Prime 17 ∧ Nat.Prime 19 ∧ Nat.Prime 23 ∧ Nat.Prime 29 ∧ Nat.Prime 37) ∧
    Irreducible (X ^ 2 + X + 17 : ℤ[X]) := by
  have d : (X ^ 2 + X + 17 : ℤ[X]).natDegree = 2 := by compute_degree!
  refine ⟨d, by norm_num, by norm_num, ?_⟩
  refine Values.criterion _ (by omega) {0, 1, 2, 3, 4} ?_ (by rw [d]; decide)
  intro m hm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl <;> norm_num

end Arche.Developments.ReadTheDigits.Claim3
