import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevRingRootsResultantNobodyFindsThem2.Modulo

/-- All three tests work directly in any extension. In each positive case
the root is already in the prime field. -/
theorem meet_modulo (p : ℕ) [hp : Fact p.Prime] (E : Type*) [Field E] [Algebra (ZMod p) E] :
    ((∃ x : E, x - 1 = 0 ∧ x - 4 = 0) ↔ p = 3) ∧
    ((∃ x : E, x - 2 = 0 ∧ x^2 + 1 = 0) ↔ p = 5) ∧
    ((∃ x : E, x - 2 = 0 ∧ x^3 - 1 = 0) ↔ p = 7) := by
  let : CharP E p := charP_of_injective_algebraMap' (ZMod p) p
  have vanish (q : ℕ) (hq : q.Prime) : (q : E) = 0 ↔ p = q := by
    simp [CharP.cast_eq_zero_iff E p, Nat.dvd_prime hq, hp.out.ne_one]
  have three : (3 : E) = 0 ↔ p = 3 := vanish 3 Nat.prime_three
  have five : (5 : E) = 0 ↔ p = 5 := vanish 5 Nat.prime_five
  have seven : (7 : E) = 0 ↔ p = 7 := vanish 7 Nat.prime_seven
  simp only [sub_eq_zero, exists_eq_left]
  refine ⟨?_, ?_, ?_⟩
  · rw [← three]
    constructor <;> intro e <;> linear_combination -e
  · rw [← five, ← sub_eq_zero, show (2 : E)^2 + 1 - 0 = 5 by ring]
  · rw [← seven, ← sub_eq_zero, show (2 : E)^3 - 1 = 7 by ring]

end Arche.Lessons.Astra.ClaimsDevRingRootsResultantNobodyFindsThem2.Modulo
