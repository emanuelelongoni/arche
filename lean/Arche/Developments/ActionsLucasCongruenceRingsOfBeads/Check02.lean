import Mathlib.Data.Nat.Choose.Lucas

namespace Arche.Developments.ActionsLucasCongruenceRingsOfBeads.Check02

/-- Striking out a prime above and below does not change the remainder. -/
lemma strike (p a b : ℕ) (hp : p.Prime) : (p * a).choose (p * b) ≡ a.choose b [MOD p] :=
  haveI : Fact p.Prime := ⟨hp⟩
  Choose.choose_mul_mul_modEq_choose_nat

/-- The four remainders, found by striking out the prime above and below, for the last one twice:
`14` over `7` leaves `2` modulo `7`, `20` over `10` leaves `1` modulo `5`,
`21` over `14` leaves `3` modulo `7`, and `45` over `9` leaves `2` modulo `3`. -/
theorem certificate :
    Nat.choose 14 7 % 7 = 2 ∧ Nat.choose 20 10 % 5 = 1 ∧
    Nat.choose 21 14 % 7 = 3 ∧ Nat.choose 45 9 % 3 = 2 := by
  have h7 : Nat.Prime 7 := by decide
  have h5 : Nat.Prime 5 := by decide
  have h3 : Nat.Prime 3 := by decide
  exact ⟨(strike 7 2 1 h7).trans (by decide : Nat.choose 2 1 ≡ 2 [MOD 7]),
    (strike 5 4 2 h5).trans (by decide : Nat.choose 4 2 ≡ 1 [MOD 5]),
    (strike 7 3 2 h7).trans (by decide : Nat.choose 3 2 ≡ 3 [MOD 7]),
    ((strike 3 15 3 h3).trans (strike 3 5 1 h3)).trans
      (by decide : Nat.choose 5 1 ≡ 2 [MOD 3])⟩

end Arche.Developments.ActionsLucasCongruenceRingsOfBeads.Check02
