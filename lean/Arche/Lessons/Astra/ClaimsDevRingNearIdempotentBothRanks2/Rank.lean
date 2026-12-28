import Arche.Lessons.Next.N1Near.RankIdempotents

namespace Arche.Lessons.Astra.ClaimsDevRingNearIdempotentBothRanks2.Rank

open Polynomial Arche.Lessons.Next.N1Near.RankIdempotents

theorem rank_from_the_polynomial {n : ℕ} (E : Matrix (Fin n) (Fin n) (ZMod 15))
    (h : E * E = E) (hp : phi E = C 10 * X + C 6 * X ^ 2) :
    (E.map (ZMod.castHom (by decide : 3 ∣ 15) (ZMod 3))).rank = 1 ∧
    (E.map (ZMod.castHom (by decide : 5 ∣ 15) (ZMod 5))).rank = 2 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  constructor
  · by_contra hn
    have he := at_field (ZMod.castHom (by decide : 3 ∣ 15) (ZMod 3)) h 1
    rw [ite_eq_right (Ne.symm hn), hp, coeff_add, coeff_C_mul, coeff_C_mul, coeff_X_one,
      coeff_X_pow, ite_eq_right (by decide), mul_one, mul_zero, add_zero] at he
    exact (by decide : ZMod.castHom (by decide : 3 ∣ 15) (ZMod 3) 10 ≠ 0) he
  · by_contra hn
    have he := at_field (ZMod.castHom (by decide : 5 ∣ 15) (ZMod 5)) h 2
    rw [ite_eq_right (Ne.symm hn), hp, coeff_add, coeff_C_mul, coeff_C_mul, coeff_X,
      coeff_X_pow, ite_eq_right (by decide : (2:ℕ) ≠ 1), ite_eq_left rfl, mul_one, mul_zero, zero_add] at he
    exact (by decide +revert : ZMod.castHom (by decide : 5 ∣ 15) (ZMod 5) 6 ≠ 0) he

end Arche.Lessons.Astra.ClaimsDevRingNearIdempotentBothRanks2.Rank
