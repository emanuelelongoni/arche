import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Arche.Developments.PowersReturn.Claim4

/-!
Certificate for the claim `m4` of `dev.grp.cosets.fermat-euler.what-powers-do`, stated in the
section "How to calculate φ" and in its pause.
-/

set_option exponentiation.threshold 3000 in
/-- The claim `m4`. -/
theorem certificate :
    -- `7 ^ 2027` has 1714 decimal digits and is 43 modulo 100
    (Nat.digits 10 (7 ^ 2027)).length = 1714 ∧ 7 ^ 2027 % 100 = 43 ∧
    -- `2 ^ 2027` is 0 modulo 4, 3 modulo 25 and 28 modulo 100
    2 ^ 2027 % 4 = 0 ∧ 2 ^ 2027 % 25 = 3 ∧ 2 ^ 2027 % 100 = 28 ∧
    -- four values of the function of Euler
    Nat.totient 100 = 40 ∧ Nat.totient 25 = 20 ∧ Nat.totient 15 = 8 ∧ Nat.totient 51 = 32 := by
  refine ⟨?_, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide,
    by decide, by decide⟩
  rw [Nat.length_digits 10 _ (by norm_num) (by positivity),
    (Nat.log_eq_iff (Or.inl (by norm_num : (1713 : ℕ) ≠ 0))).2 ⟨by norm_num, by norm_num⟩]

end Arche.Developments.PowersReturn.Claim4
