import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum.Prime

set_option autoImplicit false

namespace Arche.Developments.PowersReturn.Claim6

/-!
Certificate for the claim `m6` of `dev.grp.cosets.fermat-euler.what-powers-do`, stated in the
section "A test that needs no factor".
-/

/-- If `p` is prime and `p - 1` divides `n`, then `a ^ n` is 1 modulo `p` for every integer `a`
coprime to `p`. -/
theorem fermat {p n : ℕ} (hp : p.Prime) (hn : p - 1 ∣ n) {a : ℤ} (ha : IsCoprime a (p : ℤ)) :
    a ^ n ≡ 1 [ZMOD p] := by
  obtain ⟨t, rfl⟩ := hn
  have := (Int.ModEq.pow_card_sub_one_eq_one hp ha).pow t
  rwa [one_pow, ← pow_mul] at this

set_option exponentiation.threshold 600 in
/-- The claim `m6`. -/
theorem certificate :
    -- `2 ^ 90` is 64 modulo 91; if 91 were prime, it would be 1; so 91 is not prime
    2 ^ 90 % 91 = 64 ∧ (Nat.Prime 91 → 2 ^ 90 % 91 = 1) ∧ ¬ Nat.Prime 91 ∧
    -- 341 = 11 * 31 passes the test with the base 2 and fails it with the base 3
    341 = 11 * 31 ∧ 2 ^ 340 % 341 = 1 ∧ 3 ^ 340 % 341 = 56 ∧
    -- 561 = 3 * 11 * 17 passes the test with every base that is coprime to it
    561 = 3 * 11 * 17 ∧ (∀ a : ℤ, IsCoprime a 561 → a ^ 560 ≡ 1 [ZMOD 561]) := by
  have h64 : 2 ^ 90 % 91 = 64 := by norm_num
  have h91 : Nat.Prime 91 → 2 ^ 90 % 91 = 1 := by
    intro hp
    have h := fermat (n := 90) hp (by norm_num) (a := 2)
      (by rw [Int.isCoprime_iff_gcd_eq_one]; decide)
    have h' : (2 : ℤ) ^ 90 % 91 = 1 := h
    exact_mod_cast h'
  refine ⟨h64, h91, fun hp => ?_, by norm_num, by norm_num, by norm_num, by norm_num,
    fun a ha => ?_⟩
  · have := h91 hp
    omega
  · have h3 := fermat (p := 3) (n := 560) (by norm_num) (by norm_num) (a := a)
      (ha.of_isCoprime_of_dvd_right (by norm_num))
    have h11 := fermat (p := 11) (n := 560) (by norm_num) (by norm_num) (a := a)
      (ha.of_isCoprime_of_dvd_right (by norm_num))
    have h17 := fermat (p := 17) (n := 560) (by norm_num) (by norm_num) (a := a)
      (ha.of_isCoprime_of_dvd_right (by norm_num))
    unfold Int.ModEq at *
    push_cast at h3 h11 h17
    omega

end Arche.Developments.PowersReturn.Claim6
