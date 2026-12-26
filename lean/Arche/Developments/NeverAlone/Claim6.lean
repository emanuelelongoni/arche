import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

set_option autoImplicit false

namespace Arche.Developments.NeverAlone.Claim6

/-!
Certificate for the claim `m6` of `dev.nt.quadratic.product.never-alone`, stated in the problem
"For which primes is three a square?". The proof uses Mathlib's law of quadratic reciprocity.
-/

/-- Modulo 3 the number `p` is a square exactly if it leaves the remainder 0 or 1. -/
theorem square_three (p : ℕ) : IsSquare (p : ZMod 3) ↔ p % 3 ≠ 2 := by
  have key : ∀ n : Fin 3, IsSquare ((n : ℕ) : ZMod 3) ↔ (n : ℕ) ≠ 2 := by decide
  have h := key ⟨p % 3, Nat.mod_lt _ (by norm_num)⟩
  rwa [ZMod.natCast_mod] at h

/-- The claim `m6`. The second part says the same with integers. -/
theorem certificate (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (h3 : p ≠ 3) :
    (IsSquare (3 : ZMod p) ↔ p % 12 = 1 ∨ p % 12 = 11) ∧
    ((∃ x : ℤ, x ^ 2 ≡ 3 [ZMOD p]) ↔ p % 12 = 1 ∨ p % 12 = 11) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left h2
  have n3 : p % 3 ≠ 0 := fun h =>
    h3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h)).symm
  have main : IsSquare (3 : ZMod p) ↔ p % 12 = 1 ∨ p % 12 = 11 := by
    have c : p % 4 = 1 ∨ p % 4 = 3 := by omega
    rcases c with c | c
    · have e := ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (q := 3) c (by norm_num)
      rw [square_three] at e
      push_cast at e
      rw [e]; omega
    · have e := ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three (q := 3) c (by norm_num) h3
      rw [square_three] at e
      push_cast at e
      rw [e]; omega
  refine ⟨main, Iff.trans ?_ main⟩
  constructor
  · rintro ⟨x, hx⟩
    have e := (ZMod.intCast_eq_intCast_iff _ _ p).mpr hx
    push_cast at e
    exact ⟨x, by rw [← e, sq]⟩
  · rintro ⟨x, hx⟩
    obtain ⟨x, rfl⟩ := ZMod.intCast_surjective x
    refine ⟨x, (ZMod.intCast_eq_intCast_iff _ _ p).mp ?_⟩
    push_cast; rw [hx, sq]

end Arche.Developments.NeverAlone.Claim6
