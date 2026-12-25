import Mathlib.Data.Int.ModEq
import Mathlib.RingTheory.Coprime.Lemmas

set_option autoImplicit false

namespace Arche.Developments.RemaindersKeep.Claim9

/-!
Certificate for the claim `m9` of `dev.nt.division.linear-congruence.what-remainders-keep`,
stated in the note "Large numbers in small pieces".
-/

/-- The claim `m9`: two integers from 0 to `M - 1`, where `M` is the product of the moduli, that are
congruent modulo every one of the pairwise coprime moduli are equal. -/
theorem certificate (r : ℕ) (m : Fin r → ℕ) (_ : ∀ i, 1 ≤ m i)
    (coprime : ∀ i j, i ≠ j → Nat.Coprime (m i) (m j)) (M : ℕ) (hM : M = ∏ i, m i) (x y : ℤ)
    (hx : 0 ≤ x ∧ x ≤ (M : ℤ) - 1) (hy : 0 ≤ y ∧ y ≤ (M : ℤ) - 1)
    (h : ∀ i, x ≡ y [ZMOD m i]) : x = y := by
  have hd : (M : ℤ) ∣ y - x := by
    rw [hM]
    push_cast
    exact Fintype.prod_dvd_of_coprime (fun i j hij => Nat.isCoprime_iff_coprime.2 (coprime i j hij))
      fun i => (h i).dvd
  have := Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; omega)
  omega

end Arche.Developments.RemaindersKeep.Claim9
