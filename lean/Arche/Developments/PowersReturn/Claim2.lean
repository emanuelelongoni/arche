import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.Finite.Basic

set_option autoImplicit false

namespace Arche.Developments.PowersReturn.Claim2

/-!
Certificate for the claim `m2` of `dev.grp.cosets.fermat-euler.what-powers-do`, stated in the
section "Who comes back".
-/

/-- The claim `m2`. -/
theorem certificate :
    -- for `m ≥ 1` and every integer `a`, some power with a positive exponent is 1 modulo `m`
    -- if and only if `a` and `m` are coprime
    (∀ m : ℕ, 1 ≤ m → ∀ a : ℤ, (∃ k : ℕ, 1 ≤ k ∧ a ^ k ≡ 1 [ZMOD m]) ↔ IsCoprime a (m : ℤ)) ∧
    -- the powers of 2 modulo 12 with exponent at least 2 are 4 for even and 8 for odd exponents
    (∀ k : ℕ, 2 ≤ k → (Even k → 2 ^ k % 12 = 4) ∧ (Odd k → 2 ^ k % 12 = 8)) := by
  refine ⟨fun m hm a => ⟨?_, fun h => ?_⟩, fun k hk => ?_⟩
  · rintro ⟨k, hk, h⟩
    obtain ⟨c, hc⟩ := h.dvd
    refine ⟨a ^ (k - 1), c, ?_⟩
    rw [← pow_succ, Nat.sub_add_cancel hk]
    linarith
  · refine ⟨m.totient, Nat.totient_pos.2 hm, ?_⟩
    have hu : IsUnit (a : ZMod m) := (ZMod.isUnit_intCast_iff_isCoprime a m).2 h.symm
    obtain ⟨u, hu⟩ := hu
    rw [← ZMod.intCast_eq_intCast_iff]
    push_cast
    rw [← hu, ← Units.val_pow_eq_pow_val, ZMod.pow_totient, Units.val_one]
  · have key : ∀ j : ℕ, 2 ^ (2 * j + 2) % 12 = 4 := by
      intro j
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [show 2 * (j + 1) + 2 = 2 * j + 2 + 2 by ring, pow_add _ (2 * j + 2)]
        omega
    constructor
    · rintro ⟨j, rfl⟩
      have := key (j - 1)
      rwa [show 2 * (j - 1) + 2 = j + j by omega] at this
    · rintro ⟨j, rfl⟩
      have := key (j - 1)
      rw [show 2 * (j - 1) + 2 = 2 * j by omega] at this
      rw [pow_succ]
      omega

end Arche.Developments.PowersReturn.Claim2
