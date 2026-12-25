import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.Finite.Basic

set_option autoImplicit false

namespace Arche.Developments.PowersReturn.Claim3

/-!
Certificate for the claim `m3` of `dev.grp.cosets.fermat-euler.what-powers-do`, stated in the
section "The clock of the exponents".
-/

/-- The theorem of Euler for integers. -/
theorem euler {m : ℕ} {a : ℤ} (h : IsCoprime a (m : ℤ)) : a ^ m.totient ≡ 1 [ZMOD m] := by
  obtain ⟨u, hu⟩ := (ZMod.isUnit_intCast_iff_isCoprime a m).2 h.symm
  rw [← ZMod.intCast_eq_intCast_iff]
  push_cast
  rw [← hu, ← Units.val_pow_eq_pow_val, ZMod.pow_totient, Units.val_one]

/-- Exponents may be reduced modulo every `t` with `a ^ t` congruent to 1. -/
theorem pow_mod {m t : ℕ} {a : ℤ} (h : a ^ t ≡ 1 [ZMOD m]) (n : ℕ) :
    a ^ n ≡ a ^ (n % t) [ZMOD m] := by
  have h1 := (h.pow (n / t)).mul_right (a ^ (n % t))
  rwa [← pow_mul, ← pow_add, Nat.div_add_mod, one_pow, one_mul] at h1

/-- The claim `m3`. -/
theorem certificate (m : ℕ) (hm : 1 ≤ m) (a : ℤ) (ha : IsCoprime a (m : ℤ)) :
    -- there is a least integer `k ≥ 1` with `a ^ k` congruent to 1 modulo `m`
    (∃ k : ℕ, IsLeast {j : ℕ | 1 ≤ j ∧ a ^ j ≡ 1 [ZMOD m]} k) ∧
    -- if `k` is this integer, it divides every `n ≥ 0` with `a ^ n` congruent to 1,
    -- and in particular `φ(m)`
    (∀ k : ℕ, IsLeast {j : ℕ | 1 ≤ j ∧ a ^ j ≡ 1 [ZMOD m]} k →
      (∀ n : ℕ, a ^ n ≡ 1 [ZMOD m] → k ∣ n) ∧ k ∣ m.totient) ∧
    -- exponents that are congruent modulo `φ(m)` give powers that are congruent modulo `m`
    (∀ i j : ℕ, i ≡ j [MOD m.totient] → a ^ i ≡ a ^ j [ZMOD m]) := by
  have hdvd : ∀ k : ℕ, IsLeast {j : ℕ | 1 ≤ j ∧ a ^ j ≡ 1 [ZMOD m]} k →
      ∀ n : ℕ, a ^ n ≡ 1 [ZMOD m] → k ∣ n := by
    rintro k ⟨⟨hk, h1⟩, hmin⟩ n hn
    by_contra hnd
    have hr : 1 ≤ n % k := Nat.pos_of_ne_zero fun h0 => hnd (Nat.dvd_of_mod_eq_zero h0)
    exact absurd (hmin ⟨hr, (pow_mod h1 n).symm.trans hn⟩) (not_le.2 (Nat.mod_lt n hk))
  refine ⟨?_, fun k hk => ⟨hdvd k hk, hdvd k hk _ (euler ha)⟩, fun i j hij => ?_⟩
  · classical
    have hex : ∃ j : ℕ, 1 ≤ j ∧ a ^ j ≡ 1 [ZMOD m] := ⟨_, Nat.totient_pos.2 hm, euler ha⟩
    exact ⟨Nat.find hex, Nat.find_spec hex, fun j hj => Nat.find_min' hex hj⟩
  · have h1 := pow_mod (euler ha) i
    rw [show i % m.totient = j % m.totient from hij] at h1
    exact h1.trans (pow_mod (euler ha) j).symm

end Arche.Developments.PowersReturn.Claim3
