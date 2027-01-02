import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.TheHalfTurn.Claim3

/-!
Counting on the element `1`. The characteristic of a ring is `ringChar R`; the second part of the
certificate says that this is the number that the page defines.
-/

/-- In every ring `n r = (n 1) r` for every integer `n`. The characteristic is the least `k ≥ 1` with
`k 1 = 0`, or `0` if there is none. For an integer `n` one has `n 1 = 0` exactly if the characteristic
divides `n`. The characteristic of `ℤ/n` is `n` for `n ≥ 1`, that of `ℤ` is `0`, and that of
`ℤ/4 × ℤ/6` is `12`. -/
theorem certificate :
    (∀ (R : Type*) [Ring R],
      (∀ (n : ℤ) (r : R), n • r = (n • (1 : R)) * r) ∧
      ((∃ k : ℕ, 1 ≤ k ∧ k • (1 : R) = 0) →
        IsLeast {k : ℕ | 1 ≤ k ∧ k • (1 : R) = 0} (ringChar R)) ∧
      ((¬ ∃ k : ℕ, 1 ≤ k ∧ k • (1 : R) = 0) → ringChar R = 0) ∧
      ∀ n : ℤ, n • (1 : R) = 0 ↔ (ringChar R : ℤ) ∣ n) ∧
    (∀ n : ℕ, 1 ≤ n → ringChar (ZMod n) = n) ∧ ringChar ℤ = 0 ∧
    ringChar (ZMod 4 × ZMod 6) = 12 := by
  refine ⟨?_, fun n _ => ZMod.ringChar_zmod_n n, ringChar.eq ℤ 0 |>.symm ▸ rfl, ?_⟩
  · intro R _
    have key : ∀ k : ℕ, k • (1 : R) = 0 ↔ ringChar R ∣ k := fun k => by
      rw [nsmul_one]; exact ringChar.spec R k
    refine ⟨fun n r => by rw [smul_mul_assoc, one_mul], ?_, ?_, ?_⟩
    · rintro ⟨k, hk, h⟩
      refine ⟨⟨Nat.pos_of_dvd_of_pos ((key k).mp h) hk, (key _).mpr dvd_rfl⟩, ?_⟩
      rintro l ⟨hl, h'⟩
      exact Nat.le_of_dvd hl ((key l).mp h')
    · intro h
      by_contra h0
      exact h ⟨ringChar R, Nat.pos_of_ne_zero h0, (key _).mpr dvd_rfl⟩
    · intro n
      have := ringChar.charP R
      rw [zsmul_one, CharP.intCast_eq_zero_iff R (ringChar R)]
  · refine Nat.dvd_antisymm ((ringChar.spec _ 12).mp (by decide)) ?_
    have h := ringChar.Nat.cast_ringChar (R := ZMod 4 × ZMod 6)
    have h4 := (ZMod.natCast_eq_zero_iff _ 4).mp (congrArg Prod.fst h)
    have h6 := (ZMod.natCast_eq_zero_iff _ 6).mp (congrArg Prod.snd h)
    omega

end Arche.Developments.TheHalfTurn.Claim3
