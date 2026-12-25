import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Arche.Developments.RemaindersKeep.Claim4

/-!
Certificate for the claim `m4` of `dev.nt.division.linear-congruence.what-remainders-keep`,
stated in the section "Nobody twice, so everybody once".

`Int.gcd c m = 1` says that `c` and `m` are coprime.
-/

/-- For coprime `c` and `m`, multiplication by `c` on the classes modulo `m` is injective. -/
theorem injective_of_coprime (m : ℕ) (c : ℤ) (h : Int.gcd c m = 1) :
    Function.Injective fun x : ZMod m => (c : ZMod m) * x := by
  intro x y hxy
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective x
  obtain ⟨b, rfl⟩ := ZMod.intCast_surjective y
  have h1 : ((c * (a - b) : ℤ) : ZMod m) = 0 := by
    push_cast
    rw [mul_sub]
    exact sub_eq_zero.2 hxy
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h1
  have h2 : (m : ℤ) ∣ a - b := Int.dvd_of_dvd_mul_right_of_gcd_one h1 (by rwa [Int.gcd_comm])
  have h3 := (ZMod.intCast_zmod_eq_zero_iff_dvd (a - b) m).2 h2
  push_cast at h3
  exact sub_eq_zero.1 h3

/-- If `[c][y] = [1]`, then `cx + my = 1` has a solution in integers. -/
theorem exists_eq_one (m : ℕ) (c : ℤ) (h : ∃ y : ZMod m, (c : ZMod m) * y = 1) :
    ∃ x y : ℤ, c * x + m * y = 1 := by
  obtain ⟨z, hz⟩ := h
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective z
  have h1 : ((1 - c * a : ℤ) : ZMod m) = 0 := by push_cast; rw [hz, sub_self]
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).1 h1
  exact ⟨a, k, by rw [← hk]; ring⟩

/-- The claim `m4`. -/
theorem certificate :
    -- `c` and `m` coprime: multiplication by `c` is injective and bijective on the classes, and
    -- there are integers `x`, `y` with `cx + my = 1`
    (∀ (m : ℕ) (c : ℤ), 1 ≤ m → Int.gcd c m = 1 →
      (Function.Injective fun x : ZMod m => (c : ZMod m) * x) ∧
      (Function.Bijective fun x : ZMod m => (c : ZMod m) * x) ∧
      ∃ x y : ℤ, c * x + m * y = 1) ∧
    -- on the integers multiplication by 2 is injective and does not reach 1
    ((Function.Injective fun x : ℤ => 2 * x) ∧ ¬ ∃ x : ℤ, 2 * x = 1) ∧
    -- the class of `c` has an inverse if and only if `c` and `m` are coprime
    (∀ (m : ℕ) (c : ℤ), 1 ≤ m → ((∃ y : ZMod m, (c : ZMod m) * y = 1) ↔ Int.gcd c m = 1)) ∧
    -- and then only one
    (∀ (m : ℕ) (c : ℤ), 1 ≤ m → Int.gcd c m = 1 → ∃! y : ZMod m, (c : ZMod m) * y = 1) ∧
    -- for a prime modulus every class other than 0 has exactly one inverse
    (∀ p : ℕ, p.Prime → ∀ x : ZMod p, x ≠ 0 → ∃! y : ZMod p, x * y = 1) ∧
    -- 7 * 43 is 1 modulo 100
    (7 * 43 : ℤ) ≡ 1 [ZMOD 100] ∧
    -- and `7x` is 5 if and only if `x` is 15
    (∀ x : ℤ, 7 * x ≡ 5 [ZMOD 100] ↔ x ≡ 15 [ZMOD 100]) := by
  have bij : ∀ (m : ℕ) (c : ℤ), 1 ≤ m → Int.gcd c m = 1 →
      Function.Bijective fun x : ZMod m => (c : ZMod m) * x := by
    intro m c hm h
    have : NeZero m := ⟨by omega⟩
    exact Finite.injective_iff_bijective.1 (injective_of_coprime m c h)
  refine ⟨fun m c hm h => ⟨injective_of_coprime m c h, bij m c hm h,
      exists_eq_one m c ((bij m c hm h).2 1)⟩, ⟨fun a b h => ?_, by omega⟩,
    fun m c hm => ⟨fun h => ?_, fun h => (bij m c hm h).2 1⟩,
    fun m c hm h => (bij m c hm h).existsUnique 1, fun p hp x hx => ?_, by decide, fun x => ?_⟩
  · simpa using h
  · obtain ⟨x, y, hxy⟩ := exists_eq_one m c h
    exact Int.isCoprime_iff_gcd_eq_one.1 ⟨x, y, by rw [← hxy]; ring⟩
  · have := Fact.mk hp
    exact ⟨x⁻¹, mul_inv_cancel₀ hx, fun y hy => (inv_eq_of_mul_eq_one_right hy).symm⟩
  · unfold Int.ModEq
    omega

end Arche.Developments.RemaindersKeep.Claim4
