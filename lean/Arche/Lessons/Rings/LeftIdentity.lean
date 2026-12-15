import Mathlib.Algebra.Ring.Basic
import Mathlib.Data.ZMod.Defs

/-! Roman III, exercise 1.6. A unit is not part of the ambient structure. -/

namespace Arche.LeftIdentity

variable {R : Type*} [NonUnitalRing R] (e : R)

/-- An independent solution. Find a difference invisible to every right factor. -/
theorem twoSided (left : ∀ a : R, e * a = a)
    (unique : ∀ u : R, (∀ a : R, u * a = a) → u = e) :
    ∀ b : R, e * b = b ∧ b * e = b := by
  intro b
  let d := b - b * e
  have difference (a : R) : d * a = 0 := by
    change (b - b * e) * a = 0
    rw [sub_mul, mul_assoc, left, sub_self]
  have candidate (a : R) : (e + d) * a = a := by
    rw [add_mul, left, difference, add_zero]
  have same : e + d = e := unique (e + d) candidate
  have vanishes : d = 0 := add_left_cancel (same.trans (add_zero e).symm)
  exact ⟨left b, (sub_eq_zero.mp vanishes).symm⟩

/-- Keep the printed order, change the final sign and correct the conclusion. -/
theorem repair (left : ∀ a : R, e * a = a)
    (unique : ∀ u : R, (∀ a : R, u * a = a) → u = e) :
    ∀ b : R, e * b = b ∧ b * e = b := by
  intro b
  have candidate (a : R) : (b * e - b + e) * a = a := by
    rw [add_mul, sub_mul, mul_assoc, left, sub_self, zero_add]
  have same : b * e - b + e = e := unique (b * e - b + e) candidate
  have cancel : b * e - b = 0 := add_right_cancel (same.trans (zero_add e).symm)
  exact ⟨left b, sub_eq_zero.mp cancel⟩

/-- Only in these two concrete examples do we start with a unit. -/
theorem fixesOne {M : Type*} [Monoid M] (u : M) (h : ∀ a : M, u * a = a) : u = 1 :=
  (mul_one u).symm.trans (h 1)

/-- Integer arithmetic refutes the proposed product at b = 0 and a = 1. -/
theorem integerTest :
    (∀ a : ℤ, (1 : ℤ) * a = a) ∧
    (∀ u : ℤ, (∀ a : ℤ, u * a = a) → u = 1) ∧
    ((0 : ℤ) * 1 - 0 - 1) * 1 = -1 ∧ ((0 : ℤ) * 1 - 0 - 1) * 1 ≠ 1 := by
  have test : ((0 : ℤ) * 1 - 0 - 1) * 1 = -1 := by decide
  exact ⟨one_mul, fixesOne, test, test.trans_ne (by decide)⟩

/-- Isolate the last inference. Even the proposed candidate is a left identity here. -/
theorem parityTest :
    (∀ a : ZMod 2, (1 : ZMod 2) * a = a) ∧
    (∀ u : ZMod 2, (∀ a : ZMod 2, u * a = a) → u = 1) ∧
    (0 : ZMod 2) * 1 - 0 - 1 = 1 ∧
    (∀ a : ZMod 2, (0 * 1 - 0 - 1) * a = a) ∧
    (0 : ZMod 2) * 1 = 0 ∧ (0 : ZMod 2) * 1 ≠ 1 := by
  have premise : (0 : ZMod 2) * 1 - 0 - 1 = 1 := by decide
  have works (a : ZMod 2) : (0 * 1 - 0 - 1) * a = a := by rw [premise, one_mul]
  have result : (0 : ZMod 2) * 1 = 0 := by decide
  exact ⟨one_mul, fixesOne, premise, works, result, result.trans_ne (by decide)⟩

end Arche.LeftIdentity
