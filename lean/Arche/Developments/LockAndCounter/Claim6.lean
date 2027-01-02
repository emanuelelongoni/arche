import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Arche.Developments.LockAndCounter.Claim6

/-!
Certificate for the claim `m6` of `dev.mod.sequences.short.lock-and-counter`, stated in the section
"Where the ends are blind": in `ℤ/4` over `ℤ/2` no choice of representatives removes the carry.

A choice is any function `s` with `s c` over `c` for each class `c`. The carry of `c` and `d` is
`s c + s d - s (c + d)`.
-/

/-- The remainder modulo `2` of an element of `ℤ/4`. -/
abbrev rem : ZMod 4 →+* ZMod 2 := ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2)

/-- The part `{0, 2}` of `ℤ/4`, as the elements with remainder `0`. -/
abbrev A : AddSubgroup (ZMod 4) := rem.toAddMonoidHom.ker

/-- By how much the sum of the chosen elements differs from the element chosen over the sum. -/
def carry {B C : Type} [AddCommGroup B] [Add C] (s : C → B) (c d : C) : B := s c + s d - s (c + d)

/-- The claim `m6`. -/
theorem certificate :
    -- `A` is `{0, 2}`, and it is what the remainder modulo `2` sends to `0`
    (∀ b : ZMod 4, b ∈ A ↔ b = 0 ∨ b = 2) ∧ (∀ b : ZMod 4, rem b = 0 ↔ b = 0 ∨ b = 2) ∧
    -- whatever is chosen: `0 + 0` has no carry only if `0` is chosen over the even class; over the
    -- odd class stands `1` or `3`; twice it is `2`, not `0`; and some carry is not `0`
    (∀ s : ZMod 2 → ZMod 4, (∀ c, rem (s c) = c) →
      (carry s 0 0 = 0 ↔ s 0 = 0) ∧ (s 1 = 1 ∨ s 1 = 3) ∧ s 1 + s 1 = 2 ∧ s 1 + s 1 ≠ 0 ∧
      ∃ c d, carry s c d ≠ 0) ∧
    -- the same with the classes of the quotient by `{0, 2}` in place of the remainders
    (∀ s : ZMod 4 ⧸ A → ZMod 4, (∀ c, (s c : ZMod 4 ⧸ A) = c) → ∃ c d, carry s c d ≠ 0) ∧
    -- with `0` and `1` chosen, only `1 + 1` has a carry, and it is `2`
    (∀ s : ZMod 2 → ZMod 4, s 0 = 0 → s 1 = 1 →
      carry s 1 1 = 2 ∧ ∀ c d, carry s c d ≠ 0 → c = 1 ∧ d = 1) ∧
    -- in `ℤ/2 × ℤ/2` with `(0, 0)` and `(0, 1)` chosen there is never one
    ∀ c d : ZMod 2, carry (fun x : ZMod 2 => ((0, x) : ZMod 2 × ZMod 2)) c d = 0 := by
  have main : ∀ s : ZMod 2 → ZMod 4, (∀ c, rem (s c) = c) →
      (carry s 0 0 = 0 ↔ s 0 = 0) ∧ (s 1 = 1 ∨ s 1 = 3) ∧ s 1 + s 1 = 2 ∧ s 1 + s 1 ≠ 0 ∧
      ∃ c d, carry s c d ≠ 0 := by unfold carry; decide
  have mem : ∀ b : ZMod 4, rem b = 0 ↔ b = 0 ∨ b = 2 := by decide
  refine ⟨mem, mem, main, fun s hs => ?_, by unfold carry; decide, by unfold carry; decide⟩
  by_contra! h
  -- without a carry `s` respects sums, and so would the choice `c ↦ s (class of c)` of remainders
  have add : ∀ c d, s (c + d) = s c + s d := fun c d => (sub_eq_zero.1 (h c d)).symm
  have over : ∀ b : ZMod 4, rem (s b) = rem b := fun b => by
    have := QuotientAddGroup.eq.1 (hs b)
    have h0 : rem (-(s b) + b) = 0 := this
    rw [map_add, map_neg, neg_add_eq_zero] at h0
    exact h0
  have two : ((1 : ZMod 4) : ZMod 4 ⧸ A) + ((1 : ZMod 4) : ZMod 4 ⧸ A) = 0 :=
    (QuotientAddGroup.eq_zero_iff (N := A) (1 + 1 : ZMod 4)).2 ((mem _).2 (by decide))
  have zero : s 0 = 0 := by simpa using add 0 0
  have key : ∀ x : ZMod 4, rem x = rem 1 → x + x ≠ 0 := by decide
  exact key _ (over 1) (by rw [← add, two, zero])

end Arche.Developments.LockAndCounter.Claim6
