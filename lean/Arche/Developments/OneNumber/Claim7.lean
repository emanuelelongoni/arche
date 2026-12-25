import Arche.Lessons.Category.PairingSchemes
import Mathlib.Data.ZMod.Basic

set_option autoImplicit false

namespace Arche.Developments.OneNumber.Claim7

/-!
Certificate for the claim `m7` of `dev.cat.pairing.cantor.one-number-two-answers`, stated in the sentence "For
the remainders modulo 6 as codes". `ZMod n` is the set of the remainders modulo `n` with addition and
multiplication modulo `n`, and `o.val` is the remainder `o` as a number from `0` to `n - 1`.
-/

open Arche.Lessons.Category.PairingSchemes (IsScheme)

/-- The remainder modulo 2 of a remainder modulo 6. -/
def mod2 (o : ZMod 6) : ZMod 2 := (o.val : ZMod 2)

/-- The remainder modulo 3 of a remainder modulo 6. -/
def mod3 (o : ZMod 6) : ZMod 3 := (o.val : ZMod 3)

/-- The claim `m7`. -/
theorem certificate :
    -- the two projections are the remainders modulo 2 and modulo 3
    (∀ o, (mod2 o).val = o.val % 2 ∧ (mod3 o).val = o.val % 3) ∧
    -- they belong to a pairing scheme
    (∃ pr : ZMod 2 → ZMod 3 → ZMod 6, IsScheme pr mod2 mod3) ∧
    -- to add codes entry by entry is to add modulo 6
    (∀ pr : ZMod 2 → ZMod 3 → ZMod 6, IsScheme pr mod2 mod3 →
      (∀ o o', pr (mod2 o + mod2 o') (mod3 o + mod3 o') = o + o') ∧
      ∀ x y x' y', pr x y + pr x' y' = pr (x + x') (y + y')) ∧
    (∀ o o' : ZMod 6, (o + o').val = (o.val + o'.val) % 6) := by
  have add2 : ∀ o o' : ZMod 6, mod2 (o + o') = mod2 o + mod2 o' := by decide
  have add3 : ∀ o o' : ZMod 6, mod3 (o + o') = mod3 o + mod3 o' := by decide
  refine ⟨by decide, ⟨fun x y => ((3 * x.val + 4 * y.val : ℕ) : ZMod 6), by decide, by decide,
    by decide⟩, fun pr h => ?_, ZMod.val_add⟩
  have entry (o o' : ZMod 6) : pr (mod2 o + mod2 o') (mod3 o + mod3 o') = o + o' := by
    rw [← add2, ← add3, h.code]
  refine ⟨entry, fun x y x' y' => ?_⟩
  rw [← entry, h.left, h.left, h.right, h.right]

end Arche.Developments.OneNumber.Claim7
