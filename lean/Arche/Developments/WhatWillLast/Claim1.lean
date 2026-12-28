import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.WhatWillLast.Claim1

/-!
Certificate for the claim `m1` of `dev.nt.padic.hensel.what-will-last`, stated in the opening.

The remainders modulo `m` are the elements of `ZMod m`, and a root modulo `m` is an `x` in `ZMod m`
with `x ^ 2 = 17`.
-/

set_option maxRecDepth 20000 in
/-- The claim `m1`, with the remark of the opening on the squares of 1, 15, 17 and 31. -/
theorem certificate :
    -- modulo 16, 32, 64 and 128 these are all the roots, and each of them is one
    (∀ x : ZMod 16, x ^ 2 = 17 ↔ x = 1 ∨ x = 7 ∨ x = 9 ∨ x = 15) ∧
    (∀ x : ZMod 32, x ^ 2 = 17 ↔ x = 7 ∨ x = 9 ∨ x = 23 ∨ x = 25) ∧
    (∀ x : ZMod 64, x ^ 2 = 17 ↔ x = 9 ∨ x = 23 ∨ x = 41 ∨ x = 55) ∧
    (∀ x : ZMod 128, x ^ 2 = 17 ↔ x = 23 ∨ x = 41 ∨ x = 87 ∨ x = 105) ∧
    -- modulo 32 the squares of 1 and 15, and of 17 and 31, are 1 and not 17
    ((1 : ZMod 32) ^ 2 = 1 ∧ (15 : ZMod 32) ^ 2 = 1 ∧ (17 : ZMod 32) ^ 2 = 1 ∧
      (31 : ZMod 32) ^ 2 = 1 ∧ (1 : ZMod 32) ≠ 17) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩

end Arche.Developments.WhatWillLast.Claim1
