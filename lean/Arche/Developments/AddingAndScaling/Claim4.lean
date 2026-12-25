import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Module.Basic

set_option autoImplicit false

namespace Arche.Developments.AddingAndScaling.Claim4

/-!
Certificate for the claim `m4` of `dev.lin.spaces.laws.adding-and-scaling`, stated in the pause of
the section "What the rules say about zero".

`ZMod 6` is the set of remainders on division by 6, and `r • v` is the multiple of the remainder
`v` with the integer `r`.
-/

/-- The claim `m4`. -/
theorem certificate :
    -- how integers multiply remainders: multiply, and then take the remainder
    (∀ r m : ℤ, r • (m : ZMod 6) = ((r * m : ℤ) : ZMod 6)) ∧
    -- the four laws of scaling
    (∀ v : ZMod 6, (1 : ℤ) • v = v) ∧
    (∀ (r s : ℤ) (v : ZMod 6), (r * s) • v = r • s • v) ∧
    (∀ (r s : ℤ) (v : ZMod 6), (r + s) • v = r • v + s • v) ∧
    (∀ (r : ℤ) (v w : ZMod 6), r • (v + w) = r • v + r • w) ∧
    -- twice the remainder 3 is 0, but neither 2 nor the remainder 3 is 0
    ((2 : ℤ) • (3 : ZMod 6) = 0 ∧ (2 : ℤ) ≠ 0 ∧ (3 : ZMod 6) ≠ 0) :=
  ⟨fun r m => by simp, one_smul ℤ, mul_smul, add_smul, smul_add, by decide, by decide, by decide⟩

end Arche.Developments.AddingAndScaling.Claim4
