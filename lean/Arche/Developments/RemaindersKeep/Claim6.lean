import Mathlib.Data.Int.ModEq

set_option autoImplicit false

namespace Arche.Developments.RemaindersKeep.Claim6

/-!
Certificate for the claim `m6` of `dev.nt.division.linear-congruence.what-remainders-keep`,
stated in the section "One operation is missing".
-/

/-- The claim `m6`. -/
theorem certificate :
    -- the exponent may not be replaced by a congruent one
    ((1 : ℤ) ≡ 4 [ZMOD 3] ∧ ¬ (2 : ℤ) ^ 1 ≡ 2 ^ 4 [ZMOD 3]) ∧
    -- the base may
    (∀ (m a b : ℤ) (k : ℕ), a ≡ b [ZMOD m] → a ^ k ≡ b ^ k [ZMOD m]) :=
  ⟨by decide, fun _ _ _ k h => h.pow k⟩

end Arche.Developments.RemaindersKeep.Claim6
