import Mathlib.Data.Int.ModEq

set_option autoImplicit false

namespace Arche.Developments.RemaindersKeep.Claim5

/-!
Certificate for the claim `m5` of `dev.nt.division.linear-congruence.what-remainders-keep`,
stated in the section "Two clocks at once".
-/

/-- The claim `m5`. -/
theorem certificate :
    -- the puzzle: the three conditions hold exactly for the integers congruent to 23 modulo 105
    (∀ x : ℤ, (x ≡ 2 [ZMOD 3] ∧ x ≡ 3 [ZMOD 5] ∧ x ≡ 2 [ZMOD 7]) ↔ x ≡ 23 [ZMOD 105]) ∧
    -- no integer is 1 modulo 4 and 2 modulo 6
    (¬ ∃ x : ℤ, x ≡ 1 [ZMOD 4] ∧ x ≡ 2 [ZMOD 6]) := by
  unfold Int.ModEq
  refine ⟨fun x => ?_, ?_⟩
  · omega
  · rintro ⟨x, h1, h2⟩
    omega

end Arche.Developments.RemaindersKeep.Claim5
