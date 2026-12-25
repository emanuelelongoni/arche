import Arche.Developments.NotYetRight.Claim1
import Arche.Lessons.First.W2Sequences.Short

set_option autoImplicit false

namespace Arche.Developments.NotYetRight.Claim3

/-!
Certificate for the claim `m3` of `dev.mod.sequences.short-five.not-yet-right`, stated in the section
"What the ends do not say".

`two : ℤ/2 → ℤ/4` sends `1` to `2`, and `rem2 : ℤ/4 → ℤ/2` takes the remainder modulo `2`.
-/

open Function Arche.Lessons.First.W2Sequences.Ends Arche.Lessons.First.W2Sequences.Short
open Arche.Developments.NotYetRight.Claim1 (f g plane scale plane_apply squares exact_plane)

/-- The claim `m3`. -/
theorem certificate :
    -- the two rows, and that no additive map fits between the identities at the ends
    (two 1 = 2 ∧ rem2 1 = 1 ∧ ShortExact two rem2 ∧
      ShortExact (LinearMap.inl ℤ (ZMod 2) (ZMod 2)) (LinearMap.snd ℤ (ZMod 2) (ZMod 2)) ∧
      (¬ ∃ β : ZMod 4 →+ ZMod 2 × ZMod 2, (∀ a, β (two a) = (a, 0)) ∧ ∀ b, rem2 b = (β b).2) ∧
      IsEmpty (ZMod 4 ≃+ ZMod 2 × ZMod 2)) ∧
    -- multiplication by `2` on the first row: a map of the row to itself, `0` at the ends only
    ((∀ a : ZMod 2, 2 * two a = two (2 * a)) ∧ (∀ b : ZMod 4, 2 * rem2 b = rem2 (2 * b)) ∧
      (∀ a : ZMod 2, 2 * a = 0) ∧ (2 * 1 : ZMod 4) = 2 ∧ (2 : ZMod 4) ≠ 0) ∧
    -- many maps between multiplication by `3` and by `2`, one for each real number `t`
    (ShortExact f g ∧
      ∀ t : ℝ, (∀ x y, plane 3 t 2 (x, y) = (3 * x + t * y, 2 * y)) ∧
        (∀ x, plane 3 t 2 (f x) = f (scale 3 x)) ∧ ∀ p, scale 2 (g p) = g (plane 3 t 2 p)) := by
  refine ⟨⟨by decide, by decide, exact_four, exact_sum _ _, ?_, not_iso⟩,
    ⟨by decide, by decide, by decide, by decide, by decide⟩, exact_plane,
    fun t => ⟨plane_apply 3 t 2, squares 3 t 2⟩⟩
  rintro ⟨β, hl, -⟩
  -- `2 = 1 + 1` would go to `(1, 0)`, but `b + b = 0` in the lower group
  have h1 : β (1 + 1) = (1, 0) := hl 1
  rw [map_add, (by decide : ∀ b : ZMod 2 × ZMod 2, b + b = 0)] at h1
  exact absurd h1 (by decide)

end Arche.Developments.NotYetRight.Claim3
