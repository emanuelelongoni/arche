import Mathlib.Tactic.Abel
import Mathlib.Algebra.Group.Basic
import Mathlib.Data.ZMod.Basic

set_option autoImplicit false

namespace Arche.Developments.OneAndAll.Claim3

/-!
Certificate for the claim `m3` of `dev.lin.spaces.solutions.one-and-all`, stated in
"With remainders" and in the takeaway on groups.
-/

/-- The claim `m3`. The remainders by 12 are `ZMod 12`. -/
theorem certificate :
    -- one solution gives all, for a map between commutative groups that respects sums
    (∀ (G H : Type*) [AddCommGroup G] [AddCommGroup H] (f : G → H),
      (∀ x y, f (x + y) = f x + f y) → ∀ (b : H) (x₀ : G), f x₀ = b →
      ∀ x, f x = b ↔ ∃ k, f k = 0 ∧ x = x₀ + k) ∧
    -- multiplication by 4 among the remainders by 12 is such a map
    (∀ x y : ZMod 12, 4 * (x + y) = 4 * x + 4 * y) ∧
    -- its zeros, and the solutions of `4 x = 8`
    (∀ x : ZMod 12, 4 * x = 0 ↔ x = 0 ∨ x = 3 ∨ x = 6 ∨ x = 9) ∧
    (∀ x : ZMod 12, 4 * x = 8 ↔ x = 2 ∨ x = 5 ∨ x = 8 ∨ x = 11) := by
  refine ⟨fun G H _ _ f hf b x₀ h₀ x => ⟨fun h => ⟨x - x₀, ?_, by abel⟩, ?_⟩,
    fun x y => mul_add 4 x y, by decide, by decide⟩
  · have e := hf x₀ (x - x₀)
    rw [add_sub_cancel, h, h₀] at e
    exact left_eq_add.1 e
  · rintro ⟨k, hk, rfl⟩
    rw [hf, h₀, hk, add_zero]

end Arche.Developments.OneAndAll.Claim3
