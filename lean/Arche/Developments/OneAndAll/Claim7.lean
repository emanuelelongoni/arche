import Mathlib.Algebra.Group.Int.Even
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Arche.Developments.OneAndAll.Claim7

/-!
Certificate for the claim `m7` of `dev.lin.spaces.solutions.one-and-all`, stated in
the problem "Only whole numbers".
-/

/-- The claim `m7`. -/
theorem certificate :
    -- all solutions of `6 x + 10 y = 2`
    (∀ x y : ℤ, 6 * x + 10 * y = 2 ↔ ∃ k : ℤ, x = 2 + 5 * k ∧ y = -1 - 3 * k) ∧
    -- all solutions of `6 x + 10 y = 0`
    (∀ x y : ℤ, 6 * x + 10 * y = 0 ↔ ∃ k : ℤ, x = 5 * k ∧ y = -3 * k) ∧
    -- the right sides that have a solution
    (∀ b : ℤ, (∃ x y : ℤ, 6 * x + 10 * y = b) ↔ Even b) := by
  refine ⟨fun x y => ⟨fun h => ⟨-(2 * y + x), by omega, by omega⟩, ?_⟩,
    fun x y => ⟨fun h => ⟨-(2 * y + x), by omega, by omega⟩, ?_⟩, fun b => ⟨?_, ?_⟩⟩
  · rintro ⟨k, rfl, rfl⟩
    ring
  · rintro ⟨k, rfl, rfl⟩
    ring
  · rintro ⟨x, y, rfl⟩
    exact ⟨3 * x + 5 * y, by ring⟩
  · rintro ⟨c, rfl⟩
    exact ⟨2 * c, -c, by ring⟩

end Arche.Developments.OneAndAll.Claim7
