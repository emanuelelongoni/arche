import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.OneInFive.Claim1

/-!
Certificate for the claim `m1` of `dev.lin.det.division.one-in-five`, stated in the opening and in
the section "Put the right side into a column".
-/

/-- The claim `m1`. -/
theorem certificate :
    -- the equations can be solved in integers exactly if 5 divides `2 b₁ - b₂`
    (∀ b₁ b₂ : ℤ, (∃ x y : ℤ, 3 * x + y = b₁ ∧ x + 2 * y = b₂) ↔ 5 ∣ 2 * b₁ - b₂) ∧
    -- the second test follows from the first
    (∀ b₁ b₂ : ℤ, 5 ∣ 2 * b₁ - b₂ → 5 ∣ 3 * b₂ - b₁) ∧
    -- among the five consecutive integers `m, ..., m + 4` exactly one passes the test
    (∀ b₁ m : ℤ, ∃! b₂ : ℤ, (m ≤ b₂ ∧ b₂ < m + 5) ∧ 5 ∣ 2 * b₁ - b₂) ∧
    -- the right side `(4, 3)` has the solution `x = y = 1`
    (3 * (1 : ℤ) + 1 = 4 ∧ (1 : ℤ) + 2 * 1 = 3) ∧
    -- the right side `(1, 0)` has exactly one rational solution
    (∀ x y : ℚ, (3 * x + y = 1 ∧ x + 2 * y = 0) ↔ (x = 2 / 5 ∧ y = -1 / 5)) := by
  refine ⟨fun b₁ b₂ => ⟨?_, ?_⟩, fun b₁ b₂ h => by omega, fun b₁ m => ?_, by norm_num,
    fun x y => ⟨?_, ?_⟩⟩
  · rintro ⟨x, y, rfl, rfl⟩
    exact ⟨x, by ring⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, b₁ - 3 * x, by ring, by linarith⟩
  · refine ⟨m + (2 * b₁ - m) % 5, ⟨⟨by omega, by omega⟩, by omega⟩, ?_⟩
    rintro b ⟨⟨h₁, h₂⟩, h₃⟩
    omega
  · rintro ⟨h₁, h₂⟩
    constructor <;> linarith
  · rintro ⟨rfl, rfl⟩
    norm_num

end Arche.Developments.OneInFive.Claim1
