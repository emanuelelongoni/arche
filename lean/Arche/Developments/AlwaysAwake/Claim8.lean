import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace Arche.Developments.AlwaysAwake.Claim8

/-!
Certificate for the claim `m8` of `dev.logic.sentences.quantifiers.always-awake`, stated in the problem
"Play it". The natural numbers begin with 0. For each sentence the winning answer is stated first.
-/

/-- With `y = 8` the product is never 7. -/
theorem eight (x z : ℕ) : (x + 8) * z ≠ 7 := by
  intro h
  rcases z.eq_zero_or_pos with rfl | hz
  · simp at h
  · have := Nat.le_mul_of_pos_right (x + 8) hz
    omega

/-- The claim `m8`. -/
theorem certificate :
    -- 1. true, with the answer `y = x + 1`
    ((∀ x : ℕ, x < x + 1) ∧ ∀ x : ℕ, ∃ y, x < y) ∧
    -- 2. false: the doubter answers `x = y`
    ((∀ y : ℕ, ¬ y < y) ∧ ¬ ∃ y : ℕ, ∀ x, x < y) ∧
    -- 3. true, with `x = 0`
    ((∀ y : ℕ, 0 ≤ y) ∧ ∃ x : ℕ, ∀ y, x ≤ y) ∧
    -- 4. true, with `y = x + 1`
    ((∀ x z : ℕ, x < x + 1 ∧ (z < x + 1 → z ≤ x)) ∧
      ∀ x : ℕ, ∃ y, ∀ z, x < y ∧ (z < y → z ≤ x)) ∧
    -- 5. true, with `y = 8`; a product with the factor `x + y` is 7 only if `x + y` is 1 or 7
    ((∀ x z : ℕ, (x + 8) * z ≠ 7) ∧ (∀ x y z : ℕ, (x + y) * z = 7 → x + y = 1 ∨ x + y = 7) ∧
      ∀ x : ℕ, ∃ y, ∀ z, (x + y) * z ≠ 7) ∧
    -- here even a constant answer serves
    ∃ y : ℕ, ∀ x z, (x + y) * z ≠ 7 := by
  have h4 : ∀ x z : ℕ, x < x + 1 ∧ (z < x + 1 → z ≤ x) :=
    fun x z => ⟨x.lt_succ_self, Nat.lt_succ_iff.1⟩
  exact ⟨⟨fun x => x.lt_succ_self, fun x => ⟨x + 1, x.lt_succ_self⟩⟩,
    ⟨fun y => lt_irrefl y, fun ⟨y, h⟩ => lt_irrefl y (h y)⟩,
    ⟨Nat.zero_le, 0, Nat.zero_le⟩, ⟨h4, fun x => ⟨x + 1, h4 x⟩⟩,
    ⟨eight, fun x y z h => (Nat.dvd_prime (by decide)).1 (Dvd.intro z h), fun x => ⟨8, eight x⟩⟩,
    8, eight⟩

end Arche.Developments.AlwaysAwake.Claim8
