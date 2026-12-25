import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Positivity

set_option autoImplicit false

namespace Arche.Developments.MissingBorder.Claim12

/-!
Certificate for the claim `m12` of `dev.ana.line.supremum.the-missing-border`, stated in the solution of
the problem "A gap before 1?".
-/

/-- The numbers 0.9, 0.99, 0.999 and so on. -/
def S : Set ℝ := {x | ∃ n : ℕ, 1 ≤ n ∧ x = 1 - 1 / 10 ^ n}

/-- Whoever goes below 1 has something of the set above. -/
theorem above (b : ℝ) (hb : b < 1) : ∃ x ∈ S, b < x := by
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.2 hb)
  refine ⟨1 - 1 / 10 ^ (m + 1), ⟨m + 1, by omega, rfl⟩, ?_⟩
  have p : ((m : ℝ) + 1) < 10 ^ (m + 1) := by
    exact_mod_cast Nat.lt_pow_self (n := m + 1) (by norm_num : 1 < 10)
  have : (1 : ℝ) / 10 ^ (m + 1) < 1 / (m + 1) := one_div_lt_one_div_of_lt (by positivity) p
  linarith

/-- The claim `m12`. -/
theorem certificate :
    -- the set begins as in the text
    ((0.9 : ℝ) ∈ S ∧ (0.99 : ℝ) ∈ S ∧ (0.999 : ℝ) ∈ S) ∧
    -- 1 is the least upper bound
    IsLUB S 1 ∧
    -- no smaller number is an upper bound
    (∀ b : ℝ, b < 1 → b ∉ upperBounds S) := by
  have no : ∀ b : ℝ, b < 1 → b ∉ upperBounds S := by
    intro b hb h
    obtain ⟨x, hx, l⟩ := above b hb
    exact absurd (h hx) (not_le.2 l)
  refine ⟨⟨⟨1, le_rfl, by norm_num⟩, ⟨2, by norm_num, by norm_num⟩, ⟨3, by norm_num, by norm_num⟩⟩,
    ⟨?_, fun b h => not_lt.1 fun l => no b l h⟩, no⟩
  rintro _ ⟨n, -, rfl⟩
  have : (0 : ℝ) < 1 / 10 ^ n := by positivity
  linarith

end Arche.Developments.MissingBorder.Claim12
