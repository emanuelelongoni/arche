import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.ReachedFromTwo.Claim4

/-!
Certificate for the claim `m4` of `dev.nt.division.linear-equation.reached-from-two`, stated in the
section "None of them is the first" and the pause after it.
-/

/-- The solutions `(x, y)` of `ax + by = c` in integers. -/
def solutions (a b c : ℤ) : Set (ℤ × ℤ) := {p | a * p.1 + b * p.2 = c}

/-- The claim `m4`. -/
theorem certificate :
    -- for `c ≠ 0` the sum of two solutions is not a solution, but it solves the equation with `2c`
    (∀ a b c : ℤ, c ≠ 0 → ∀ A ∈ solutions a b c, ∀ B ∈ solutions a b c,
      A + B ∉ solutions a b c ∧ A + B ∈ solutions a b (2 * c)) ∧
    -- if `A`, `B`, `C` are solutions, then `A + B - C` is one (for every `c`)
    (∀ a b c : ℤ, ∀ A ∈ solutions a b c, ∀ B ∈ solutions a b c, ∀ C ∈ solutions a b c,
      A + B - C ∈ solutions a b c) ∧
    -- (1, 1) and (6, -2) solve `3x + 5y = 8`
    ((1, 1) ∈ solutions 3 5 8 ∧ (6, -2) ∈ solutions 3 5 8) ∧
    -- their midpoint is (7/2, -1/2)
    ((1 / 2 : ℚ) • (((1, 1) : ℚ × ℚ) + (6, -2)) = (7 / 2, -1 / 2)) ∧
    -- it solves the equation in rational numbers
    (3 * (7 / 2 : ℚ) + 5 * (-1 / 2) = 8) ∧
    -- neither of its coordinates is an integer
    (¬∃ k : ℤ, (k : ℚ) = 7 / 2) ∧ ¬∃ k : ℤ, (k : ℚ) = -1 / 2 := by
  refine ⟨?_, ?_, by norm_num [solutions], by norm_num, by norm_num, ?_, ?_⟩
  · intro a b c hc A hA B hB
    simp only [solutions, Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add] at *
    have h : a * (A.1 + B.1) + b * (A.2 + B.2) = 2 * c := by linear_combination hA + hB
    exact ⟨by omega, h⟩
  · intro a b c A hA B hB C hC
    simp only [solutions, Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
      Prod.snd_sub] at *
    linear_combination hA + hB - hC
  · rintro ⟨k, hk⟩
    have h : (2 * k : ℚ) = 7 := by linarith
    have h' : 2 * k = 7 := by exact_mod_cast h
    omega
  · rintro ⟨k, hk⟩
    have h : (2 * k : ℚ) = -1 := by linarith
    have h' : 2 * k = -1 := by exact_mod_cast h
    omega

end Arche.Developments.ReachedFromTwo.Claim4
