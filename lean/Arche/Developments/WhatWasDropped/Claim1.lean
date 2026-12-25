import Arche.Developments.WhatWasDropped.Basic

set_option autoImplicit false

namespace Arche.Developments.WhatWasDropped.Claim1

/-!
Certificate for the claim `m1` of `dev.ana.deriv.newton.what-was-dropped`, stated in the opening and
in the section "What was dropped is what remains".
-/

/-- The width of the strips for the side `x`: what is missing from the area 2, divided by `2x`. -/
noncomputable def strip (x : ℝ) : ℝ := (2 - x ^ 2) / (2 * x)

/-- The claim `m1`. -/
theorem certificate :
    -- the strip solves the equation without `h²`, and no other number does
    (∀ x : ℝ, x ≠ 0 → (∀ h : ℝ, x ^ 2 + 2 * x * h = 2 ↔ h = strip x) ∧
      -- the new side is the mean of `x` and `2/x`
      x + strip x = (x + 2 / x) / 2 ∧
      -- and what was dropped is what remains
      (x + strip x) ^ 2 = 2 + strip x ^ 2) ∧
    -- the strips and the sides of the walk from 1
    (strip 1 = 1 / 2 ∧ strip (3 / 2) = -1 / 12 ∧ strip (17 / 12) = -1 / 408) ∧
    (side 1 = 3 / 2 ∧ side (3 / 2) = 17 / 12 ∧ side (17 / 12) = 577 / 408 ∧
      side (577 / 408) = 665857 / 470832) ∧
    -- by how much the areas are too large
    ((3 / 2 : ℝ) ^ 2 - 2 = 1 / 4 ∧ (17 / 12 : ℝ) ^ 2 - 2 = 1 / 144 ∧
      (577 / 408 : ℝ) ^ 2 - 2 = 1 / 408 ^ 2 ∧ (665857 / 470832 : ℝ) ^ 2 - 2 = 1 / 470832 ^ 2) ∧
    ((0.0000060 : ℝ) < 1 / 408 ^ 2 ∧ (1 / 408 ^ 2 : ℝ) < 0.0000061) ∧
    -- the last side is wrong by less than 0.000000000002
    (0 < 665857 / 470832 - √2 ∧ 665857 / 470832 - √2 < 0.000000000002) ∧
    -- ten halvings give more than three decimal places
    1000 < 2 ^ 10 := by
  refine ⟨fun x hx => ⟨fun h => ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩, by norm_num⟩
  · rw [strip, eq_div_iff (by simpa using hx)]
    constructor <;> intro e <;> linarith
  · unfold strip; field_simp; ring
  · unfold strip; field_simp; ring
  · unfold strip; norm_num
  · unfold side; norm_num
  · norm_num
  · norm_num
  · rw [sub_pos]
    exact (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  · have : (665857 / 470832 - 0.000000000002 : ℝ) < √2 :=
      Real.lt_sqrt_of_sq_lt (by norm_num)
    linarith

end Arche.Developments.WhatWasDropped.Claim1
