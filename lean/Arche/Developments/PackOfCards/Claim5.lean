import Arche.Developments.PackOfCards.Basic

set_option autoImplicit false

open Real Filter
open scoped Topology Nat

namespace Arche.Developments.PackOfCards.Claim5

open Arche.Lessons.Series.Wallis (I recursion decrease)

/-!
Certificate for the claim `m5` of `dev.ana.series.stirling.pack-of-cards`, stated in the exercise
"Powers of the sine". The integral `I m` and its recursion (integration by parts) come from the
certificate of the atom `ana.series.wallis`.
-/

/-- The claim `m5`. -/
theorem certificate :
    (∀ m : ℕ, I m = ∫ x in (0 : ℝ)..π / 2, sin x ^ m) ∧
    -- integration by parts
    (∀ m : ℕ, ((m : ℝ) + 2) * I (m + 2) = (m + 1) * I m) ∧
    -- the even powers give the chances
    (∀ n : ℕ, I (2 * n) = π / 2 * (((2 * n)! : ℝ) / ((n ! : ℝ) * (n ! : ℝ) * 4 ^ n))) ∧
    -- the same number for all `m`
    (∀ m : ℕ, ((m : ℝ) + 1) * I m * I (m + 1) = π / 2) ∧
    -- the higher the power, the smaller the integral
    (∀ m : ℕ, I (m + 1) ≤ I m) ∧
    (∀ m : ℕ, 1 ≤ m → π / (2 * (m + 1)) ≤ I m ^ 2 ∧ I m ^ 2 ≤ π / (2 * m)) ∧
    Tendsto (fun m : ℕ => m * I m ^ 2) atTop (𝓝 (π / 2)) := by
  refine ⟨fun _ => rfl, fun m => ?_, I_even, I_product, decrease, I_bounds, I_limit⟩
  rw [recursion]
  field_simp

end Arche.Developments.PackOfCards.Claim5
