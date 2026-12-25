import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace Arche.Developments.AtMostThree.Claim2

/-!
Certificate for the claim `m2` of `dev.lin.nearest.length.at-most-three`, stated in the section
"Does every length come from a product?".
-/

/-- The larger of `|x|` and `|y|`, for a vector `(x, y)` of the real plane. -/
noncomputable def N (v : Fin 2 → ℝ) : ℝ := max |v 0| |v 1|

/-- No bilinear form gives the squares of `N`: the rule of the parallelogram fails for
`(1, 0)` and `(0, 1)`. -/
theorem no_form (b : LinearMap.BilinForm ℝ (Fin 2 → ℝ)) : ¬ ∀ v, N v ^ 2 = b v v := by
  intro h
  have h1 := h ![1, 0]
  have h2 := h ![0, 1]
  have h3 := h (![1, 0] + ![0, 1])
  have h4 := h (![1, 0] - ![0, 1])
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply] at h3 h4
  norm_num [N] at h1 h2 h3 h4
  linarith

/-- The claim `m2`. -/
theorem certificate :
    -- `N` is positive for vectors other than 0
    (∀ v : Fin 2 → ℝ, v ≠ 0 → 0 < N v) ∧
    -- a number leaves with its absolute value
    (∀ (c : ℝ) (v : Fin 2 → ℝ), N (c • v) = |c| * N v) ∧
    -- the inequality of the triangle
    (∀ v w : Fin 2 → ℝ, N (v + w) ≤ N v + N w) ∧
    -- no inner product (symmetric, positive except for 0) gives `N`
    (¬ ∃ b : LinearMap.BilinForm ℝ (Fin 2 → ℝ),
      (∀ v w, b v w = b w v) ∧ (∀ v, v ≠ 0 → 0 < b v v) ∧ ∀ v, N v ^ 2 = b v v) ∧
    -- not even a bilinear form without these two properties does
    (¬ ∃ b : LinearMap.BilinForm ℝ (Fin 2 → ℝ), ∀ v, N v ^ 2 = b v v) := by
  refine ⟨fun v hv => ?_, fun c v => ?_, fun v w => ?_, ?_, ?_⟩
  · by_contra h
    have h' : max |v 0| |v 1| ≤ 0 := not_lt.1 h
    refine hv (funext fun i => ?_)
    fin_cases i
    · exact abs_nonpos_iff.1 ((le_max_left _ _).trans h')
    · exact abs_nonpos_iff.1 ((le_max_right _ _).trans h')
  · simp only [N, Pi.smul_apply, smul_eq_mul, abs_mul]
    exact (mul_max_of_nonneg _ _ (abs_nonneg c)).symm
  · exact max_le
      ((abs_add_le _ _).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
      ((abs_add_le _ _).trans (add_le_add (le_max_right _ _) (le_max_right _ _)))
  · rintro ⟨b, -, -, h⟩
    exact no_form b h
  · rintro ⟨b, h⟩
    exact no_form b h

end Arche.Developments.AtMostThree.Claim2
