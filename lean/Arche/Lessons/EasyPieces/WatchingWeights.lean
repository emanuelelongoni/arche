import Mathlib

/-! Certificate of `top.fixed.watching/weights`. Written by DeepSeek V4.1 Flash, read against the text by two Opus 5.6 readers. -/

namespace Arche.Lessons.EasyPieces.WatchingWeights

def height (x y : ℝ) : ℝ := x ^ 2 + 8 * y ^ 2

noncomputable def step (p : ℝ × ℝ) : ℝ × ℝ := (2 * p.2, p.1 / 4)

lemma height_step_halves (x y : ℝ) :
    height (2 * y) (x / 4) = (1 / 2) * height x y := by
  unfold height
  ring

lemma factor_unique (c : ℝ)
    (h : ∀ x y : ℝ, height (2 * y) (x / 4) = c * height x y) :
    c = 1 / 2 := by
  have h1 := h 1 0
  unfold height at h1
  norm_num at h1
  linarith

lemma step_zero_one : step (0, 1) = (2, 0) := by
  simp [step]

lemma height_zero_one : height 0 1 = 8 := by
  norm_num [height]

lemma height_two_zero : height 2 0 = 4 := by
  norm_num [height]

theorem main :
    (∀ x y : ℝ, height (2 * y) (x / 4) = (1 / 2) * height x y) ∧
    (∀ c : ℝ, (∀ x y : ℝ,
        height (2 * y) (x / 4) = c * height x y) → c = 1 / 2) ∧
    (step (0, 1) = (2, 0)) ∧
    (height 0 1 = 8 ∧ height 2 0 = 4) ∧
    ((0 : ℝ) ^ 2 + 1 ^ 2 < (2 : ℝ) ^ 2 + 0 ^ 2) ∧
    (Real.sqrt ((0 : ℝ) ^ 2 + 1 ^ 2) <
      Real.sqrt ((2 : ℝ) ^ 2 + 0 ^ 2)) := by
  refine ⟨height_step_halves, factor_unique, step_zero_one,
    ⟨height_zero_one, height_two_zero⟩, ?_, ?_⟩
  · norm_num
  · norm_num

end Arche.Lessons.EasyPieces.WatchingWeights
