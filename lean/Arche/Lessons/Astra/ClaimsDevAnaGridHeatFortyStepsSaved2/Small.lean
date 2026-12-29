import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaGridHeatFortyStepsSaved2.Small

def step (s left center right : ℝ) :=
  s * left + (1 - 2*s) * center + s * right

def start (j : ℤ) : ℝ := if j = 2 then 8 else if j = 3 then 4 else 0

noncomputable def after (j : ℤ) := step (1/4) (start (j-1)) (start j) (start (j+1))

theorem three_places :
    after 1 = 2 ∧ after 2 = 5 ∧ after 3 = 4 ∧ after 4 = 1 ∧
    after 1 + after 2 + after 3 + after 4 = start 2 + start 3 ∧
    ∀ j : ℤ, j < 1 ∨ 4 < j → after j = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [after, step, start]
  · norm_num [after, step, start]
  · norm_num [after, step, start]
  · norm_num [after, step, start]
  · norm_num [after, step, start]
  · intro j hj
    unfold after step start
    split_ifs <;> first | omega | norm_num

def implicitStep (a b c : ℝ) :=
  a = 4 + (c - 2*a + b) ∧ b = 0 + (a - 2*b + c) ∧ c = 0 + (b - 2*c + a)

theorem ring_of_three :
    step 1 0 4 0 = -4 ∧ step 1 4 0 0 = 4 ∧ step 1 0 0 4 = 4 ∧
    ∀ a b c : ℝ, implicitStep a b c ↔ a = 2 ∧ b = 1 ∧ c = 1 := by
  refine ⟨by norm_num [step], by norm_num [step], by norm_num [step], ?_⟩
  intro a b c
  constructor
  · rintro ⟨ha,hb,hc⟩
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨rfl,rfl,rfl⟩
    norm_num [implicitStep]

end Arche.Lessons.Astra.ClaimsDevAnaGridHeatFortyStepsSaved2.Small
