import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaStepsStiffHastyThermometer3.Jump

noncomputable def f (x : ℝ) : ℝ := if x < 0 then 1 else -1

/-- The dissipativity inequality holds, yet the implicit step from zero
with step length one has no solution. -/
theorem certificate :
    Antitone f ∧ (∀ x w : ℝ, (f x - f w) * (x - w) ≤ 0) ∧ ¬ ∃ x : ℝ, x = f x := by
  have dec : Antitone f := by
    intro x w h
    unfold f
    split_ifs <;> linarith
  refine ⟨dec, ?_, ?_⟩
  · intro x w
    rcases le_total x w with h | h
    · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (dec h)) (sub_nonpos.mpr h)
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (dec h)) (sub_nonneg.mpr h)
  · rintro ⟨x, h⟩
    unfold f at h
    split_ifs at h <;> linarith

end Arche.Lessons.Astra.ClaimsDevAnaStepsStiffHastyThermometer3.Jump
