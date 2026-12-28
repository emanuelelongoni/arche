import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevGeoManifoldsRegularValueFourBars2.Line
open MeasureTheory Set Real Filter Topology
noncomputable section

/-- Coordinates of the two moving joints along the line from 0 to d. -/
def Straight (a b c d : ℝ) : Prop :=
  ∃ p q : ℝ, |p| = a ∧ |q-p| = b ∧ |d-q| = c

theorem certificate :
    ¬ Straight 3 3 4 5 ∧ Straight 2 3 4 5 ∧ Straight 1 2 3 6 ∧ ¬ Straight 2 2 3 6 := by
  refine ⟨?_,⟨-2,1,by norm_num⟩,⟨1,3,by norm_num⟩,?_⟩
  all_goals
    rintro ⟨p,q,h,k,l⟩
    rcases (abs_eq (by norm_num)).mp h with a|a <;>
      rcases (abs_eq (by norm_num)).mp k with b|b <;>
      rcases (abs_eq (by norm_num)).mp l with c|c <;> linarith

end
end Arche.Lessons.Astra.ClaimsDevGeoManifoldsRegularValueFourBars2.Line
