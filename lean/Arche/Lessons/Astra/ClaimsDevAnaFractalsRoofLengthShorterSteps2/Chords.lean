import Arche.Lessons.Astra.ClaimsDevAnaFractalsRoofLengthShorterSteps2.Shared

/-! Successive midpoint heights and the four quarter-chords. -/

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaFractalsRoofLengthShorterSteps2.Chords

open Filter Topology Finset
open Shared

/-- Heights in the order in which the three cells are halved. -/
theorem three_heights :
    let T := roof (1/2)
    T 0 = 0 ∧ T (1/2) = 1/2 ∧ T (1/4) = 1/2 ∧ T (3/8) = 5/8 ∧
    (T (1/4) + T (3/8)) / 2 = 9/16 ∧ T (5/16) = 5/8 := by
  have mid := middle (r := 1/2) (by norm_num) (by norm_num)
  have a := mid 0 0
  have b := mid 1 0
  have c := mid 2 1
  have d := mid 3 2
  dsimp only
  norm_num [node] at a b c d
  exact ⟨zero _, a, by linarith, by linarith, by linarith, by linarith⟩

end Arche.Lessons.Astra.ClaimsDevAnaFractalsRoofLengthShorterSteps2.Chords
