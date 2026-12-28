import Arche.Lessons.Astra.AnaLengthAnalysis3.Simplex
import Arche.Lessons.Astra.AnaLengthAnalysis3.CountVolume

open MeasureTheory Matrix
open Arche.Lessons.Astra.AnaLengthAnalysis3
open CountVolume Simplex

namespace Arche.Lessons.Astra.ClaimsDevAnaLebesgueLinearSlantedCat2.Tiles

/-- The columns generate the lattice as the image of the integer coefficient vectors. -/
theorem index_by_area :
    (lattice !![2,0;0,2]).index = 4 ∧
    (lattice !![4,2;6,5]).index = 8 ∧
    (lattice !![2,4;4,2]).index = 12 := by
  refine ⟨?_, ?_, ?_⟩
  all_goals
    rw [CountVolume.certificate] <;> norm_num [Matrix.det_fin_two]

theorem corners :
    volume (hull (n := 2) ![![0,0], ![4,0], ![1,3]]) = 6 ∧
    volume (hull (n := 2) ![![1,1], ![5,3], ![2,6]]) = 9 ∧
    volume (hull (n := 3) ![![0,0,0], ![1,0,0], ![1,2,0], ![1,2,3]]) = 1 := by
  refine ⟨?_, ?_, ?_⟩
  all_goals
    rw [(simplex _ _).2]
    norm_num [Matrix.det_fin_two, Matrix.det_fin_three, edges, Nat.factorial]
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    norm_num [ENNReal.toReal_div]

end Arche.Lessons.Astra.ClaimsDevAnaLebesgueLinearSlantedCat2.Tiles
