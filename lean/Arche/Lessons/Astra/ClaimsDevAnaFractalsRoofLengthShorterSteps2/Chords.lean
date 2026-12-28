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

/-- Convert the slope on a dyadic cell to the usual difference quotient. -/
lemma quotient (r : ℝ) (n j : ℕ) : slope r n j =
    (roof r (node n (j+1)) - roof r (node n j)) / (node n (j+1) - node n j) := by
  rw [width, Shared.slope, one_div, div_inv_eq_mul, mul_comm]

theorem four_quarters :
    let r : ℝ := 3/4
    slope r 1 0 = 1 ∧ slope r 1 1 = -1 ∧
    slope r 2 0 = 5/2 ∧ slope r 2 1 = -1/2 ∧
    slope r 2 2 = 1/2 ∧ slope r 2 3 = -5/2 ∧
    (∀ n j, slope r n j =
      (roof r (node n (j+1)) - roof r (node n j)) / (node n (j+1) - node n j)) ∧
    (∀ n j, slope r (n+1) (2*j) = slope r n j + (3/2)^n ∧
      slope r (n+1) (2*j+1) = slope r n j - (3/2)^n) ∧
    StrictMono (fun n : ℕ => (3/2 : ℝ)^n) := by
  have l := left (r := 3/4) (by norm_num) (by norm_num)
  have u := right (r := 3/4) (by norm_num) (by norm_num)
  have a := l 0 0
  have b := u 0 0
  have c := l 1 0
  have d := u 1 0
  have e := l 1 1
  have f := u 1 1
  norm_num at a b c d e f
  refine ⟨a, b, by linarith, by linarith, by linarith, by linarith,
    quotient _, fun n j => ?_, pow_right_strictMono₀ (by norm_num)⟩
  simpa only [show (2:ℝ)*(3/4) = 3/2 by norm_num] using And.intro (l n j) (u n j)

end Arche.Lessons.Astra.ClaimsDevAnaFractalsRoofLengthShorterSteps2.Chords
