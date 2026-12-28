import Mathlib
open Filter Topology
namespace Arche.Lessons.Astra.ClaimsDevAnaOptimisationConvexRoadAndLand2.Village
def three (x : ℝ) := |x| + |x-1| + |x-10|
def four (x : ℝ) := three x + |x-10|

theorem certificate :
    three 1 = 10 ∧ (∀ x, 10 ≤ three x ∧ (three x = 10 ↔ x = 1)) ∧
    four 1 = 19 ∧ (∀ x, 19 ≤ four x ∧ (four x = 19 ↔ x ∈ Set.Icc (1:ℝ) 10)) := by
  refine ⟨by norm_num [three],?_,by norm_num [four,three],?_⟩
  · intro x
    have pair : 10 ≤ |x| + |x-10| := by linarith [le_abs_self x,neg_le_abs (x-10)]
    unfold three
    refine ⟨by linarith [abs_nonneg (x-1)],?_,?_⟩
    · intro h
      exact sub_eq_zero.mp (abs_eq_zero.mp (by linarith [abs_nonneg (x-1)]))
    · rintro rfl
      norm_num
  intro x
  have pair : 10 ≤ |x| + |x-10| := by linarith [le_abs_self x,neg_le_abs (x-10)]
  have other : 9 ≤ |x-1| + |x-10| := by linarith [le_abs_self (x-1),neg_le_abs (x-10)]
  unfold four three
  refine ⟨by linarith,?_,?_⟩
  · intro h
    constructor <;> linarith [neg_le_abs (x-1),le_abs_self (x-10),neg_le_abs (x-10),le_abs_self (x-1)]
  · rintro ⟨a,b⟩
    rw [abs_of_nonneg (by linarith : 0 ≤ x),abs_of_nonneg (by linarith : 0 ≤ x-1),
      abs_of_nonpos (by linarith : x-10 ≤ 0)]
    ring
end Arche.Lessons.Astra.ClaimsDevAnaOptimisationConvexRoadAndLand2.Village
