import Mathlib
open Filter Topology
namespace Arche.Lessons.Astra.ClaimsDevAnaOptimisationConvexRoadAndLand2.Hollow
def f (x y : ℝ) := x^2 + y^2*(1-x)^3

theorem certificate :
    f 0 0 = 0 ∧ f 1 100 = 1 ∧
    (∀ y, f 2 y = 4-y^2 ∧ f 5 y = 25-64*y^2) ∧
    {y : ℝ | 0 < y ∧ f 2 y = f 0 0} = {2} ∧
    {y : ℝ | 0 < y ∧ f 5 y = f 0 0} = {5/8} := by
  refine ⟨by norm_num [f],by norm_num [f],fun y => ?_,?_,?_⟩
  · unfold f
    constructor <;> ring
  all_goals
    ext y
    simp only [Set.mem_ofPred_eq,Set.mem_singleton_iff,f]
    constructor
    · rintro ⟨h,e⟩
      nlinarith
    · rintro rfl
      norm_num
end Arche.Lessons.Astra.ClaimsDevAnaOptimisationConvexRoadAndLand2.Hollow
