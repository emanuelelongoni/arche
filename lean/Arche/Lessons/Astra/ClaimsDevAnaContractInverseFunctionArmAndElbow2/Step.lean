import Mathlib
open Filter Topology
namespace Arche.Lessons.Astra.ClaimsDevAnaContractInverseFunctionArmAndElbow2.Step
abbrev E := ℝ × ℝ
def f (z : E) : E := (z.1+z.2^2,z.2+z.1^2)
def goal : E := (0.1,0.2)
def step (z : E) := z + (goal - f z)

theorem certificate :
    HasFDerivAt f (ContinuousLinearMap.id ℝ E) 0 ∧
    step 0 = goal ∧ f goal = (0.14,0.21) ∧ goal - f goal = (-0.04,-0.01) ∧
    step (step 0) = (3/50,19/100) := by
  have a := hasFDerivAt_fst (𝕜 := ℝ) (p := (0:E))
  have b := hasFDerivAt_snd (𝕜 := ℝ) (p := (0:E))
  refine ⟨?_,?_⟩
  · convert (a.add (b.pow 2)).prodMk (b.add (a.pow 2)) using 1
    · rfl
    ext <;> simp
  norm_num [step,f,goal,Prod.ext_iff]
end Arche.Lessons.Astra.ClaimsDevAnaContractInverseFunctionArmAndElbow2.Step
