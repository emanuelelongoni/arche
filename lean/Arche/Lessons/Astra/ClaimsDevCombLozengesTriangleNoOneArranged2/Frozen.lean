import Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged2.Distances

/-! In the absence of a triangle the conclusion holds on a whole fixed neighborhood. -/

namespace Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged2.Frozen

open Labels Band Laws Concentration Real Distances
open scoped Classical Topology
noncomputable section

theorem instance_point : distances (1,1/12) 12 12 1 23 23 1 := by
  norm_num [distances,pair]

theorem no_triangle (P : Point) (hP : distances P 12 12 1 23 23 1) :
    localChance P 1 ∧ frozen P 1 ∧
    (∀ W, admissible W → focuses W P → typical Hex W upright 1) ∧
    ∃ W, admissible W ∧ focuses W P ∧ deep W := by
  obtain ⟨a,b,c⟩ := products hP
  obtain ⟨hd,hb⟩ := band_values P
  have hp : β P * η P = (23/144 : ℝ)^2 := by linarith
  have hr : separated P 1 := by
    refine Or.inl ⟨rfl,?_⟩
    rw [H,hp,sqrt_sq (by norm_num)]
    linarith
  have hf := frozen_patch hr
  refine ⟨at_separated hr,hf,?_,exists_region (by linarith) (by linarith) (by rw [hp];norm_num)⟩
  intro W hw he
  obtain ⟨δ,hδ,hu⟩ := hf
  exact hu W hw (he δ hδ)

end

end Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged2.Frozen
