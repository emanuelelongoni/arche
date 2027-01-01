import Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged2.Distances

/-! The mixed case. Both the single-site law and local proportions are determined. -/

namespace Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged2.Right

open Labels Band Laws Concentration Real Distances
open scoped Classical Topology
noncomputable section

theorem instance_point : distances (13/12,4/12) 13 11 20 4 21 3 := by
  norm_num [distances,pair]

theorem right_angle (P : Point) (hP : distances P 13 11 20 4 21 3) :
    localChance P (1/2) ∧
    (∀ W, admissible W → focuses W P → deep W → typical Hex W upright (1/2)) ∧
    ∃ W, admissible W ∧ focuses W P ∧ deep W := by
  obtain ⟨a,b,c⟩ := products hP
  obtain ⟨hd,hb⟩ := band_values P
  have he : D P = 3 := by linarith
  have hp : 0 < β P * η P := by linarith
  have hc : localChance P (1/2) := by
    apply local_of_seq
    intro size p hs hpos hv
    have h := bulk hs hpos (.of_forall hv) (sqrt_pos.mpr hp)
    rw [he,sub_self,zero_div,arccos_zero,div_right_comm,div_self pi_ne_zero] at h
    convert h using 2
    norm_num
  exact ⟨hc,fun _ => mixed_patch hc,exists_region (by linarith) (by linarith) hp⟩

end

end Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged2.Right
