import Mathlib
open Filter Topology
namespace Arche.Lessons.Astra.ClaimsDevAnaLebesgueAbsolutelyContinuousClimbWithoutSlope2.Shade

open Set
noncomputable def g (x : ℝ) :=
  if x ≤ 2 then 3-x else if x ≤ 4 then x/2 else if x ≤ 6 then 6-x else (x-6)/2

theorem certificate :
    (g 0 = 3 ∧ g 2 = 1 ∧ g 4 = 2 ∧ g 6 = 0 ∧ g 8 = 1) ∧
    {x : ℝ | x ∈ Ioo (0:ℝ) 8 ∧ ∃ y ∈ Ioc x 8, g x < g y} =
      Ioo 1 4 ∪ Ioo 5 8 := by
  refine ⟨by norm_num [g],?_⟩
  ext x
  simp only [mem_ofPred_eq,mem_union,mem_Ioo,mem_Ioc]
  constructor
  · rintro ⟨⟨h,k⟩,y,⟨a,b⟩,c⟩
    unfold g at c
    split_ifs at c <;> grind
  · rintro (⟨a,b⟩|⟨a,b⟩)
    · refine ⟨⟨by linarith,by linarith⟩,4,⟨b,by norm_num⟩,?_⟩
      norm_num [g]
      split_ifs <;> linarith
    · refine ⟨⟨by linarith,b⟩,8,⟨b,le_rfl⟩,?_⟩
      norm_num [g]
      split_ifs <;> linarith
end Arche.Lessons.Astra.ClaimsDevAnaLebesgueAbsolutelyContinuousClimbWithoutSlope2.Shade
