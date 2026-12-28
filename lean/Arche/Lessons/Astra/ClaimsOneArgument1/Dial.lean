import Mathlib
namespace Arche.Lessons.Astra.ClaimsOneArgument1.Dial
open Set
theorem certificate {A : Type*} [TopologicalSpace A] (r : A → A → Circle) :
    (∀ a, (fun b => -r b b) ≠ r a) ∧
    (Continuous (fun b => r b b) → Continuous (fun b => -r b b)) ∧
    ∀ j : Icc (0:ℝ) 1 → Icc (0:ℝ) 1, Continuous j → ∃ x, j x = x := by
  refine ⟨?_,fun h => h.neg,?_⟩
  · intro a h
    have t : -(r a a : ℂ) = (r a a : ℂ) :=
      congrArg (fun z : Circle => (z : ℂ)) (congrFun h a)
    exact Circle.coe_ne_zero _ (by linear_combination -t / 2)
  · intro j hj
    let f (x : Icc (0:ℝ) 1) := (j x).val - x.val
    have hc : Continuous f := (continuous_subtypeVal.comp hj).sub continuous_subtypeVal
    obtain ⟨x,h⟩ := intermediate_value_univ (1 : Icc (0:ℝ) 1) 0 hc
      (show (0:ℝ) ∈ Icc (f 1) (f 0) from
        ⟨sub_nonpos.mpr (j 1).property.2,sub_nonneg.mpr (j 0).property.1⟩)
    exact ⟨x,Subtype.ext (sub_eq_zero.mp h)⟩
end Arche.Lessons.Astra.ClaimsOneArgument1.Dial
