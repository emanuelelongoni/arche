import Arche.Lessons.Simplicial.Brouwer

open Set Metric Arche.Lessons.Simplicial.Brouwer
namespace Arche.Lessons.Astra.ClaimsDevTopSimplicialBrouwerCrumpledSheet2.Spaces

def Fixed (X : Type) [TopologicalSpace X] := ∀ f : X → X, Continuous f → ∃ x, f x = x

abbrev RingRegion := {z : ℂ // 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2}

theorem certificate :
    Fixed (closedBall (0:ℂ) 1) ∧ ¬ Fixed (ball (0:ℂ) 1) ∧ ¬ Fixed RingRegion ∧
    ¬ Fixed ℝ ∧ Fixed (Icc (0:ℝ) 1) := by
  refine ⟨brouwer ⟨0,by simp⟩ (isCompact_closedBall _ _) (convex_closedBall _ _),
    ?_,?_,?_,brouwer ⟨0,by simp⟩ isCompact_Icc (convex_Icc _ _)⟩
  · intro h
    let e : ℂ ≃ₜ ball (0:ℂ) 1 := Homeomorph.unitBall
    obtain ⟨x,hx⟩ := h (fun z => e (e.symm z + 1)) (by fun_prop)
    have eq := congrArg e.symm hx
    simp at eq
  · intro h
    let turn : RingRegion → RingRegion := fun z => ⟨-z.val,by simpa using z.property⟩
    have ct : Continuous turn := by unfold turn; fun_prop
    obtain ⟨z,hz⟩ := h turn ct
    have eq : -z.val = z.val := congrArg Subtype.val hz
    have zero := neg_eq_self.mp eq
    have lo := z.property.1
    norm_num [zero] at lo
  · intro h
    obtain ⟨x,hx⟩ := h (fun x => x+1) (by fun_prop)
    linarith

end Arche.Lessons.Astra.ClaimsDevTopSimplicialBrouwerCrumpledSheet2.Spaces
