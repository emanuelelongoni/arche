import Arche.Lessons.GroupProofs.FreeWords2.Shared
import Arche.Lessons.GroupProofs.FreeWords2.ReductionOrder

/-! Uniqueness of the reduced form: the insertions in a list of moves are removed one at a time. -/

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.FreeWords2.LastInsertion

open FreeGroup Relation FreeWords1.Shared FreeWords1.FreeEquivalence Shared

variable {X : Type*}

/-- If removals carry `P y y⁻¹ Q` to a reduced word `μ`, then removals carry `P Q` to `μ`. The marked
letters `y y⁻¹` stay together until a removal destroys one of them, and that removal gives `P Q`. -/
theorem cut_out {W μ : List (X × Bool)} (h : Red W μ) (hμ : IsReduced μ) (y : X × Bool) :
    ∀ P Q : List (X × Bool), W = P ++ y :: bar y :: Q → Red (P ++ Q) μ := by
  induction h using ReflTransGen.head_induction_on with
  | refl =>
    rintro P Q rfl
    exact absurd (step_mk P y Q) (isReduced_iff_not_step.mp hμ _)
  | head s k ih =>
    rintro P Q rfl
    rcases step_cases s with ⟨P', t, e⟩ | ⟨Q', t, e⟩ | rfl
    · exact (Red.Step.to_red t.append_right).trans (ih P' Q e)
    · exact (Red.Step.to_red t.append_left).trans (ih P Q' e)
    · exact k

/-- The stronger claim: if `w ~ μ` and `μ` is reduced, then `w` reaches `μ` by removals alone. -/
theorem red_of_freeEq {w μ : List (X × Bool)} (h : FreeEq w μ) (hμ : IsReduced μ) : Red w μ := by
  induction h using ReflTransGen.head_induction_on with
  | refl => exact .refl
  | head s _ ih =>
    rcases s with s | s
    · exact (Red.Step.to_red s).trans ih
    · obtain ⟨p, y, q, rfl, rfl⟩ := step_iff.mp s
      exact cut_out ih hμ y p q rfl

theorem at_most_one (w μ₁ μ₂ : List (X × Bool)) (h₁ : Red w μ₁) (h₂ : Red w μ₂)
    (r₁ : IsReduced μ₁) (r₂ : IsReduced μ₂) : μ₁ = μ₂ := by
  have h : FreeEq μ₁ μ₂ := (freeEq_of_red h₁).symm.trans (freeEq_of_red h₂)
  exact ((ReductionOrder.reduction_order.2.2.2.1 μ₁).mpr r₁ μ₂ (red_of_freeEq h r₂)).symm

/-- `grp.free.reduced-words.proof-cancel-the-last-insertion`: every word reduces to exactly one
reduced word; and, the stronger claim of the text, a reduced word that is freely equivalent to `w`
is reached from `w` by removals alone. -/
theorem unique_by_cutting_insertions : UniqueReducedForm X ∧
    ∀ w μ : List (X × Bool), FreeEq w μ → IsReduced μ → Red w μ :=
  ⟨.of_atMostOne ReductionOrder.exists_reduced at_most_one, fun _ _ => red_of_freeEq⟩

end Arche.Lessons.GroupProofs.FreeWords2.LastInsertion
