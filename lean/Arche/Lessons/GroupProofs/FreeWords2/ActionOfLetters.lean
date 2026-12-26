import Arche.Lessons.GroupProofs.FreeWords2.Shared
import Arche.Lessons.GroupProofs.FreeWords2.ReductionOrder

/-! Uniqueness of the reduced form: the letters act on the reduced words from the left. -/

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.FreeWords2.ActionOfLetters

open FreeGroup FreeWords1.ReducedProduct Shared

variable {X : Type*}

/-- A reduced word below `w` is the image of the empty word under the permutation of `w`. -/
theorem eq_image {w μ : List (X × Bool)} (h : Red w μ) (r : IsReduced μ) :
    μ = (permWord w eps).1 := by
  rw [permWord_red h]
  exact (congrArg Subtype.val (permWord_eps ⟨μ, r⟩)).symm

/-- `grp.free.reduced-words.proof-van-der-waerden-action`: every word reduces to exactly one reduced
word. The second part is the formula at the end of the text: the reduced form of `w` is `σ_w(ε)`,
found in one pass over the letters of `w` from the last to the first. -/
theorem unique_by_action : UniqueReducedForm X ∧
    ∀ w : List (X × Bool), Red w (permWord w eps).1 ∧
      (permWord w eps).1 = (w.foldr act eps).1 := by
  refine ⟨.of_atMostOne ReductionOrder.exists_reduced fun w μ₁ μ₂ h₁ h₂ r₁ r₂ =>
    (eq_image h₁ r₁).trans (eq_image h₂ r₂).symm, fun w => ⟨?_, ?_⟩⟩
  · obtain ⟨μ, h, r⟩ := ReductionOrder.exists_reduced w
    rwa [← eq_image h r]
  · induction w with
    | nil => rfl
    | cons y w ih =>
      rw [permWord_cons, Equiv.Perm.mul_apply, Subtype.ext ih]
      rfl

end Arche.Lessons.GroupProofs.FreeWords2.ActionOfLetters
