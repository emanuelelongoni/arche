import Mathlib.GroupTheory.GroupAction.Transitive
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic

/-! The natural action of `S₃` on three letters. -/

namespace Arche.Lessons.Catalogue.Actions.NaturalActionOfS3

open Equiv

/-- Atom: `grp.actions.natural-action-s3.nonfree.proof`. The letters 1, 2, 3 are `0, 1, 2`, so the
transposition `(2 3)` is `swap 1 2`. -/
theorem not_free : (∀ (σ : Perm (Fin 3)) (i : Fin 3), σ • i = σ i) ∧
    ¬ ∀ (σ : Perm (Fin 3)) (i : Fin 3), σ • i = i → σ = 1 := by
  refine ⟨fun _ _ => rfl, fun free => ?_⟩
  have fixes : (swap 1 2 : Perm (Fin 3)) • (0 : Fin 3) = 0 :=
    swap_apply_of_ne_of_ne (by decide) (by decide)
  exact (by decide : (swap 1 2 : Perm (Fin 3)) ≠ 1) (free _ _ fixes)

/-- Atom: `grp.actions.natural-action-s3.transitive.proof`. -/
theorem transitive : (∀ (σ : Perm (Fin 3)) (i : Fin 3), σ • i = σ i) ∧
    ∀ i j : Fin 3, ∃ σ : Perm (Fin 3), σ • i = j := by
  refine ⟨fun _ _ => rfl, fun i j => ?_⟩
  by_cases h : i = j
  · exact ⟨1, by rw [one_smul, h]⟩
  · exact ⟨swap i j, swap_apply_left i j⟩

end Arche.Lessons.Catalogue.Actions.NaturalActionOfS3
