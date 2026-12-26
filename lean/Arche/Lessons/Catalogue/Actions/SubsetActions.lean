import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Set.Card
import Mathlib.Tactic

/-! # Translation and conjugation as actions on the subsets of a group -/

namespace Arche.Lessons.Catalogue.Actions.SubsetActions

variable {G : Type*} [Group G]

/-- The two axioms of a left action of `G` on its subsets. -/
structure IsLeftAction (act : G → Set G → Set G) : Prop where
  one : ∀ S, act 1 S = S
  mul : ∀ a b S, act (a * b) S = act a (act b S)

/-- `aS` -/
def left (a : G) (S : Set G) : Set G := (fun s => a * s) '' S
/-- `aSa⁻¹` -/
def conj (a : G) (S : Set G) : Set G := (fun s => a * s * a⁻¹) '' S
/-- `Sa` -/
def right (a : G) (S : Set G) : Set G := (fun s => s * a) '' S

/-- The rule keeps the size of every subset, finite or not, and so carries the subsets with `k`
elements to subsets with `k` elements. -/
def KeepsSize (act : G → Set G → Set G) : Prop :=
  (∀ (a : G) (S : Set G), Nonempty (S ≃ act a S)) ∧
    ∀ (k : ℕ) (a : G) (S : Set G), S.Finite ∧ S.ncard = k → (act a S).Finite ∧ (act a S).ncard = k

omit [Group G] in
lemma keepsSize_of_injective (f : G → G → G) (h : ∀ a, Function.Injective (f a)) :
    KeepsSize fun (a : G) (S : Set G) => f a '' S :=
  ⟨fun a S => ⟨Equiv.Set.image (f a) S (h a)⟩, fun _ a _ hS =>
    ⟨hS.1.image _, by rw [Set.ncard_image_of_injective _ (h a), hS.2]⟩⟩

/-- Atom: `grp.actions.action-on-subsets.proof-check-the-axioms`. -/
theorem subset_actions :
    (IsLeftAction (left (G := G)) ∧ KeepsSize (left (G := G))) ∧
    (IsLeftAction (conj (G := G)) ∧ KeepsSize (conj (G := G))) ∧
    IsLeftAction (fun (a : G) S => right a⁻¹ S) ∧
    (IsLeftAction (right (G := G)) ↔ ∀ a b : G, a * b = b * a) := by
  refine ⟨⟨⟨fun S => by simp [left], fun a b S => ?_⟩,
      keepsSize_of_injective (fun a s => a * s) fun a s t e => mul_left_cancel e⟩,
    ⟨⟨fun S => by simp [conj], fun a b S => ?_⟩,
      keepsSize_of_injective (fun a s => a * s * a⁻¹) fun a s t e =>
        mul_left_cancel (mul_right_cancel e)⟩,
    ⟨fun S => by simp [right], fun a b S => ?_⟩, fun h a b => ?_, fun h => ⟨fun S => ?_, fun a b S => ?_⟩⟩
  · simp only [left, Set.image_image, mul_assoc]
  · simp only [conj, Set.image_image, mul_assoc, mul_inv_rev]
  · simp only [right, Set.image_image, mul_assoc, mul_inv_rev]
  · -- the subset `{e}` shows that the order matters
    have := h.mul a b {1}
    simpa [right] using this
  · simp [right]
  · simp only [right, Set.image_image, mul_assoc]
    rw [h a b]

end Arche.Lessons.Catalogue.Actions.SubsetActions
