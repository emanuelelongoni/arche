import Arche.Lessons.Modal.Kripke

/-!
# From the rule to a formula

The certificate of `logic.modal.false-necessity.witness`: the frame with two states.
-/

namespace Arche.Lessons.Modal.FalseNecessity

open Basic Basic.Fm

universe u v
variable {α : Type u}

/-- On the states `0` and `1`, the state `0` sees `1`, and there are no other pairs. -/
def R (w v : Fin 2) : Prop := w = 0 ∧ v = 1

/-- `V(p) = {0}`. -/
def V (_ : α) : Set (Fin 2) := {0}

lemma true_at_zero (p : α) : Truth R V 0 (var p) := rfl

lemma box_fails (p : α) : ¬ Truth R V 0 (box (var p)) := fun h =>
  one_ne_zero (show (1 : Fin 2) = 0 from h 1 ⟨rfl, rfl⟩)

/-- `p → box p` is not valid in this frame. -/
lemma not_valid (p : α) : ¬ Valid R (imp (var p) (box (var p))) := fun h =>
  box_fails p (h V 0 (true_at_zero p))

/-- So `p → box p` is not in `K`, by the easy direction of Kripke's theorem. -/
lemma not_in_K (p : α) : imp (var p) (box (var p)) ∉ (K : Set (Fm α)) := fun h =>
  not_valid p fun V => Kripke.K_sound R V h

/-- `logic.modal.false-necessity.witness`: the claim is false, over any nonempty type of variables;
`K` and `p → box p` refute it. -/
theorem claim_fails [Nonempty α] :
    ¬ ∀ L : Set (Fm α), IsNormal L → ∀ A, imp A (box A) ∈ L := fun h =>
  not_in_K (Classical.arbitrary α) (h K K_normal _)

/-- What is true: the rule for theorems, and its form for a model. -/
theorem what_is_true :
    (∀ L : Set (Fm α), IsNormal L → ∀ A ∈ L, box A ∈ L) ∧
    ∀ (W : Type v) (R : W → W → Prop) (V : α → Set W) (A : Fm α),
      TrueIn R V A → TrueIn R V (box A) :=
  ⟨fun _ h _ m => h.nec m, fun _ R V _ h => (trueIn_normal R V).nec h⟩

/-- `logic.modal.false-necessity.witness`, all parts: the two states, the formula outside `K`, the
negation of the claim and the paragraph "What is true". -/
theorem witness [Nonempty α] :
    (∀ p : α, Truth R V 0 (var p) ∧ ¬ Truth R V 0 (box (var p)) ∧
      ¬ Valid R (imp (var p) (box (var p))) ∧ imp (var p) (box (var p)) ∉ (K : Set (Fm α))) ∧
    (¬ ∀ L : Set (Fm α), IsNormal L → ∀ A, imp A (box A) ∈ L) ∧
    (∀ L : Set (Fm α), IsNormal L → ∀ A ∈ L, box A ∈ L) ∧
    ∀ (W : Type v) (R : W → W → Prop) (V : α → Set W) (A : Fm α),
      TrueIn R V A → TrueIn R V (box A) :=
  ⟨fun p => ⟨true_at_zero p, box_fails p, not_valid p, not_in_K p⟩, claim_fails,
    what_is_true.{u, v}.1, what_is_true.{u, v}.2⟩

end Arche.Lessons.Modal.FalseNecessity
