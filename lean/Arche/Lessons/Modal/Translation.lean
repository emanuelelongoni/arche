import Arche.Lessons.Modal.Finite
import Arche.Lessons.Lambda.Kripke
import Mathlib.Order.Antisymmetrization

/-!
# Gödel's translation

The certificate of `logic.modal.translation.proof`. The intuitionistic formulas `F`, their
deduction `D` and the theorem on finite Kripke models are those of `Lessons/Lambda/Kripke.lean`.
-/

namespace Arche.Lessons.Modal.Translation

open Basic Basic.Fm
open Lambda.Kripke (F D Val forces)

universe u

/-- The translation. -/
def tr : F → Fm ℕ
  | .p n => box (var n)
  | .bot => bot
  | .conj A B => and (tr A) (tr B)
  | .disj A B => or (tr A) (tr B)
  | .imp A B => box (imp (tr A) (tr B))

/-- Step 1: in an intuitionistic model, `A` is known at `w` exactly if the translation is true at
`w` in the modal model with the relation `≤` and the same `V`. -/
lemma forces_iff {W : Type} [PartialOrder W] (V : Val W) (A : F) (w : W) :
    forces V A w ↔ Truth (· ≤ ·) (fun p => {w | V.v p w}) w (tr A) := by
  induction A generalizing w with
  | p n => exact ⟨fun h v l => V.mono n l h, fun h => h w le_rfl⟩
  | bot => rfl
  | conj A B i j => rw [tr, truth_and, ← i, ← j]; rfl
  | disj A B i j => rw [tr, truth_or, ← i, ← j]; rfl
  | imp A B i j =>
    rw [tr, truth_box]
    exact forall₂_congr fun v _ => by rw [truth_imp, ← i, ← j]

section quotient
variable {W : Type} [Preorder W] (V : ℕ → Set W)

/-- The classes of states that see each other; they are ordered by the relation between
representatives. -/
abbrev Classes (W : Type) [Preorder W] : Type := Antisymmetrization W (· ≤ ·)
/-- The class of a state. -/
abbrev cls (w : W) : Classes W := toAntisymmetrization (· ≤ ·) w

/-- The truth of `box p` is kept along the relation, which is transitive. -/
lemma box_up {p : ℕ} {w v : W} (l : w ≤ v) (h : Truth (· ≤ ·) V w (box (var p))) :
    Truth (· ≤ ·) V v (box (var p)) := fun x m => h x (l.trans m)

/-- The class of `w` is in the new `V(p)` if `box p` is true at `w`; this does not depend on the
choice of `w`. -/
def quotientVal : Val (Classes W) where
  v p := Quotient.lift (fun w => Truth (· ≤ ·) V w (box (var p))) fun _ _ e =>
    propext ⟨box_up V e.1, box_up V e.2⟩
  mono p x y := by
    induction x using Quotient.inductionOn
    induction y using Quotient.inductionOn
    exact fun l => box_up V l

/-- Step 2: `A` is known at the class of `w` exactly if the translation is true at `w`. -/
lemma forces_quotient (A : F) (w : W) :
    forces (quotientVal V) A (cls w) ↔ Truth (· ≤ ·) V w (tr A) := by
  induction A generalizing w with
  | p n => rfl
  | bot => rfl
  | conj A B i j => rw [tr, truth_and, ← i, ← j]; rfl
  | disj A B i j => rw [tr, truth_or, ← i, ← j]; rfl
  | imp A B i j =>
    rw [tr, truth_box]
    constructor
    · intro h v l
      rw [truth_imp, ← i, ← j]
      exact h (cls v) l
    · intro h x
      -- All states above the class of `w` are classes of states that `w` sees.
      induction x using Quotient.inductionOn with
      | h v =>
        intro l
        have := h v l
        rwa [truth_imp, ← i, ← j] at this
end quotient

/-- Step 2 for a finite reflexive and transitive model. -/
lemma exists_quotient {W : Type} [_root_.Finite W] (R : W → W → Prop) (r : ∀ w, R w w)
    (t : ∀ u v w, R u v → R v w → R u w) (V : ℕ → Set W) :
    ∃ (U : Type) (_ : PartialOrder U) (_ : _root_.Finite U) (V' : Val U) (f : W → U),
      Function.Surjective f ∧ ∀ A w, forces V' A (f w) ↔ Truth R V w (tr A) := by
  let _ : Preorder W := { le := R, le_refl := r, le_trans := t }
  exact ⟨Classes W, inferInstance, Quotient.finite _, quotientVal V, cls,
    Quotient.mk_surjective, forces_quotient V⟩

/-- `logic.modal.translation.proof`: `A` can be deduced intuitionistically exactly if its
translation is a theorem of `S4`. -/
theorem translation (A : F) : D ∅ A ↔ tr A ∈ (S4 : Set (Fm ℕ)) := by
  constructor
  · intro d
    refine ((Finite.partB (tr A)).out 1 3).mpr ?_
    intro W _ _ R r t _ V w
    obtain ⟨U, _, _, V', f, _, h⟩ := exists_quotient R r t V
    exact (h A w).mp ((Lambda.Kripke.kripke A).mp d U V' (f w))
  · intro m
    refine (Lambda.Kripke.kripke A).mpr fun U _ _ V w => (forces_iff V A w).mpr ?_
    exact Finite.S4_valid _ (fun _ => le_rfl) (fun _ _ _ => le_trans) m _ w

end Arche.Lessons.Modal.Translation
