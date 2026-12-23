import Arche.Lessons.Modal.Bisimulation
import Mathlib.Order.RelIso.Basic

/-! That no state sees itself is not described by any set of modal formulas. -/

namespace Arche.Lessons.Modal.FalseDefinable
open Basic Fm Bisimulation

/-- The property that no state sees itself. -/
def NoLoop (W : Type) (R : W → W → Prop) : Prop := ∀ w, ¬ R w w

/-- It is preserved by isomorphisms. -/
lemma noLoop_iso {W W' : Type} {R : W → W → Prop} {R' : W' → W' → Prop} (f : R ≃r R')
    (h : NoLoop W R) : NoLoop W' R' := by
  intro w k
  refine h (f.symm w) (f.map_rel_iff.mp ?_)
  simpa using k

/-- The frame with two states that see each other. -/
def F : Bool → Bool → Prop
  | false, true => True
  | true, false => True
  | _, _ => False

/-- The frame with one state that sees itself. -/
def G : Unit → Unit → Prop := fun _ _ => True

/-- The valuation on `F` that belongs to `V`. -/
def pull {α : Type*} (V : α → Set Unit) : α → Set Bool := fun p => {_b | () ∈ V p}

lemma bisim {α : Type*} (V : α → Set Unit) :
    IsBisimulation F (pull V) G V fun _ _ => True where
  atom _ _ := Iff.rfl
  forth _ _ _ := ⟨(), trivial, trivial⟩
  back {w _} _ _ _ := by
    cases w
    · exact ⟨true, trivial, trivial⟩
    · exact ⟨false, trivial, trivial⟩

/-- A formula that is valid in `F` is valid in `G`. -/
lemma valid_transfer {α : Type*} {A : Fm α} (h : Valid F A) : Valid G A := fun V _ =>
  ((bisimulation F (pull V) G V).1 false () ⟨_, bisim V, trivial⟩ A).mp (h (pull V) false)

/-- `logic.modal.false-definable.witness`: the claim is false, over every type of variables,
already for frames in the lowest universe. The property that refutes it is `NoLoop`. -/
theorem false_definable (α : Type*) :
    ¬ ∀ Q : (W : Type) → (W → W → Prop) → Prop,
      (∀ (W W' : Type) (R : W → W → Prop) (R' : W' → W' → Prop), Nonempty (R ≃r R') →
        Q W R → Q W' R') →
      ∃ S : Set (Fm α), ∀ (W : Type) (R : W → W → Prop), Nonempty W →
        (Q W R ↔ ∀ A ∈ S, Valid R A) := by
  intro h
  obtain ⟨S, hS⟩ := h NoLoop fun _ _ _ _ ⟨f⟩ => noLoop_iso f
  have hF : NoLoop Bool F := by rintro (_ | _) k <;> exact k
  have valF : ∀ A ∈ S, Valid F A := (hS Bool F ⟨false⟩).mp hF
  have hG : NoLoop Unit G := (hS Unit G ⟨()⟩).mpr fun A m => valid_transfer (valF A m)
  exact hG () trivial

end Arche.Lessons.Modal.FalseDefinable
