import Mathlib.Data.Fintype.Powerset
import Mathlib.SetTheory.Cardinal.NatCard

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsDevLogicSentencesSymmetryWhichHand1.Count

variable {M : Type*} (G : (M → M) → Prop)
  (hG : Equivalence (fun x y => ∃ f, G f ∧ f x = y))

/-- Two points have the same kind when some allowed map sends the first to the second. -/
def orbits : Setoid M where
  r x y := ∃ f, G f ∧ f x = y
  iseqv := hG

/-- An invariant subset determines a choice of kinds and conversely. -/
def choices : {D : Set M // ∀ f, G f → ∀ x, x ∈ D ↔ f x ∈ D} ≃
    Set (Quotient (orbits G hG)) where
  toFun D := {q | Quotient.lift (s := orbits G hG) (fun x => x ∈ D.val) (by
    rintro x y ⟨f, hf, rfl⟩
    exact propext (D.property f hf x)) q}
  invFun S := ⟨{x | Quotient.mk (orbits G hG) x ∈ S}, by
    intro f hf x
    have same : Quotient.mk (orbits G hG) x = Quotient.mk (orbits G hG) (f x) :=
      Quotient.sound ⟨f, hf, rfl⟩
    exact iff_of_eq (congrArg (fun q => q ∈ S) same)⟩
  left_inv D := Subtype.ext (Set.ext fun _ => Iff.rfl)
  right_inv S := Set.ext fun q => Quotient.inductionOn q fun _ => Iff.rfl

/-- The counting step of m9. Each of the k kinds can be included or left out independently. -/
theorem certificate [Finite M] :
    Nat.card {D : Set M // ∀ f, G f → ∀ x, x ∈ D ↔ f x ∈ D} =
      2 ^ Nat.card (Quotient (orbits G hG)) := by
  classical
  let := Fintype.ofFinite (Quotient (orbits G hG))
  rw [Nat.card_congr (choices G hG), Nat.card_eq_fintype_card, Fintype.card_set,
    Nat.card_eq_fintype_card]

end Arche.Lessons.Astra.ClaimsDevLogicSentencesSymmetryWhichHand1.Count
