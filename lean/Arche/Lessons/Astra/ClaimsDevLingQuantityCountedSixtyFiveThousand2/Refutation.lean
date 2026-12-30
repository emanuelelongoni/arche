import Mathlib
open Filter Topology
namespace Arche.Lessons.Astra.ClaimsDevLingQuantityCountedSixtyFiveThousand2.Refutation
abbrev Meaning (E : Type*) := Set E → Set E → Prop
def Cons {E : Type*} (Q : Meaning E) := ∀ A B, Q A B ↔ Q A (A ∩ B)
def Claim {L W E : Type*} (d : L → W → Prop) (q : L → W → Meaning E) :=
  ∀ l w, d l w → Cons (q l w)

def RareMajority {W : Type*} [Fintype W] (d rare : W → Prop) : Prop :=
  2 * {w | d w ∧ rare w}.ncard > {w | d w}.ncard

theorem certificate :
    (∀ {L W E : Type*} (d : L → W → Prop) (q : L → W → Meaning E),
      ¬ Claim d q ↔ ∃ l w, d l w ∧ ¬ Cons (q l w)) ∧
    (∃ (d verb rare : Bool → Bool → Prop) (q : Bool → Bool → Meaning Unit),
      Claim d q ∧ (∃ l, ∀ w, ¬ d l w) ∧
      (∃ l w, verb l w ∧ ¬ Cons (q l w)) ∧
      (∃ l, RareMajority (d l) (rare l))) ∧
    (∃ (d : Unit → Unit → Prop) (q : Unit → Unit → Meaning Unit),
      ∃ l w, d l w ∧ ¬ Cons (q l w)) := by
  have bad : ¬ Cons (fun A B : Set Unit => B ⊆ A) := by
    intro h
    have he := (h ∅ Set.univ).mpr Set.inter_subset_left
    exact he (Set.mem_univ ())
  refine ⟨?_,?_,⟨fun _ _ => True,fun _ _ A B => B ⊆ A,(),(),trivial,bad⟩⟩
  · intro L W E d q
    simp [Claim]
  · refine ⟨fun l w => l = true ∧ w = true,fun _ w => w = false,
      fun _ w => w = true,fun _ w A B => if w then A ⊆ B else B ⊆ A,
      ?_,⟨false,by simp⟩,⟨true,false,rfl,bad⟩,true,?_⟩
    · rintro _ _ ⟨rfl,rfl⟩ A B
      simp
    · simp [RareMajority]
end Arche.Lessons.Astra.ClaimsDevLingQuantityCountedSixtyFiveThousand2.Refutation
