import Arche
import TauCeti.CategoryTheory.ActionAsFunctor.Basic
import TauCeti.CategoryTheory.Yoneda

open Arche.Cues Function Set

universe u v
variable {S R X D : Type u} {Y B : Type v}

example (s : S → X) (j : B → Y) (f : X → Y) (hs : Injective s) (hj : Injective j) :
    (∃ q : S → B, f ∘ s = j ∘ q ∧
      ∀ (T : Type u) (a : T → X) (b : T → B), f ∘ a = j ∘ b →
        ∃! w : T → S, s ∘ w = a ∧ q ∘ w = b) ↔
      ∀ x, x ∈ range s ↔ f x ∈ range j :=
  square hs hj f

example (s : S → X) (hs : Injective s) :
    Pulls s yes (row s) ∧ ∀ f, Pulls s yes f → f = row s := classifier hs

example (r : R → X) (s : S → X) (hr : Injective r) (hs : Injective s) :
    row r = row s ↔ ∃ (h : R → S) (k : S → R), s ∘ h = r ∧ r ∘ k = s :=
  sameRow hr hs

example (r : R → X) (s : S → X) (hr : Injective r) (hs : Injective s)
    (h : R → S) (k : S → R) (a : s ∘ h = r) (b : r ∘ k = s) :
    LeftInverse k h ∧ RightInverse k h ∧ Bijective h := inverses hr hs a b

example : Injective (includeEntry (X := X)) ∧ ∀ (U : Set X) x,
    (U, x) ∈ range includeEntry ↔ x ∈ U := dictionary X

example (r : R → D × X) (hr : Injective r) :
    Pulls r includeEntry (relabel (fun d => {x | (d, x) ∈ range r})) ∧
    ∀ F, Pulls r includeEntry (relabel F) → F = fun d => {x | (d, x) ∈ range r} :=
  power hr

open Lamp Cue
example : ¬ Equivalent (single west) (single east) := collapse.2.2.1
example : ∀ F, Pulls logEntry includeEntry (relabel F) → F = sheet := showAnswer.2.2.2.1

#print axioms Arche.Cues.square
#print axioms Arche.Cues.marked
#print axioms Arche.Cues.sameBits
#print axioms Arche.Cues.classifier
#print axioms Arche.Cues.sameRow
#print axioms Arche.Cues.inverses
#print axioms Arche.Cues.squareAnswer
#print axioms Arche.Cues.dictionary
#print axioms Arche.Cues.power
#print axioms Arche.Cues.wiring
#print axioms Arche.Cues.collapse
#print axioms Arche.Cues.showAnswer

-- Apply the unique classifier to all three actual wirings, then read the marks.
example :
    (Pulls old yes (row old) ∧ ∀ f, Pulls old yes f → f = row old) ∧
    (Pulls fresh yes (row fresh) ∧ ∀ f, Pulls fresh yes f → f = row fresh) ∧
    (Pulls swapped yes (row swapped) ∧ ∀ f, Pulls swapped yes f → f = row swapped) ∧
    printout (row old) = (true, true, false) ∧
    printout (row fresh) = (true, true, false) ∧
    printout (row swapped) = (true, true, false) :=
  ⟨classifier wiring.1, classifier wiring.2.1, classifier wiring.2.2.1,
    showAnswer.2.2.2.2.2⟩
