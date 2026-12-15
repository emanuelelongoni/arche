import Arche

open Arche.Evaluation

universe u v w

section
variable {A : Type u} {B : Type v} {C : Type w}

example (h : B → C) (b : B) : ev (h, b) = h b :=
  identityCard h b
example : (ev : (B → C) × B → C) = U id ∧ K (ev : (B → C) × B → C) = id :=
  identityTrip B C
example (f : A × B → C) : U (K f) = f := chartTrip f
example (g : A → B → C) : K (U g) = g := familyTrip g
example (f : A × B → C) : ∃! g : A → B → C, ∀ a b, ev (g a, b) = f (a, b) :=
  setReader f
end

-- Both trips in the same statement, including the identity even for empty B.
example {A : Type u} {B : Type v} {C : Type w} (f : A × B → C) (g : A → B → C) :
    U (K f) = f ∧ K (U g) = g ∧ K (ev : (B → C) × B → C) = id :=
  trips f g

-- A card outside both rows still works in the same reader.
example :
    K rehearsal .blue .first = false ∧ K rehearsal .blue .second = true ∧
    rehearsal (.amber, .first) = true ∧ rehearsal (.amber, .second) = true ∧
    ev (guest, .first) = true ∧ ev (guest, .second) = false ∧
    (∀ a, K rehearsal a ≠ guest) :=
  visitor

-- The empty rehearsal takes any naming set A. Only the FinSet test restricts its source.
example (A : Type u) (B : Type v) (C : Type w) [Finite B] [Finite C] :
    ((∃! _ : Empty → Empty, True) ∧ (∃! _ : A × Empty → Empty, True) ∧
     (∃! _ : A → Empty → Empty, True) ∧ ¬ Nonempty (Unit → Empty)) ∧
    (Finite (B → C) ∧ Finite ((B → C) × B) ∧
     ∀ S : Type u, Finite S → Finite (S × B) ∧
       ∀ f : S × B → C, ∃! g : S → B → C, ∀ s b, ev (g s, b) = f (s, b)) ∧
    (Countable ℕ ∧ Countable Bool ∧
     ¬ ∃ D : Type u, Countable D ∧ ∃ r : D × ℕ → Bool,
       ∀ S : Type u, Countable S → ∀ f : S × ℕ → Bool,
         ∃! g : S → D, ∀ s n, r (g s, n) = f (s, n)) :=
  boundaries A B C

-- The recorder receives the point first. The family still takes a setting first.
example {Z : Type u} {X : Type v} {Y : Type w} (g : Z → X → Y) :
    (∀ x z, record g (x, z) = g z x) ∧ K (record g ∘ Prod.swap) = g :=
  logbook g

-- No choice of a particular coding, or even nonemptiness, is assumed.
example {D : Type u} [Countable D] (r : D × ℕ → Bool) :
    ¬ ∀ s : ℕ → Bool, ∃ c : D, ∀ n, r (c, n) = s n :=
  noListing r

/-- info: 'Arche.Evaluation.identityCard' does not depend on any axioms -/
#guard_msgs in
#print axioms Arche.Evaluation.identityCard
/-- info: 'Arche.Evaluation.identityTrip' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms Arche.Evaluation.identityTrip
/-- info: 'Arche.Evaluation.chartTrip' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms Arche.Evaluation.chartTrip
/-- info: 'Arche.Evaluation.familyTrip' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms Arche.Evaluation.familyTrip
/-- info: 'Arche.Evaluation.trips' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms Arche.Evaluation.trips
/-- info: 'Arche.Evaluation.setReader' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms Arche.Evaluation.setReader
/-- info: 'Arche.Evaluation.silent' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms Arche.Evaluation.silent
/-- info: 'Arche.Evaluation.logbook' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms Arche.Evaluation.logbook
/-- info: 'Arche.Evaluation.finiteReader' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Arche.Evaluation.finiteReader
/-- info: 'Arche.Evaluation.countPairs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Arche.Evaluation.countPairs
/-- info: 'Arche.Evaluation.noListing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Arche.Evaluation.noListing
/-- info: 'Arche.Evaluation.countFailure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Arche.Evaluation.countFailure
/-- info: 'Arche.Evaluation.boundaries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Arche.Evaluation.boundaries
/-- info: 'Arche.Evaluation.visitor' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in
#print axioms Arche.Evaluation.visitor
