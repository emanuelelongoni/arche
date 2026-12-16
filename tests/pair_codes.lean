import Arche

open CategoryTheory Arche.PairCodes

universe v u

section
variable {C : Type u} [Category.{v} C] {X Y P Q : C}
  {p₁ : P ⟶ X} {p₂ : P ⟶ Y} {q₁ : Q ⟶ X} {q₂ : Q ⟶ Y}

-- Nothing is assumed about products of any other pair.
example (hP : ∀ (S : C) (a : S ⟶ X) (b : S ⟶ Y),
    ∃! u : S ⟶ P, u ≫ p₁ = a ∧ u ≫ p₂ = b)
    (hQ : ∀ (S : C) (a : S ⟶ X) (b : S ⟶ Y),
    ∃! u : S ⟶ Q, u ≫ q₁ = a ∧ u ≫ q₂ = b) :
    ∃! i : P ≅ Q, i.hom ≫ q₁ = p₁ ∧ i.hom ≫ q₂ = p₂ :=
  comparison hP hQ
end
/-- info: 'Arche.PairCodes.comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Arche.PairCodes.comparison

section
variable {C : Type u} [Category.{v} C] {S P X Y : C} {p₁ : P ⟶ X} {p₂ : P ⟶ Y}

-- The two arrows may have any common source.
example (hP : Binary p₁ p₂) (r s : S ⟶ P) (h₁ : r ≫ p₁ = s ≫ p₁)
    (h₂ : r ≫ p₂ = s ≫ p₂) : r = s :=
  sameReadings hP r s h₁ h₂
end
/-- info: 'Arche.PairCodes.sameReadings' does not depend on any axioms -/
#guard_msgs in
#print axioms Arche.PairCodes.sameReadings

-- Nullary means no indices. All objects may still be tested as sources.
example {C : Type u} [Category.{v} C] (T : C) (X : Empty → C)
    (p : ∀ i, T ⟶ X i) :
    (∀ (S : C) (a : ∀ i, S ⟶ X i), ∃! u : S ⟶ T, ∀ i, u ≫ p i = a i) ↔
      (∀ S : C, ∃! _ : S ⟶ T, True) :=
  emptyTest T X p

example (S : Type) : ∃! _ : S ⟶ Unit, True := singletonTerminal S
/-- info: 'Arche.PairCodes.emptyTest' does not depend on any axioms -/
#guard_msgs in
#print axioms Arche.PairCodes.emptyTest
/-- info: 'Arche.PairCodes.singletonTerminal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Arche.PairCodes.singletonTerminal

open Stop

-- Two ways to start and end at the same place. Pin the four rows too.
example :
    lamps north = (false, false) ∧ lamps east = (false, true) ∧
    lamps south = (true, true) ∧ lamps west = (true, false) ∧
    (∀ s, lamps (turn s) = s) ∧ (∀ d, turn (lamps d) = d) :=
  table

example (d : Stop) :
    (left d = false ↔ d = north ∨ d = east) ∧
    ((left d = false ∧ right d = true) ↔ d = east) :=
  rightOnly d

/-- info: 'Arche.PairCodes.table' does not depend on any axioms -/
#guard_msgs in
#print axioms Arche.PairCodes.table
/-- info: 'Arche.PairCodes.rightOnly' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Arche.PairCodes.rightOnly

-- Replacing ONLY the second projection. Count by the original correspondence.
example :
    Nonempty (Setting ≃ Stop) ∧
    (∀ d, left d = false ↔ d = north ∨ d = east) ∧
    (¬ ∃ d, left d = false ∧ left d = true) ∧
    (∀ d, (left d = false ∧ left d = false) ↔ d = north ∨ d = east) ∧
    north ≠ east ∧ ¬ Binary left left :=
  rewired
/-- info: 'Arche.PairCodes.rewired' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Arche.PairCodes.rewired

example : Binary first second := switches
example : Binary left right := dial

-- The two systems must translate by the actual rules of the table.
example : ∃! i : Setting ≅ Stop,
    i.hom ≫ left = first ∧ i.hom ≫ right = second ∧
    (∀ s, i.hom s = turn s) ∧ (∀ d, i.inv d = lamps d) :=
  theatre
/-- info: 'Arche.PairCodes.switches' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Arche.PairCodes.switches
/-- info: 'Arche.PairCodes.dial' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Arche.PairCodes.dial
/-- info: 'Arche.PairCodes.theatre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Arche.PairCodes.theatre
/-- info: 'Arche.PairCodes.stay' does not depend on any axioms -/
#guard_msgs in
#print axioms Arche.PairCodes.stay
/-- info: 'Arche.PairCodes.lookup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Arche.PairCodes.lookup
