import Arche

open CategoryTheory Arche.CofinalStages

universe i u v

section
variable {I : Type i} [PartialOrder I] {C : Type u} [Category.{v} C]
    (D : Diagram I C) (S : Set I) (joins : DirectedStages I)
    (reach : ∀ i, ∃ j ∈ S, i ≤ j) (X : C)

example (a : Family D S X) :
    ∃! b : Family D Set.univ X, restrict S b = a :=
  extension joins reach a

example (c : Family D Set.univ X) :
    Universal c ↔ Universal (restrict S c) :=
  colimitTest joins reach c
end

#print axioms Arche.CofinalStages.extension
#print axioms Arche.CofinalStages.colimitTest

section
variable {C : Type u} [Category.{v} C] (D : Diagram Degree C) (X : C)

example (d e : Degree) : d ≤ e ↔ d.val ∣ e.val := Iff.rfl
example (a : Family D factorials X) :
    ∃! b : Family D Set.univ X, restrict factorials b = a :=
  factorialExtension a

example : DirectedStages Degree ∧ Meets powers ∧
    (∀ n : ℕ, ∃ d ∈ powers, n < d.val) ∧ ¬ Cofinal powers ∧
    ¬ (∃! b : Family sheets Set.univ Bool, restrict powers b = restrict powers blue) :=
  lostColour
end

#print axioms Arche.CofinalStages.factorialExtension
#print axioms Arche.CofinalStages.lostColour

example : redThree ≠ blue ∧ restrict powers redThree = restrict powers blue :=
  twoCompletions

example : (∀ k : ℕ, (0 < k ∧ k ∣ 6) ↔ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 6) ∧
    (List.range 5).map (fun n => (power n).val) = [1, 2, 4, 8, 16] ∧
    [1, 2, 3, 4, 5].map (fun n => (fact n).val) = [1, 2, 6, 24, 120] :=
  firstSheets

#print axioms Arche.CofinalStages.firstSheets
#print axioms Arche.CofinalStages.twoCompletions

example :
    (¬ ∃! b : Family sheets Set.univ Bool, restrict powers b = restrict powers blue) ∧
    ∀ a : Family sheets factorials Bool, ∃! b : Family sheets Set.univ Bool,
      restrict factorials b = a :=
  sheetsAnswer

example {C : Type u} [Category.{v} C] {D : Diagram (ℕ × ℕ) C} {X : C}
    (a : Family D offDiagonal X) :
    (∃! b : Family D Set.univ X, restrict offDiagonal b = a) ∧
    ¬ ((5, 4) : ℕ × ℕ) ≤ (4, 5) ∧ ¬ ((4, 5) : ℕ × ℕ) ≤ (5, 4) ∧
    (5, 5) ∉ offDiagonal ∧
    D.go (by decide : (4, 4) ≤ ((5, 4) : ℕ × ℕ)) ≫ a.leg (5, 4) (by simp [offDiagonal]) =
      D.go (by decide : (4, 4) ≤ ((4, 5) : ℕ × ℕ)) ≫ a.leg (4, 5) (by simp [offDiagonal]) :=
  grid a

example (F : Type i) (Ω : Type u) [Field F] [Fintype F] [Field Ω] [Algebra F Ω]
    [IsAlgClosure F Ω] (X : Type u) :
    (∀ a : Family (fields F Ω) factorials X, ∃! b : Family (fields F Ω) Set.univ X,
      restrict factorials b = a) ∧
    ∀ n : ℕ, ¬ Arche.FiniteTowers.K F Ω 3 ≤ Arche.FiniteTowers.K F Ω (2 ^ n) :=
  fieldReturn F Ω X

example :
    (∀ t : Discrete Unit, ∃ s : Discrete Bool, Nonempty (t ⟶ collapse.obj s)) ∧
    (∀ i j : Discrete Bool, (i ⟶ j) → copies i = copies j) ∧
    ¬ ∃ b : Discrete Unit → Unit → Bool, ∀ i, b (collapse.obj i) = copies i :=
  duplicate

#print axioms Arche.CofinalStages.sheetsAnswer
#print axioms Arche.CofinalStages.grid
#print axioms Arche.CofinalStages.fieldReturn
#print axioms Arche.CofinalStages.duplicate
