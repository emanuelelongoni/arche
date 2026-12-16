import Arche
import TauCeti.CategoryTheory.ActionAsFunctor.Basic
import TauCeti.CategoryTheory.Yoneda

open Arche.Recursion

universe u v
open Stop

example :
    next ivy = oak ∧ next oak = ash ∧ next ash = ivy ∧
    (∃! f : Stop → Bool, f ivy = false ∧ ∀ x, f (next x) = id (f x)) ∧
    (¬ ∃ f : Stop → Bool, f ivy = false ∧ ∀ x, f (next x) = !(f x)) ∧
    ¬ (∀ (Y : Type) (j : Y) (k : Y → Y),
      ∃! f : Stop → Y, f ivy = j ∧ ∀ x, f (next x) = k (f x)) :=
  dial

#print axioms Arche.Recursion.dial

example (Y : Type v) (j : Y) (k : Y → Y) :
    ∃! v : ℕ → Y, v 0 = j ∧ ∀ n, v n.succ = k (v n) := iterator j k

example {A : Type u} {C : Type v} (g : A → C) (h : C → C) :
    ∃! f : A × ℕ → C, (∀ a, f (a, 0) = g a) ∧
      ∀ a n, f (a, n.succ) = h (f (a, n)) := rows g h

example :
    (∃! f : ℕ × ℕ → ℕ, (∀ m, f (m, 0) = m) ∧
      ∀ m n, f (m, n.succ) = (f (m, n)).succ) ∧
    ∀ f : ℕ × ℕ → ℕ, (∀ m, f (m, 0) = m) →
      (∀ m n, f (m, n.succ) = (f (m, n)).succ) →
      (∀ m n, f (m, n) = m + n) ∧ f (4, 2) = 6 := addition

example : ∃! f : Arche.Cues.Lamp × ℕ → Bool,
    (∀ a, f (a, 0) = Arche.Cues.row Arche.Cues.old a) ∧
    ∀ a n, f (a, n.succ) = !(f (a, n)) := stage.1

#print axioms Arche.Recursion.iterator
#print axioms Arche.Recursion.rows
#print axioms Arche.Recursion.addition
#print axioms Arche.Recursion.stage

open CategoryTheory CategoryTheory.Limits
variable {D : Type u} [Category.{v} D] [HasTerminal D] [HasBinaryProducts D]
variable {A C E N : D} {z : ⊤_ D ⟶ N} {s : N ⟶ N}

example (ev : E ⨯ A ⟶ C)
    (exp : ∀ (X : D) (f : X ⨯ A ⟶ C), ∃! r : X ⟶ E, prod.map r (𝟙 A) ≫ ev = f)
    (it : ∀ (Y : D) (j : ⊤_ D ⟶ Y) (k : Y ⟶ Y),
      ∃! w : N ⟶ Y, z ≫ w = j ∧ s ≫ w = w ≫ k)
    (g : A ⟶ C) (h : C ⟶ C) :
    ∃! f : A ⨯ N ⟶ C,
      prod.lift (𝟙 A) (terminal.from A ≫ z) ≫ f = g ∧
      prod.map (𝟙 A) s ≫ f = f ≫ h := parameter ev exp it g h

example (ev : E ⨯ N ⟶ N)
    (exp : ∀ (X : D) (f : X ⨯ N ⟶ N), ∃! r : X ⟶ E, prod.map r (𝟙 N) ≫ ev = f)
    (it : ∀ (Y : D) (j : ⊤_ D ⟶ Y) (k : Y ⟶ Y),
      ∃! w : N ⟶ Y, z ≫ w = j ∧ s ≫ w = w ≫ k) :
    (∃! f : N ⨯ N ⟶ N, prod.lift (𝟙 N) (terminal.from N ≫ z) ≫ f = 𝟙 N ∧
      prod.map (𝟙 N) s ≫ f = f ≫ s) ∧
    ∀ f : N ⨯ N ⟶ N, prod.lift (𝟙 N) (terminal.from N ≫ z) ≫ f = 𝟙 N →
      prod.map (𝟙 N) s ≫ f = f ≫ s →
      ∀ m n, prod.lift (num z s m) (num z s n) ≫ f = num z s (m + n) :=
  numbers ev exp it

#print axioms Arche.Recursion.parameter
#print axioms Arche.Recursion.numbers

-- Check the return with exactly the old printout, including the two visits.
example (f : Arche.Cues.Lamp × ℕ → Bool)
    (start : ∀ a, f (a, 0) = Arche.Cues.row Arche.Cues.old a)
    (step : ∀ a n, f (a, n.succ) = !(f (a, n))) :
    frame f 0 = (true, true, false) ∧ frame f 1 = (false, false, true) ∧
    frame f 2 = (true, true, false) ∧ frame f 3 = (false, false, true) ∧
    next (next (next ivy)) = ivy ∧
    ¬ ∃ p : Stop → Bool, p ivy = f (.centre, 0) ∧
      p (next (next (next ivy))) = f (.centre, 3) := stage.2 f start step

-- An absent parameter is allowed too.
example : ∃! f : Empty × ℕ → Empty, (∀ a, f (a, 0) = a) ∧
    ∀ a n, f (a, n.succ) = f (a, n) := rows id id

-- The book asks for the numeral check under (P), before giving Theorem 128.
example (f : N ⨯ N ⟶ N) (first : prod.lift (𝟙 N) (terminal.from N ≫ z) ≫ f = 𝟙 N)
    (step : prod.map (𝟙 N) s ≫ f = f ≫ s) (m n : ℕ) :
    prod.lift (num z s m) (num z s n) ≫ f = num z s (m + n) :=
  numeralPoint f first step m n

-- No knowledge of the wiring or classification theorem is needed for the stage.
example (g : Arche.Cues.Lamp → Bool) (start : Arche.Cues.printout g = (true,true,false))
    (f : Arche.Cues.Lamp × ℕ → Bool) (first : ∀ a, f (a, 0) = g a)
    (step : ∀ a n, f (a, n.succ) = !(f (a, n))) :
    frame f 3 = (false,false,true) := (stageFor g start).2 f first step |>.2.2.2.1

#print axioms Arche.Recursion.numeralPoint
#print axioms Arche.Recursion.stageFor
