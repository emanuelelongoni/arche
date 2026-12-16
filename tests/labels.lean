import Arche.Lessons.Labels
import TauCeti.CategoryTheory.ActionAsFunctor.Basic
import TauCeti.CategoryTheory.Yoneda

open Arche.Labels

example : ∀ H : AddSubgroup (ZMod 4), Nat.card H = 2 → (H : Set (ZMod 4)) = {0, 2} :=
  dialMiss

example : Nat.card (ZMod 2 × ZMod 2) = 4 ∧
    (A : Set V) = {0, (1, 0)} ∧ (B : Set V) = {0, (0, 1)} ∧
    Nat.card A = 2 ∧ Nat.card B = 2 ∧ A ≠ B ∧
    ¬ (∀ d : ℕ, 0 < d → d ∣ Nat.card V → ∃! H : AddSubgroup V, Nat.card H = d) :=
  rivals

example : swap (1, 0) = (0, 1) ∧ (0, 1) ∉ A ∧
    swap '' (A : Set V) = (B : Set V) ∧ ¬ A.Characteristic :=
  moveMark

#print axioms dialMiss
#print axioms rivals
#print axioms moveMark

example (G : Type*) [AddGroup G] [Finite G] (n : Nat.card G < 4) :
    (∀ d : ℕ, 0 < d → d ∣ Nat.card G → ∃! H : AddSubgroup G, Nat.card H = d) ∧
    ∀ H : AddSubgroup G, H.Characteristic :=
  belowFour G n

example : (Nat.card V = 4 ∧ ¬ BySize V ∧ ¬ A.Characteristic) ∧
    ∀ (G : Type*) [AddCommGroup G] [Finite G], Nat.card G < 4 →
      BySize G ∧ ∀ H : AddSubgroup G, H.Characteristic :=
  bothMinima

#print axioms belowFour
#print axioms bothMinima

example :
    (∀ x y : ZMod 2, install (x, y) = (if x = 0 then 0 else 2, y)) ∧
    Function.Injective install ∧
    (∀ x y : ZMod 2, swap (x, y) = (y, x) ∧ toggle (x, y) = (x + y, y)) ∧
    (¬ ∃ F : W →+ W, ∀ v, F (install v) = install (swap v)) ∧
    (¬ ∃ F : W ≃+ W, ∀ v, F (install v) = install (swap v)) ∧
    (∀ u : ZMod 4, ∀ y : ZMod 2, turn (u, y) = (u + (if y = 0 then 0 else 2), y)) ∧
    (∀ v, turn (install v) = install (toggle v)) :=
  shortcuts

example : Nat.card (A.map install) = 2 ∧ Nat.card (B.map install) = 2 ∧
    A.map install ≠ B.map install ∧
    ¬ ∃ F : W ≃+ W, F '' (A.map install : Set W) = (B.map install : Set W) :=
  returnToMarks

#print axioms shortcuts
#print axioms returnToMarks
