import Arche
import TauCeti.CategoryTheory.ActionAsFunctor.Basic
import TauCeti.CategoryTheory.Yoneda

open Arche.Subfields

variable (E : Type*) [Field E] [Fintype E] {p n : ℕ} [Fact p.Prime]

example (h : Fintype.card E = p ^ n) :
    CharP E p ∧ (∃ i : ZMod p →+* E, ∀ S : Subfield E, i.fieldRange ≤ S) ∧
    (∀ S : Subfield E, ∃ d : ℕ, 0 < d ∧ Nat.card S = p ^ d) :=
  primeBase E h

#print axioms Arche.Subfields.primeBase

example (hn : 0 < n) (h : Fintype.card E = p ^ n) :
    Function.Injective (fun d : ℕ ↦ p ^ d) ∧
    Function.Injective (fun S : Subfield E ↦ Nat.card S) ∧
    (∀ S : Subfield E, ∃ d ∈ n.divisors, Nat.card S = p ^ d) ∧
    (∀ d ∈ n.divisors, ∃! S : Subfield E, Nat.card S = p ^ d) ∧
    (∀ (S T : Subfield E) (a b : ℕ), 0 < a → 0 < b →
      Nat.card S = p ^ a → Nat.card T = p ^ b → (S ≤ T ↔ a ∣ b)) :=
  classification E hn h

#print axioms Arche.Subfields.classification

example (T : Type*) [Field T] [Fintype T]
    (h : Fintype.card E = 1024) (k : Fintype.card T = 729) :
    (Nat.card (Subfield E) = 4 ∧ Set.BijOn (fun S : Subfield E ↦ Nat.card S)
      Set.univ ({2, 4, 32, 1024} : Finset ℕ)) ∧
    (Nat.card (Subfield T) = 4 ∧ Set.BijOn (fun S : Subfield T ↦ Nat.card S)
      Set.univ ({3, 9, 27, 729} : Finset ℕ)) :=
  both E T h k

#print axioms Arche.Subfields.both

example (h : Fintype.card E = 1024) :
    ∃ S : Subfield E, Nat.card S = 4 ∧ ∃ f g : S →+* E,
      (∀ x, f x = (x : E)) ∧ (∀ x, g x = (x : E) ^ 2) ∧ f ≠ g ∧
      f.fieldRange = S ∧ g.fieldRange = S :=
  duplicate E h

#print axioms Arche.Subfields.duplicate

example (h : Fintype.card E = 4096) (B : Subfield E) (hb : Nat.card B = 4) :
    (Nat.card (Subfield E) = 6 ∧ Set.BijOn (fun S : Subfield E ↦ Nat.card S)
      Set.univ ({2, 4, 8, 16, 64, 4096} : Finset ℕ)) ∧
    ({S : Subfield E | B ≤ S}.ncard = 4 ∧ Set.BijOn (fun S : Subfield E ↦ Nat.card S)
      {S | B ≤ S} ({4, 16, 64, 4096} : Finset ℕ)) ∧
    (∃ S : Subfield E, Nat.card S = 8 ∧ Nat.card B < Nat.card S ∧ ¬ B ≤ S) :=
  changeBase E h B hb

#print axioms Arche.Subfields.changeBase
