import Mathlib

namespace Arche.Lessons.Astra.CombCorridorsHardQuestions1.Shared
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real ENNReal
open scoped Classical


/-!
A Hamilton path is recorded in its order of traversal. A pivot x
reverses the entire suffix strictly after x. For rooted auxiliary walks
the starting vertex itself may be a pivot. The original rooms forbid it.
-/
variable {V : Type} {G : SimpleGraph V} {P Q : List V} {x : V}

structure Tour (G : SimpleGraph V) (P : List V) : Prop where
  simple : P.Nodup
  all : ∀ x, x ∈ P
  path : P.IsChain G.Adj

def Root (G : SimpleGraph V) (v : V) (P : List V) :=
  Tour G P ∧ P.head? = some v

def Jump (G : SimpleGraph V) (P : List V) (x : V) (Q : List V) : Prop :=
  ∃ A B, P = A ++ x::B ∧ Q = A ++ x::B.reverse ∧ 2 ≤ B.length ∧
    ∃ w, B.getLast? = some w ∧ G.Adj x w

def Door (G : SimpleGraph V) (u : V) (P : List V) (x : V) (Q : List V) : Prop :=
  Jump G P x Q ∧ x ≠ u

/-- A walk carries its pivot list. At a given room a pivot determines
the door, with the same pivot on the way back. -/
inductive Steps (D : List V → V → List V → Prop) (cost : List V → V → ℕ) :
    List V → List V → List V → ℕ → Prop where
  | nil (P : List V) : Steps D cost P [] P 0
  | cons {P Q R : List V} {x : V} {xs : List V} {n : ℕ} (d : D P x Q) (w : Steps D cost Q xs R n)
      (avoid : x ∉ xs.head?) : Steps D cost P (x::xs) R (cost P x + n)

def unitCost (_ : List V) (_ : V) := 1
abbrev Local (G : SimpleGraph V) := Steps (Jump G) unitCost

theorem Steps.length {D : List V → V → List V → Prop} {P L Q : List V} {n}
    (h : Steps D unitCost P L Q n) : L.length = n := by
  induction h with
  | nil => rfl
  | cons _ _ _ ih => simp [unitCost,ih,add_comm]

abbrev Port := Fin 3
def Trio (p q r : Port) := p ≠ q ∧ p ≠ r ∧ q ≠ r

structure Block (I : Type) where
  net : SimpleGraph I
  pin : Port → I

structure Host (O : Type) where
  net : SimpleGraph O
  link : Port ↪ O

variable {I O : Type}

def joins (H : Host O) (K : Block I) : O ⊕ I → O ⊕ I → Prop
  | .inl x, .inl y => H.net.Adj x y
  | .inr i, .inr j => K.net.Adj i j
  | .inl x, .inr i | .inr i, .inl x => ∃ p, x = H.link p ∧ i = K.pin p

def plug (H : Host O) (K : Block I) : SimpleGraph (O ⊕ I) where
  Adj := joins H K
  symm := by
    constructor
    rintro (x|i) (y|j) h
    · exact (show H.net.Adj x y from h).symm
    · exact h
    · exact h
    · exact (show K.net.Adj i j from h).symm
  loopless := by
    constructor
    rintro (x|i) h
    · exact H.net.loopless.irrefl x h
    · exact K.net.loopless.irrefl i h

def point : Block Unit := ⟨⊥,fun _ => ()⟩
abbrev old (H : Host O) := plug H point
abbrev k (O : Type) : O ⊕ Unit := .inr ()

def Cubic (G : SimpleGraph V) : Prop := ∀ v, (G.neighborSet v).ncard = 3

def Crossing (K : Block I) (p q : Port) (L : List I) :=
  Root K.net (K.pin p) L ∧ L.getLast? = some (K.pin q)

/-- Ordered endpoints fix the direction of each undirected crossing. -/
structure Exact (K : Block I) : Prop where
  shape : Subsingleton I ∨
    (Injective K.pin ∧ ∀ x, (K.net.neighborSet x).ncard = if x ∈ Set.range K.pin then 2 else 3)
  crossing : ∀ p q, p ≠ q → ∃! L, Crossing K p q L

def Exact.cross {K : Block I} (e : Exact K) (p q : Port) (ne : p ≠ q) :=
  (e.crossing p q ne).choose

theorem Exact.valid {K : Block I} (e : Exact K) (p q : Port) (ne : p ≠ q) :
    Crossing K p q (e.cross p q ne) := (e.crossing p q ne).choose_spec.1

theorem Exact.unique {K : Block I} (e : Exact K) {p q : Port} (ne : p ≠ q)
    {L : List I} (h : Crossing K p q L) : L = e.cross p q ne :=
  (e.crossing p q ne).choose_spec.2 L h
end
end Arche.Lessons.Astra.CombCorridorsHardQuestions1.Shared

