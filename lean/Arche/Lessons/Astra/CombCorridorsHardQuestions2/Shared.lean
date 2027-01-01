import Arche.Lessons.Astra.CombCorridorsHardQuestions1.Insert

namespace Arche.Lessons.Astra.CombCorridorsHardQuestions2.Shared

open Arche.Lessons.Astra.CombCorridorsHardQuestions1.Shared Arche.Lessons.Astra.CombCorridorsHardQuestions1.Cycle

variable {V : Type}

/-- An ordered Hamilton path with prescribed first edge. -/
def IsRoom (G : SimpleGraph V) (u v : V) (P : List V) : Prop :=
  Root G u P ∧ P.tail.head? = some v

/-- Available doors, indexed by the pivot. -/
def pivots (G : SimpleGraph V) (u : V) (P : List V) : Set V :=
  {x | ∃ Q, Door G u P x Q}

abbrev Endpoint (G : SimpleGraph V) (u v : V) :=
  {P : List V // IsRoom G u v P ∧ (pivots G u P).ncard = 1}

abbrev ThroughEdge (G : SimpleGraph V) (u v : V) :=
  {E : Cycles G // E.val u v}

/-- Visit successive rooms by reversing suffixes. Consecutive pivots must differ. -/
abbrev Route (G : SimpleGraph V) (u : V) (P L Q : List V) :=
  Steps (Door G u) unitCost P L Q L.length

/-- A positive walk stopped at a one-door room. Every finite continuation from
the same start is a prefix of it. -/
def Forced (G : SimpleGraph V) (u v : V) (P Q : Endpoint G u v) (L : List V) :=
  L ≠ [] ∧ Route G u P.val L Q.val ∧ ∀ M R, Route G u P.val M R → M <+: L

/-! The two hosts in the construction. Write A, B, C, D, E, F as 0 through 5,
and u, w, z as 0 through 2. -/

def triangle : Host Port := ⟨⊤, Function.Embedding.refl Port⟩

def front (p : Port) : Fin 6 := ⟨p.val, by omega⟩
def rear (p : Port) : Fin 6 := ⟨p.val + 3, by omega⟩

lemma front_inj : Function.Injective front := fun _ _ h => Fin.ext (congrArg (@Fin.val 6) h)
lemma rear_inj : Function.Injective rear := by
  intro p q eq
  exact Fin.ext (Nat.add_right_cancel (congrArg Fin.val eq))

def sides : List (Fin 6 × Fin 6) := [(0,1), (0,3), (1,4), (2,3), (2,5), (4,5)]

def shell : Host (Fin 6) where
  net := {
    Adj := fun i j => (i,j) ∈ sides ∨ (j,i) ∈ sides
    symm := ⟨fun _ _ h => h.symm⟩
    loopless := ⟨by decide⟩ }
  link := ⟨rear, rear_inj⟩

def wrap {I : Type} (K : Block I) : Block (Fin 6 ⊕ I) :=
  ⟨plug shell K, fun p => Sum.inl (front p)⟩

def nested : Host (Port ⊕ Fin 6) where
  net := plug triangle ⟨shell.net, front⟩
  link := ⟨fun p => .inr (rear p), Sum.inr_injective.comp rear_inj⟩

/-- Give finite examples an executable adjacency test for this sum presentation. -/
@[instance_reducible] def plugDec {O I : Type} [DecidableEq O] [DecidableEq I] (H : Host O) (K : Block I)
    (dH : DecidableRel H.net.Adj) (dK : DecidableRel K.net.Adj) :
    DecidableRel (plug H K).Adj
  | .inl x, .inl y => dH x y
  | .inr i, .inr j => dK i j
  | .inl x, .inr i | .inr i, .inl x =>
    inferInstanceAs (Decidable (∃ p : Port, x = H.link p ∧ i = K.pin p))

@[instance_reducible] def triDec : DecidableRel triangle.net.Adj :=
  fun i j => inferInstanceAs (Decidable (i ≠ j))

@[instance_reducible] def shellDec : DecidableRel shell.net.Adj :=
  fun i j => inferInstanceAs (Decidable ((i,j) ∈ sides ∨ (j,i) ∈ sides))

@[instance_reducible] def pointDec : DecidableRel point.net.Adj := fun _ _ => isFalse id

end Arche.Lessons.Astra.CombCorridorsHardQuestions2.Shared
