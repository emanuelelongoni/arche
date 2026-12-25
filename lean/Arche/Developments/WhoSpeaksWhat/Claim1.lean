import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.DeriveFintype

set_option autoImplicit false

namespace Arche.Developments.WhoSpeaksWhat.Claim1

/-!
Certificate for the claim `m1` of `dev.alg.closure.from-relation.who-speaks-what`, stated in the opening
and in the problem "All the closed groups". Everything is finite, and Lean goes through all cases.
-/

/-- The five people. -/
inductive Person | Ada | Ben | Cem | Dora | Eva
  deriving DecidableEq, Fintype

/-- The five languages: English, French, German, Italian, Spanish. -/
inductive Lang | E | F | G | I | S
  deriving DecidableEq, Fintype

open Person Lang

/-- The languages of each person, a row of the table. -/
def speaks : Person → Finset Lang
  | Ada => {E, F, G}
  | Ben => {E, F, I}
  | Cem => {E, G}
  | Dora => {F, I, S}
  | Eva => {E, F, G, S}

/-- The table with a new person `none`, who speaks exactly French and Spanish. -/
def speaksNew : Option Person → Finset Lang
  | none => {F, S}
  | some p => speaks p

section Maps
variable {X : Type*} [Fintype X] [DecidableEq X] (T : X → Finset Lang)

/-- The languages that everybody in the group `A` speaks. -/
def rho (A : Finset X) : Finset Lang := {l | ∀ x ∈ A, l ∈ T x}

/-- The people who speak every language in `B`. -/
def lam (B : Finset Lang) : Finset X := {x | ∀ l ∈ B, l ∈ T x}

/-- The closed groups: those that come back unchanged. -/
def closed : Finset (Finset X) := {A | lam T (rho T A) = A}

end Maps

/-- The list of the solution: each closed group with its common languages. -/
def list : Finset (Finset Person × Finset Lang) :=
  {({Ada, Ben, Cem, Dora, Eva}, ∅),
    ({Ada, Ben, Cem, Eva}, {E}), ({Ada, Ben, Dora, Eva}, {F}), ({Ada, Cem, Eva}, {E, G}),
    ({Ben, Dora}, {F, I}), ({Dora, Eva}, {F, S}),
    ({Ada, Ben, Eva}, {E, F}), ({Ada, Eva}, {E, F, G}), ({Ben}, {E, F, I}),
    ({Eva}, {E, F, G, S}), ({Dora}, {F, I, S}), (∅, {E, F, G, I, S})}

/-- Claim m1. Ada and Ben have English and French in common, and the people who speak both are Ada, Ben
and Eva, whose common languages are again these two. The closed groups are exactly the 12 of the list, and
the list gives the common languages of each. The smallest closed group that contains Ben and Eva is Ada,
Ben and Eva. With the new person: if one leaves this person out of each closed group, one gets exactly the
old closed groups; Dora and Eva were a closed group and are none now, and the closed groups that contain
the new person are the speakers of Spanish, the speakers of French, and everybody. -/
theorem certificate :
    (rho speaks {Ada, Ben} = {E, F} ∧ lam speaks {E, F} = {Ada, Ben, Eva} ∧
      rho speaks {Ada, Ben, Eva} = {E, F}) ∧
    (closed speaks = list.image Prod.fst ∧ (closed speaks).card = 12 ∧
      ∀ p ∈ list, rho speaks p.1 = p.2) ∧
    ({Ada, Ben, Eva} ∈ closed speaks ∧
      ∀ C ∈ closed speaks, {Ben, Eva} ⊆ C → {Ada, Ben, Eva} ⊆ C) ∧
    ((closed speaksNew).image (fun A => ({p | some p ∈ A} : Finset Person)) = closed speaks ∧
      {Dora, Eva} ∈ closed speaks ∧ {some Dora, some Eva} ∉ closed speaksNew ∧
      (closed speaksNew).filter (none ∈ ·) =
        {{some Dora, some Eva, none}, {some Ada, some Ben, some Dora, some Eva, none},
          Finset.univ}) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

end Arche.Developments.WhoSpeaksWhat.Claim1
