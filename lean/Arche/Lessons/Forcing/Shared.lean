import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.Data.Set.Countable
import Mathlib.Tactic

/-! Definitions for the family on forcing: `logic.forcing.order` and `logic.forcing.martin`.
As in the atoms, `q ≤ p` says that `q` contains the information of `p` and perhaps more. -/

namespace Arche.Lessons.Forcing

open Set Cardinal

universe u

section Conditions
variable {P : Type u} [Preorder P]

/-- Two conditions are compatible if some condition is below both. -/
def Compatible (p q : P) : Prop := ∃ r, r ≤ p ∧ r ≤ q

/-- No two different members are compatible. -/
def Incompatible (A : Set P) : Prop := ∀ p ∈ A, ∀ q ∈ A, p ≠ q → ¬ Compatible p q

/-- Every condition has a member of `D` below it. -/
def IsDense (D : Set P) : Prop := ∀ p, ∃ q ∈ D, q ≤ p

/-- Filters of conditions. -/
structure IsFilter (G : Set P) : Prop where
  nonempty : G.Nonempty
  up : ∀ ⦃p q⦄, p ∈ G → p ≤ q → q ∈ G
  down : ∀ ⦃p q⦄, p ∈ G → q ∈ G → ∃ r ∈ G, r ≤ p ∧ r ≤ q

end Conditions

/-- The countable chain condition: every antichain is countable. -/
def CCC (P : Type u) [Preorder P] : Prop := ∀ A : Set P, Incompatible A → A.Countable

/-- `MAκ`, a statement and never an axiom. A family of at most `κ` dense sets is given by an index
type with at most `κ` elements. That `κ` is infinite is a separate hypothesis where it is needed. -/
def MartinAt (κ : Cardinal.{0}) : Prop :=
  ∀ (P : Type u) [PartialOrder P] [Nonempty P], CCC P →
    ∀ (ι : Type) (D : ι → Set P), #ι ≤ κ → (∀ i, IsDense (D i)) →
      ∃ G : Set P, IsFilter G ∧ ∀ i, (G ∩ D i).Nonempty

/-- Martin's axiom: `MAκ` for all infinite `κ` below the cardinality of the continuum. -/
def Martin : Prop := ∀ κ : Cardinal.{0}, ℵ₀ ≤ κ → κ < 𝔠 → MartinAt.{u} κ

end Arche.Lessons.Forcing
