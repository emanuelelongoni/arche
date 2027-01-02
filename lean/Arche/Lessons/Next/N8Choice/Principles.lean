import Mathlib.Data.Set.Basic

/-! The three principles of choice of `grp.order.axiom-of-choice` and `set.choice.dependent`, as
propositions. Lean's logic proves them all. The files of this folder use them as explicit
hypotheses and never prove them outright. -/

namespace Arche.Lessons.Next.N8Choice.Principles

universe u

/-- The axiom of choice: every family of non-empty sets has a choice function. -/
def AxiomOfChoice : Prop :=
  ∀ (I : Type u) (X : I → Type u), (∀ i, Nonempty (X i)) → Nonempty (∀ i, X i)

/-- Dependent choice: if the relation `R` on a non-empty set has no dead ends, there is an endless
sequence `x₀ R x₁ R x₂ R …`. -/
def DependentChoice : Prop :=
  ∀ (X : Type u) (R : X → X → Prop), Nonempty X → (∀ x, ∃ y, R x y) →
    ∃ x : ℕ → X, ∀ n, R (x n) (x (n + 1))

/-- Countable choice: every sequence of non-empty sets has a choice function. -/
def CountableChoice : Prop :=
  ∀ X : ℕ → Type u, (∀ n, Nonempty (X n)) → Nonempty (∀ n, X n)

end Arche.Lessons.Next.N8Choice.Principles
