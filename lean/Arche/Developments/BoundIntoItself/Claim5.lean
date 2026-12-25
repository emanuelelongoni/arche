import Arche.Developments.BoundIntoItself.Claim2
import Mathlib.Basic.Countable.Basic
import Mathlib.Data.Fintype.EquivFin

set_option autoImplicit false

/-!
Certificate for the claim `m5` of `dev.logic.objects.universes.bound-into-itself`, the problem "More than
there are numbers".
-/

namespace Arche.Developments.BoundIntoItself.Claim5
open Arche.Lessons.First.W1Types
open Trees (Tree)
open Claim2 (Branch not_branch_self)

universe u v

/-- The trees in which each node has finitely many branches, in a fixed order: the name `n` stands for
a set with `n` elements. -/
abbrev Finitary : Type := Tree Fin

/-- The names of the second part: `some n` for a set with `n` elements, and `none` for `ℕ` -/
abbrev Places : Option ℕ → Type
  | some n => Fin n
  | none => ℕ

/-- The trees in which each node has finitely many branches or a sequence of branches -/
abbrev Sequential : Type := Tree Places

/-- If there is a name for a set with `n` elements for every `n`, there are infinitely many trees: from
finitely many one could bind them all together. -/
theorem infinite_trees {U : Type u} {El : U → Type v} (h : ∀ n : ℕ, ∃ a, Nonempty (El a ≃ Fin n)) :
    Infinite (Tree El) := by
  refine ⟨fun fin => ?_⟩
  obtain ⟨n, ⟨c⟩⟩ := Finite.exists_equiv_fin (Tree El)
  obtain ⟨a, ⟨k⟩⟩ := h n
  let R : Tree El := .node a fun e => c.symm (k e)
  exact not_branch_self R ⟨k.symm (c R), by simp⟩

/-- The claim `m5`. -/
theorem certificate :
    -- part 1: finitely many trees `x_1, ..., x_n` are never all, for the node with these branches is
    -- different from each of them; so there are infinitely many
    (∀ (n : ℕ) (x : Fin n → Finitary), (∀ k, Branch (x k) (.node n x)) ∧ ∀ k, x k ≠ .node n x) ∧
    Infinite Finitary ∧
    -- part 2: no sequence contains all trees
    (¬ ∃ x : ℕ → Sequential, ∀ y, ∃ n, x n = y) ∧ Uncountable Sequential ∧
    -- part 3: the node `R` with the branches `x_0, x_1, ...` is different from every `x_n`, for `x_n` is
    -- a branch of `R` and not of `x_n`
    (∀ (x : ℕ → Sequential) (n : ℕ), Branch (x n) (.node none x) ∧ ¬ Branch (x n) (x n) ∧
      x n ≠ .node none x) ∧
    -- for comparison: the sequence that is changed in the right place is different from the `n`-th
    -- sequence at `n`
    (∀ x : ℕ → ℕ → Bool, ∃ s : ℕ → Bool, ∀ n, s n ≠ x n n ∧ s ≠ x n) := by
  have differ : ∀ {U : Type} {El : U → Type} {x R : Tree El}, Branch x R → x ≠ R := by
    rintro U El x _ h rfl; exact not_branch_self _ h
  have no : ¬ ∃ x : ℕ → Sequential, ∀ y, ∃ n, x n = y := fun ⟨x, h⟩ =>
    let R : Sequential := .node none x
    not_branch_self R (h R)
  refine ⟨fun n x => ⟨fun k => ⟨k, rfl⟩, fun k => differ ⟨k, rfl⟩⟩,
    infinite_trees fun n => ⟨n, ⟨.refl _⟩⟩, no, ⟨fun c => ?_⟩,
    fun x n => ⟨⟨n, rfl⟩, not_branch_self _, differ ⟨n, rfl⟩⟩,
    fun x => ⟨fun n => !x n n, fun n => ⟨by simp, fun e => ?_⟩⟩⟩
  · have : Nonempty Sequential := ⟨.node (some 0) Fin.elim0⟩
    obtain ⟨x, hx⟩ := exists_surjective_nat Sequential
    exact no ⟨x, hx⟩
  · simpa using congrFun e n

end Arche.Developments.BoundIntoItself.Claim5
