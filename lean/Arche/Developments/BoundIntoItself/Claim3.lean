import Arche.Developments.BoundIntoItself.Claim2

set_option autoImplicit false

/-!
Certificate for the claim `m3` of `dev.logic.objects.universes.bound-into-itself`, stated in the section
"The book of all books". The first two parts are the certificate of `logic.typed.no-type-of-types.proof`.
-/

namespace Arche.Developments.BoundIntoItself.Claim3
open Arche.Lessons.First.W1Types
open Paths (Id)
open Trees (Tree Mem mem_all no_type_of_types)
open Claim2 (Branch not_branch_self)

universe u v w

/-- The claim `m3`. -/
theorem certificate (U : Type u) (El : U → Type v) :
    -- `R = node(t, i)` would have every tree as a branch, also itself, and `0` would have an element
    (∀ (t : U) (i : El t → Tree El) (j : Tree El → El t), (∀ x, Id (i (j x)) x) →
      (∀ x, Nonempty (Mem x (.node t i))) ∧ Nonempty (Mem (.node t i) (.node t i)) ∧
        Nonempty Empty) ∧
    -- if `U` is closed under forming types of trees, no `o : U` is a name for `U`
    ((∀ (a : U) (b : El a → U), ∃ (c : U) (i : El c → Tree fun x : El a => El (b x))
        (j : (Tree fun x : El a => El (b x)) → El c), Nonempty (∀ x, Id (i (j x)) x)) →
      ∀ (o : U) (e : El o → U) (d : U → El o), (∀ a, Id (e (d a)) a) → Nonempty Empty) ∧
    -- all trees are trees that are not their own branches
    (∀ x : Tree El, ¬ Branch x x) ∧
    -- so a tree has as branches exactly the trees that are not their own branches if and only if it has
    -- all trees as branches; Russell's book is the book of all books
    (∀ R : Tree El, (∀ x, Branch x R ↔ ¬ Branch x x) ↔ ∀ x, Branch x R) ∧
    -- and there is no such tree
    (¬ ∃ R : Tree El, ∀ x, Branch x R) ∧
    -- Russell's thought alone, for any relation: nothing collects exactly what is not in itself
    (∀ (X : Type w) (mem : X → X → Prop), ¬ ∃ R, ∀ x, mem x R ↔ ¬ mem x x) := by
  refine ⟨fun t i j h => ⟨fun x => ⟨mem_all i j h x⟩, ⟨mem_all i j h _⟩,
      (no_type_of_types U El).1 t i j h⟩, (no_type_of_types U El).2, not_branch_self,
    fun R => forall_congr' fun x => iff_true_right (not_branch_self x),
    fun ⟨R, h⟩ => not_branch_self R (h R), fun X mem ⟨R, h⟩ => iff_not_self (h R)⟩

end Arche.Developments.BoundIntoItself.Claim3
