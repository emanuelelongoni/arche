import Arche.Lessons.First.W1Types.Trees
import Mathlib.Logic.Equiv.Defs

set_option autoImplicit false

/-!
Certificate for the claim `m2` of `dev.logic.objects.universes.bound-into-itself`, stated in the section
"Bound in". The trees `Tree El`, the type `Mem x y` for "`x` is a branch of `y`" and the first proof are
those of the certificate of `logic.typed.no-type-of-types.proof`. The equations are the inductive type `Id`.
-/

namespace Arche.Developments.BoundIntoItself.Claim2
open Arche.Lessons.First.W1Types
open Paths (Id refl transport inv)
open Trees (Tree Mem not_mem_self)

universe u v

variable {U : Type u} {El : U → Type v}

/-- `x` is a branch of `y`, as a statement: `y = node(a, f)`, and `f(e) = x` for some `e` -/
def Branch (x : Tree El) : Tree El → Prop
  | .node _ f => ∃ e, f e = x

/-- The statement holds if and only if the type `x ∈ y` has an element. -/
theorem branch_iff (x y : Tree El) : Branch x y ↔ Nonempty (Mem x y) := by
  cases y with
  | node a f =>
    constructor
    · rintro ⟨e, rfl⟩; exact ⟨⟨e, refl _⟩⟩
    · rintro ⟨e, p⟩; exact ⟨e, by cases p; rfl⟩

/-- No tree `y` is a branch of one of its branches `x`, by the rule for trees: if `f(e) = x`, then
`node(a, f)` would be a branch of `f(e)`, and `f(e)` is a branch of it. -/
noncomputable def not_mem_mem : ∀ y x : Tree El, Mem y x → Mem x y → Empty :=
  Tree.rec fun a f ih _ p m =>
    ih m.1 (.node a f) ⟨m.1, refl _⟩ (transport (fun z => Mem (.node a f) z) (inv m.2) p)

theorem not_branch_self (y : Tree El) : ¬ Branch y y := fun h =>
  let ⟨m⟩ := (branch_iff _ _).1 h
  (not_mem_self y m).elim

theorem not_branch_branch {x y : Tree El} (h : Branch y x) : ¬ Branch x y := fun k =>
  let ⟨m⟩ := (branch_iff _ _).1 h
  let ⟨n⟩ := (branch_iff _ _).1 k
  (not_mem_mem y x m n).elim

/-- The claim `m2`. -/
theorem certificate (U : Type u) (El : U → Type v) :
    -- `x ∈ node(a, f)` is the type of the pairs of an `e` and a proof of `f(e) = x`
    (∀ (x : Tree El) (a : U) (f : El a → Tree El),
      Mem x (.node a f) = Σ e : El a, Id (f e) x) ∧
    -- the rule for trees
    (∀ C : Tree El → Prop, (∀ a f, (∀ e, C (f e)) → C (.node a f)) → ∀ y, C y) ∧
    -- no tree is one of its own branches
    (∀ y : Tree El, IsEmpty (Mem y y)) ∧
    -- no tree is a branch of a branch of itself
    (∀ x y : Tree El, Mem x y → IsEmpty (Mem y x)) := by
  refine ⟨fun _ _ _ => rfl, fun C h y => ?_, fun y => ⟨fun m => (not_mem_self y m).elim⟩,
    fun x y m => ⟨fun n => (not_mem_mem x y m n).elim⟩⟩
  induction y with
  | node a f ih => exact h a f ih

end Arche.Developments.BoundIntoItself.Claim2
