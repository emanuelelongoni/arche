import Arche.Lessons.First.W2Closure.Relation

set_option autoImplicit false

namespace Arche.Developments.WhoSpeaksWhat.Claim5
open Arche.Lessons.First.W2Closure

/-!
Certificate for the claim `m5` of `dev.alg.closure.from-relation.who-speaks-what`, stated in the section
"Behind every such pair stands a table". The steps are those of the atom `alg.closure.from-relation`,
proved in `Arche.Lessons.First.W2Closure.Relation`.
-/

/-- Claim m5, for all sets `X` and `Y`. For each pair of maps with the rule there is exactly one table, and
in it `x` fits `y` when `y` is in `f({x})`. For every closure operator `c` on the subsets of `X` let `Y` be
the set of all closed sets, and let `x` fit `C` if `x` is in `C`. The two maps of this table satisfy the
rule, and there and back is `c`. -/
theorem certificate :
    (∀ (X Y : Type*) (f : Set X → Set Y) (g : Set Y → Set X), (∀ A B, B ⊆ f A ↔ A ⊆ g B) →
      (∃! R : X → Y → Prop,
        (∀ A, f A = {y | ∀ x ∈ A, R x y}) ∧ ∀ B, g B = {x | ∀ y ∈ B, R x y}) ∧
      (∀ A, f A = {y | ∀ x ∈ A, y ∈ f {x}}) ∧ ∀ B, g B = {x | ∀ y ∈ B, y ∈ f {x}}) ∧
    ∀ (X : Type*) (c : Set X → Set X),
      ((∀ A, A ⊆ c A) ∧ (∀ A B, A ⊆ B → c A ⊆ c B) ∧ ∀ A, c (c A) = c A) →
      ∃ (f : Set X → Set {C : Set X // c C = C}) (g : Set {C : Set X // c C = C} → Set X),
        (∀ A, f A = {C | ∀ x ∈ A, x ∈ C.1}) ∧ (∀ B, g B = {x | ∀ C ∈ B, x ∈ C.1}) ∧
        (∀ A B, B ⊆ f A ↔ A ⊆ g B) ∧ ∀ A, g (f A) = c A := by
  refine ⟨fun X Y f g h => ?_, fun X c h => ?_⟩
  · have hf : ∀ A, f A = {y | ∀ x ∈ A, y ∈ f {x}} := fun A => congrFun (Relation.left h) A
    have hg : ∀ B, g B = {x | ∀ y ∈ B, y ∈ f {x}} := fun B => congrFun (Relation.right h) B
    exact ⟨⟨fun x y => y ∈ f {x}, ⟨hf, hg⟩, fun R hR => Relation.determined (funext hR.1)⟩, hf, hg⟩
  · exact ⟨_, _, fun _ => rfl, fun _ => rfl,
      fun A B => Arche.Polarity.rectangle (Relation.inClosed c) A B,
      Relation.from_closure ⟨h.1, fun A B => h.2.1 A B, h.2.2⟩⟩

end Arche.Developments.WhoSpeaksWhat.Claim5
