import Arche.Lessons.Category.ProductArrows

set_option autoImplicit false

namespace Arche.Developments.Brackets.Claim7

/-!
Certificate for the claim `m7` of `dev.cat.families.regroup.brackets`, stated in the answer to "A projection
that reaches nothing". In Lean `f ≫ g` is first `f`, then `g`. `pairing hP a b` is the `⟨a, b⟩` of the text.
-/

open CategoryTheory
open Arche.Lessons.Category.Universal (Product)
open Arche.Lessons.Category.ProductArrows (pairing pairing_fst)

universe v u

/-- Claim `m7`. For sets the projection `X × Y → X` reaches every element if `Y` is not empty, and if `Y` is
empty, exactly if `X` is empty. In any category, for an arrow `g : X → Y` and a product `P` of `X` and `Y`,
the arrow `⟨1, g⟩` followed by the first projection is the identity of `X`. -/
theorem certificate :
    (∀ X Y : Type*, (Nonempty Y → Function.Surjective (Prod.fst : X × Y → X)) ∧
      (IsEmpty Y → (Function.Surjective (Prod.fst : X × Y → X) ↔ IsEmpty X))) ∧
    ∀ {C : Type u} [Category.{v} C] {X Y P : C} {p : P ⟶ X} {q : P ⟶ Y} (hP : Product p q) (g : X ⟶ Y),
      pairing hP (𝟙 X) g ≫ p = 𝟙 X :=
  ⟨fun _ _ => ⟨fun ⟨y⟩ x => ⟨(x, y), rfl⟩, fun none =>
    ⟨fun onto => ⟨fun x => none.false (onto x).choose.2⟩, fun h x => (h.false x).elim⟩⟩,
    fun hP g => pairing_fst hP (𝟙 _) g⟩

end Arche.Developments.Brackets.Claim7
