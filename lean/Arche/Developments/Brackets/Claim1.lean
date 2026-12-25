import Arche.Lessons.Category.ProductArrows

set_option autoImplicit false

namespace Arche.Developments.Brackets.Claim1

/-!
Certificate for the claim `m1` of `dev.cat.families.regroup.brackets`, stated in "Look at the shadows". In
Lean `f ≫ g` is first `f`, then `g`, so the `g ∘ f` of the text. `Product p q` is the property of the text:
for all `a` and `b` exactly one `u` has the components `a` and `b`. `pairing hP a b` is this `u`, the
`⟨a, b⟩` of the text.
-/

open CategoryTheory
open Arche.Lessons.Category.Universal (Product)
open Arche.Lessons.Category.ProductArrows (pairing precompose)

universe v u

/-- Claim `m1`. In any category, for a product `P` of `X` and `Y`, one has `⟨a, b⟩ ∘ h = ⟨a ∘ h, b ∘ h⟩`. -/
theorem certificate {C : Type u} [Category.{v} C] {X Y P S T : C} {p : P ⟶ X} {q : P ⟶ Y}
    (hP : Product p q) (a : S ⟶ X) (b : S ⟶ Y) (h : T ⟶ S) :
    h ≫ pairing hP a b = pairing hP (h ≫ a) (h ≫ b) :=
  precompose hP h a b

end Arche.Developments.Brackets.Claim1
