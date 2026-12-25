import Arche.Lessons.First.W3Maps.Groupoids

set_option autoImplicit false

namespace Arche.Developments.WhichDoesNothing.Claim7

/-!
Certificate for the claim `m7` of `dev.cat.maps.isomorphisms-torsor.which-does-nothing`, stated in the
pause before "With a single object". In Lean `f ≫ g` is first `f`, then `g`, so the `g ∘ f` of the text.
-/

open CategoryTheory
open Arche.Lessons.First.W3Maps.Groupoids (conj conj_independent_iff)

universe u v

/-- Claim `m7`, for every category and any two isomorphic objects. `conj j` is the isomorphism of groups
`c_j`, and the first conjunct says that `c_j(a) = j ∘ a ∘ j⁻¹`. -/
theorem certificate {Ob : Type u} [Category.{v} Ob] (A B : Ob) (iso : Nonempty (A ≅ B)) :
    (∀ (j : A ≅ B) (a : Aut A), (conj j a).asIso.hom = j.inv ≫ a.asIso.hom ≫ j.hom) ∧
    ((∀ j k : A ≅ B, conj j = conj k) ↔ ∀ a a' : Aut A, a * a' = a' * a) ∧
    ((∀ j k : A ≅ B, conj j = conj k) ↔ ∀ b b' : Aut B, b * b' = b' * b) := by
  have right := conj_independent_iff iso
  refine ⟨fun _ _ => rfl, right.trans ?_, right⟩
  obtain ⟨j⟩ := iso
  constructor
  · intro h a a'
    apply (conj j).injective
    rw [map_mul, map_mul, h]
  · intro h b b'
    apply (conj j).symm.injective
    rw [map_mul, map_mul, h]

end Arche.Developments.WhichDoesNothing.Claim7
