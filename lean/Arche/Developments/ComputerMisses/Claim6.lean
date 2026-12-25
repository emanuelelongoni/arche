import Mathlib.CategoryTheory.SingleObj

set_option autoImplicit false

namespace Arche.Developments.ComputerMisses.Claim6

/-!
Certificate for the claim `m6` of `dev.cat.adjunction.equivalence.what-a-computer-misses`, stated in the answer to
"When are two homomorphisms the same?". `SingleObj G` is the category with one object whose arrows are the elements
of `G`; the composite `h ≫ g`, first `h` and then `g`, is `g * h`. `f.toFunctor` is the homomorphism `f`, read as a
functor.
-/

open CategoryTheory

universe u v

variable {G : Type u} {H : Type v} [Group G] [Group H]

/-- The only component of a natural isomorphism, an element of `H`. -/
def component {f f' : G →* H} (α : f.toFunctor ≅ f'.toFunctor) : H := α.hom.app (SingleObj.star G)

/-- The square for `g` says `f'(g) c = c f(g)`. -/
theorem square {f f' : G →* H} (α : f.toFunctor ≅ f'.toFunctor) (g : G) :
    f' g * component α = component α * f g :=
  (α.hom.naturality (X := SingleObj.star G) (Y := SingleObj.star G) g).symm

/-- The natural isomorphism with the component `c`. -/
def ofElement {f f' : G →* H} (c : H) (hc : ∀ g, f' g = c * f g * c⁻¹) : f.toFunctor ≅ f'.toFunctor :=
  NatIso.ofComponents (fun _ => ⟨c, (c⁻¹ : H), inv_mul_cancel c, mul_inv_cancel c⟩) fun {_ _} g => by
    change c * f g = f' g * c
    rw [hc g, inv_mul_cancel_right]

/-- Claim `m6`. The functor of `f` sends the arrow `g` to `f(g)`, and every functor between the two categories comes
from exactly one homomorphism. A natural isomorphism from `f` to `f'` is given by its component `c`, and the
components are exactly the elements with `f'(g) = c f(g) c⁻¹` for all `g`. If `H` is commutative and there is one,
then `f = f'`. -/
theorem certificate (G : Type u) (H : Type v) [Group G] [Group H] :
    Function.Bijective (fun f : G →* H => f.toFunctor) ∧
    (∀ (f : G →* H) (g : G), f.toFunctor.map (X := SingleObj.star G) (Y := SingleObj.star G) g = f g) ∧
    ∀ f f' : G →* H,
      Function.Injective (fun α : f.toFunctor ≅ f'.toFunctor => component α) ∧
      (∀ c : H, (∃ α : f.toFunctor ≅ f'.toFunctor, component α = c) ↔ ∀ g : G, f' g = c * f g * c⁻¹) ∧
      ((∀ a b : H, a * b = b * a) → Nonempty (f.toFunctor ≅ f'.toFunctor) → f = f') := by
  have conj {f f' : G →* H} (α : f.toFunctor ≅ f'.toFunctor) (g : G) :
      f' g = component α * f g * (component α)⁻¹ := eq_mul_inv_of_mul_eq (square α g)
  refine ⟨(SingleObj.mapHom G H).bijective, fun _ _ => rfl, fun f f' => ⟨fun α β h => ?_, fun c => ⟨?_, ?_⟩, ?_⟩⟩
  · exact Iso.ext (NatTrans.ext (funext fun _ => h))
  · rintro ⟨α, rfl⟩
    exact conj α
  · exact fun hc => ⟨ofElement c hc, rfl⟩
  · rintro comm ⟨α⟩
    refine MonoidHom.ext fun g => ?_
    rw [conj α g, comm (component α), mul_inv_cancel_right]

end Arche.Developments.ComputerMisses.Claim6
