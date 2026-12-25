import Arche.Developments.AskTheIdentity.Claim2

set_option autoImplicit false

namespace Arche.Developments.AskTheIdentity.Claim3

open CategoryTheory

/-!
Certificate for the claim `m3` of `dev.cat.maps.known-by-maps.ask-the-identity`, stated in the pause on
products. In Lean `f ≫ g` is first `f`, then `g`, so the `g ∘ f` of the text.
-/

/-- `P` with `p : P → Y` and `q : P → Z` is a product of `Y` and `Z`: for every `X` the arrows `x : X → P`
match the pairs of arrows `X → Y` and `X → Z`, by `x ↦ (p ∘ x, q ∘ x)`. -/
def IsProductOf {Ob : Type*} [Category Ob] {Y Z P : Ob} (p : P ⟶ Y) (q : P ⟶ Z) : Prop :=
  ∀ X : Ob, Function.Bijective fun x : X ⟶ P => (x ≫ p, x ≫ q)

/-- Claim `m3`, by the argument of the text: the arrows into `P` match the pairs, the pairs match the arrows
into `Q`, together this respects composition, and claim `m2` gives the isomorphism. -/
theorem certificate {Ob : Type*} [Category Ob] {Y Z P Q : Ob} (p : P ⟶ Y) (q : P ⟶ Z)
    (p' : Q ⟶ Y) (q' : Q ⟶ Z) (hP : IsProductOf p q) (hQ : IsProductOf p' q') :
    Nonempty (P ≅ Q) := by
  let pairs := fun X => Equiv.ofBijective _ (hP X)
  let pairs' := fun X => Equiv.ofBijective _ (hQ X)
  let τ : ∀ X : Ob, (X ⟶ P) → (X ⟶ Q) := fun X x => (pairs' X).symm (pairs X x)
  have spec : ∀ X x, (τ X x ≫ p', τ X x ≫ q') = (x ≫ p, x ≫ q) :=
    fun X x => (pairs' X).apply_symm_apply (pairs X x)
  have respects : ∀ (X W : Ob) (h : W ⟶ X) (x : X ⟶ P), τ W (h ≫ x) = h ≫ τ X x := by
    intro X W h x
    apply (hQ W).1
    refine (spec W (h ≫ x)).trans ?_
    have := spec X x
    simp only [Prod.mk.injEq] at this
    simp only [Category.assoc, this]
  have iso := ((Claim2.certificate P Q τ respects).2
    fun X => (pairs' X).symm.bijective.comp (pairs X).bijective).1
  exact ⟨@asIso _ _ _ _ _ iso⟩

end Arche.Developments.AskTheIdentity.Claim3
