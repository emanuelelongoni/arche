import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Every group is a quotient of the free group on its underlying set
-/

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.FreePresentations2.UnderlyingSet

/-- grp.free.every-group-a-quotient.proof-free-on-the-underlying-set.
There is exactly one homomorphism `f` from the free group on the symbols `x_g`, `g ∈ G`, to `G` with
`f(x_g) = g`. It is onto, and `w K ↦ f(w)` is an isomorphism from the quotient by its kernel `K`
to `G`. -/
theorem quotient_of_free_on_underlying_set (G : Type*) [Group G] :
    ∃ f : FreeGroup G →* G, (∀ g, f (.of g) = g) ∧
      (∀ f' : FreeGroup G →* G, (∀ g, f' (.of g) = g) → f' = f) ∧
      Function.Surjective f ∧
      ∃ e : FreeGroup G ⧸ f.ker ≃* G, ∀ w : FreeGroup G, e (w : FreeGroup G ⧸ f.ker) = f w := by
  -- the extension of `x_g ↦ g`
  let f : FreeGroup G →* G := FreeGroup.lift fun g => g
  have hf : ∀ g, f (.of g) = g := fun g => FreeGroup.lift_apply_of
  -- every `g` is the image of `x_g`
  have onto : Function.Surjective f := fun g => ⟨.of g, hf g⟩
  exact ⟨f, hf, fun f' h => FreeGroup.ext_hom _ _ fun g => (h g).trans (hf g).symm, onto,
    QuotientGroup.quotientKerEquivOfSurjective f onto, fun _ => rfl⟩

end Arche.Lessons.GroupProofs.FreePresentations2.UnderlyingSet
