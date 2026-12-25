import Mathlib.Data.Set.Image

set_option autoImplicit false

namespace Arche.Developments.QuestionsAtADistance.Claim4

/-!
Certificate for the claim `m4` of `dev.set.maps.there-and-back.questions-at-a-distance`, stated in
the margin note on injective and surjective maps.
-/

open Function

/-- The claim `m4`. -/
theorem certificate (X Y : Type*) (f : X → Y) :
    -- a map that is injective and surjective has exactly one inverse
    (Injective f ∧ Surjective f → ∃! g : Y → X, g ∘ f = id ∧ f ∘ g = id) ∧
    -- for an inverse `g`, the preimage under `f` is the image under `g`
    ∀ g : Y → X, g ∘ f = id → f ∘ g = id → ∀ B : Set Y, f ⁻¹' B = g '' B := by
  refine ⟨fun hf => ?_, fun g h1 h2 B => Set.ext fun x => ⟨fun hx => ?_, ?_⟩⟩
  · obtain ⟨g, h1, h2⟩ := bijective_iff_has_inverse.1 hf
    refine ⟨g, ⟨funext h1, funext h2⟩, fun k hk => funext fun y => hf.1 ?_⟩
    exact (congrFun hk.2 y).trans (h2 y).symm
  · exact ⟨f x, hx, congrFun h1 x⟩
  · rintro ⟨y, hy, rfl⟩
    have h3 : f (g y) = y := congrFun h2 y
    exact Set.mem_preimage.2 (h3.symm ▸ hy)

end Arche.Developments.QuestionsAtADistance.Claim4
