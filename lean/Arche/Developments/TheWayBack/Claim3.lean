import Arche.Lessons.First.W1Maps.InheritedInverses

set_option autoImplicit false

namespace Arche.Developments.TheWayBack.Claim3

/-!
Certificate for the claim `m3` of `dev.set.maps.composite.the-way-back`, stated in the section
"Both", in the sentence before the note.
-/

open Arche.Lessons.First.W1Maps.InheritedInverses

universe u v

/-- The claim `m3`. -/
theorem certificate (X : Type u) (Y : Type v) (f : X → Y) (g h : Y → X)
    (hg : g ∘ f = id) (hh : f ∘ h = id) :
    -- the line of the reading, one equation after the other
    (g = g ∘ (f ∘ h) ∧ g ∘ (f ∘ h) = (g ∘ f) ∘ h ∧ (g ∘ f) ∘ h = h) ∧
    g = h ∧
    -- all left inverses and all right inverses are the same map
    (∀ g' : Y → X, g' ∘ f = id → g' = g) ∧
    (∀ h' : Y → X, f ∘ h' = id → h' = g) ∧
    -- there is exactly one of each kind
    (∃! g' : Y → X, g' ∘ f = id) ∧ ∃! h' : Y → X, f ∘ h' = id := by
  -- any left inverse and any right inverse are equal
  have same : ∀ g' h' : Y → X, g' ∘ f = id → f ∘ h' = id → g' = h' := fun _ _ => left_eq_right
  have left : ∀ g' : Y → X, g' ∘ f = id → g' = g := fun g' h1 =>
    (same g' h h1 hh).trans (same g h hg hh).symm
  have right : ∀ h' : Y → X, f ∘ h' = id → h' = g := fun h' h1 => (same g h' hg h1).symm
  refine ⟨⟨by rw [hh]; rfl, rfl, by rw [hg]; rfl⟩, same g h hg hh, left, right, ⟨g, hg, left⟩,
    ⟨h, hh, fun h' h1 => (right h' h1).trans (same g h hg hh)⟩⟩

end Arche.Developments.TheWayBack.Claim3
