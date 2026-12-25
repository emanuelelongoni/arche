import Arche.Lessons.Descriptions

set_option autoImplicit false

namespace Arche.Developments.TwoWaysNotBald.Claim2

/-!
Certificate for the claim `m2` of `dev.phil.absent.denial.two-ways-not-bald`: "Is one of the two
true?" is refuted by a world without a king and by the square roots of `-1` in the integers.
-/

open Arche.Lessons.Descriptions

universe u

/-- The claim `m2`. -/
theorem certificate :
    -- it is false that for all properties the sentence or its narrow denial is true
    (¬ ∀ (M : Type u) (F G : M → Prop), The F G ∨ Narrow F G) ∧
    -- it fails for every `F` that no element has, whatever `G` is
    (∀ (M : Type u) (F : M → Prop), (∀ x, ¬ F x) → ∀ G : M → Prop, ¬ (The F G ∨ Narrow F G)) ∧
    -- no integer has the square `-1`, and there the claim fails with every `G`
    ((∀ x : ℤ, x * x ≠ -1) ∧
      ∀ G : ℤ → Prop, ¬ (The (fun x : ℤ => x * x = -1) G ∨ Narrow (fun x : ℤ => x * x = -1) G)) ∧
    -- every element is `G` or is not `G`
    ∀ (M : Type u) (G : M → Prop) (x : M), G x ∨ ¬ G x := by
  have h : ∀ (M : Type u) (F : M → Prop), (∀ x, ¬ F x) → ∀ G : M → Prop,
      ¬ (The F G ∨ Narrow F G) := fun M F hF G hG =>
    not_or.2 (false_middle.2.2.2 M F (.inl hF) G) hG
  have none := false_middle.{0}.2.1.1
  have h0 : ∀ G : ℤ → Prop,
      ¬ (The (fun x : ℤ => x * x = -1) G ∨ Narrow (fun x : ℤ => x * x = -1) G) := fun G =>
    not_or.2 (false_middle.{0}.2.2.2 ℤ _ (.inl none) G)
  exact ⟨false_middle.1, h, ⟨none, h0⟩, fun _ _ _ => Classical.em _⟩

end Arche.Developments.TwoWaysNotBald.Claim2
