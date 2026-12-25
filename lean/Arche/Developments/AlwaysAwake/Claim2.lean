set_option autoImplicit false

namespace Arche.Developments.AlwaysAwake.Claim2

/-!
Certificate for the claim `m2` of `dev.logic.sentences.quantifiers.always-awake`, stated in the section
"One direction".
-/

universe u v

/-- The claim `m2`. -/
theorem certificate :
    -- one for all gives for each one, for all types `X` and `Y` and every relation `W`
    (∀ (X : Type u) (Y : Type v) (W : X → Y → Prop), (∃ x, ∀ y, W x y) → ∀ y, ∃ x, W x y) ∧
    -- in a set with at least two elements the other step fails for `x = y`
    ∀ X : Type u, (∃ a b : X, a ≠ b) → (∀ y : X, ∃ x : X, x = y) ∧ ¬ ∃ x : X, ∀ y : X, x = y := by
  refine ⟨?_, ?_⟩
  · rintro X Y W ⟨x₀, h⟩ y
    exact ⟨x₀, h y⟩
  · rintro X ⟨a, b, hab⟩
    exact ⟨fun y => ⟨y, rfl⟩, fun ⟨x, h⟩ => hab ((h a).symm.trans (h b))⟩

end Arche.Developments.AlwaysAwake.Claim2
