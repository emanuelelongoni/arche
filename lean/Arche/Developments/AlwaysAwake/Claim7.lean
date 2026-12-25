import Arche.Developments.AlwaysAwake.Claim3
import Mathlib.Data.Fintype.Lattice

set_option autoImplicit false

namespace Arche.Developments.AlwaysAwake.Claim7

/-!
Certificate for the claim `m7` of `dev.logic.sentences.quantifiers.always-awake`, the third part of the
proof that the reading asks for at its end. The rota is taken from `Claim3`.
-/

/-- The claim `m7`. -/
theorem certificate (X Y : Set ℕ) (hY : Y.Finite) (hne : Y.Nonempty) (W : X → Y → Prop)
    (hW : ∀ (x x' : X) (y : Y), x < x' → W x y → W x' y) :
    (∃ x, ∀ y, W x y) ↔ ∀ y, ∃ x, W x y := by
  refine ⟨fun ⟨x₀, h⟩ y => ⟨x₀, h y⟩, fun h => ?_⟩
  obtain ⟨g, hg⟩ := (Claim3.rota W).1 h
  -- the largest among the finitely many values of the rota
  have : Finite Y := hY
  have : Nonempty Y := hne.to_subtype
  obtain ⟨y₀, hmax⟩ := Finite.exists_max g
  refine ⟨g y₀, fun y => ?_⟩
  rcases (hmax y).eq_or_lt with he | hlt
  · exact he ▸ hg y
  · exact hW _ _ y hlt (hg y)

end Arche.Developments.AlwaysAwake.Claim7
