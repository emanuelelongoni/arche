import Arche.Lessons.First.W1Maps.InheritedInverses

set_option autoImplicit false

namespace Arche.Developments.TheWayBack.Claim4

/-!
Certificate for the claim `m4` of `dev.set.maps.composite.the-way-back`: the figure at "send it back
to where it came from" and the picture of arrows. The places of a map with three arrows are the
elements `0, 1, 2` of `Fin 3`, and `![a, b, c]` is the map with these values.
-/

open Function Arche.Lessons.First.W1Maps.InheritedInverses

universe u v

/-- The claim `m4`. -/
theorem certificate :
    -- an injective map from a set with 2 elements to a set with 4 elements has 4 left inverses
    (∀ (X : Type u) (Y : Type v) (f : X → Y), Nat.card X = 2 → Nat.card Y = 4 → Injective f →
      Nat.card {g : Y → X // g ∘ f = id} = 4) ∧
    -- the map that is drawn is one of these
    Injective (![0, 2] : Fin 2 → Fin 4) ∧
    -- the four maps in the picture of arrows
    (¬ Injective (![0, 0, 2] : Fin 3 → Fin 3) ∧ ¬ Surjective (![0, 0, 2] : Fin 3 → Fin 3)) ∧
    (Injective (![0, 2, 3] : Fin 3 → Fin 4) ∧ ¬ Surjective (![0, 2, 3] : Fin 3 → Fin 4)) ∧
    (¬ Injective (![0, 0, 1] : Fin 3 → Fin 2) ∧ Surjective (![0, 0, 1] : Fin 3 → Fin 2)) ∧
    Bijective (![1, 0, 2] : Fin 3 → Fin 3) := by
  refine ⟨fun X Y f hX hY inj => ?_, by decide, by decide, by decide, by decide, by decide⟩
  have : Finite X := Nat.finite_of_card_ne_zero (by omega)
  have : Finite Y := Nat.finite_of_card_ne_zero (by omega)
  rw [number_of_left_inverses inj, hX, hY]
  rfl

end Arche.Developments.TheWayBack.Claim4
