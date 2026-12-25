import Mathlib.Data.Set.Function

set_option autoImplicit false

namespace Arche.Developments.WhatFixedPointsKnow.Claim9

/-!
Certificate for the claim `m9` of `dev.ana.contract.converse.what-fixed-points-know`, stated in the
section "If the first step is not good": no distance is mentioned.
-/

/-- The claim `m9`. -/
theorem certificate :
    (∀ (X : Type*) (S U : X → X), (∀ x, U (S x) = S (U x)) →
      -- the only fixed point is left alone
      (∀ p, S p = p → (∀ y, S y = y → y = p) → U p = p) ∧
      -- in any case fixed points go to fixed points
      Set.MapsTo U {x | S x = x} {x | S x = x}) ∧
    -- if there are several, the symmetry may exchange them
    ∃ S U : Bool → Bool, (∀ x, U (S x) = S (U x)) ∧ S true = true ∧ S false = false ∧
      U true = false ∧ U false = true := by
  refine ⟨fun X S U h => ?_, id, not, fun _ => rfl, rfl, rfl, rfl, rfl⟩
  have maps {x : X} (hx : S x = x) : S (U x) = U x := by rw [← h, hx]
  exact ⟨fun p hp only => only _ (maps hp), fun x hx => maps hx⟩

end Arche.Developments.WhatFixedPointsKnow.Claim9
