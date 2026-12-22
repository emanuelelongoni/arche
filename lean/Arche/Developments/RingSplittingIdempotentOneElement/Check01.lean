import Mathlib.Data.ZMod.Basic

namespace Arche.Developments.RingSplittingIdempotentOneElement.Check01

/-- In `ℤ/12` an element is its own square exactly when it is `0`, `1`, `4` or `9`. -/
theorem certificate :
    ∀ x : ZMod 12, x * x = x ↔ x = 0 ∨ x = 1 ∨ x = 4 ∨ x = 9 := by
  decide

end Arche.Developments.RingSplittingIdempotentOneElement.Check01
