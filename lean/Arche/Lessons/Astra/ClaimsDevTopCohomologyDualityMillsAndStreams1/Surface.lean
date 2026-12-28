import Arche.Lessons.Astra.ClaimsDevTopCohomologyDualityMillsAndStreams1.Flow
import Arche.Lessons.Astra.ClaimsDevTopCohomologyDualityMillsAndStreams1.Rings

namespace Arche.Lessons.Astra.ClaimsDevTopCohomologyDualityMillsAndStreams1.Surface
open Rings Arche.Lessons.Astra.ClaimsDevTopCohomologyDualityMillsAndStreams1.Flow

theorem certificate :
    (∀ v : Town,
      Function.Injective (sector v) ∧
      (∀ j, sector v j = triangle (v+(label j).1) (label j).2) ∧
      (∀ i a, v ∈ triangle i a → ∃ j, sector v j = triangle i a) ∧
      (∀ j, sector v j ∩ sector v (j+1) = {v, v + spoke (j+1)} ∧ v ≠ v + spoke (j+1)) ∧
      (Finset.univ.image (sector v)).card = 6) ∧
    (∀ {E T : Type} [DecidableEq E] [DecidableEq T] [Fintype E]
      (L R : E → T) (x : T) (w : E → ℤ),
      Walk L R x x w → ∀ t, boundary L R w t = 0) :=
  ⟨seven, fun L R _ _ h => Flow.closed L R h⟩
end Arche.Lessons.Astra.ClaimsDevTopCohomologyDualityMillsAndStreams1.Surface
