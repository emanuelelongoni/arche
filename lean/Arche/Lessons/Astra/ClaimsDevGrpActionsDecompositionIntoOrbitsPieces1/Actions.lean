import Arche.Lessons.Astra.ClaimsDevGrpActionsDecompositionIntoOrbitsPieces1.Symmetric
import Arche.Lessons.Astra.ClaimsDevGrpActionsDecompositionIntoOrbitsPieces1.Klein

namespace Arche.Lessons.Astra.ClaimsDevGrpActionsDecompositionIntoOrbitsPieces1.Actions

/-- Both directions for S₃ and every labelling of the Klein four-group. -/
theorem certificate.{u,v,w} : Symmetric.claim.{v,w} ∧ Klein.claim.{u,v,w} :=
  ⟨Symmetric.certificate, Klein.certificate⟩

end Arche.Lessons.Astra.ClaimsDevGrpActionsDecompositionIntoOrbitsPieces1.Actions
