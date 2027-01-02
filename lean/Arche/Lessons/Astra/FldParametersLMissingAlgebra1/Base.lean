import Arche.Lessons.Astra.FldParametersLMissingAlgebra1.Groups
import Arche.Lessons.Astra.FldParametersLMissingAlgebra1.Resize
import Arche.Lessons.Astra.FldParametersLMissingAlgebra1.Bridge
import Mathlib
namespace Arche.Lessons.Astra.FldParametersLMissingAlgebra1.Base
open IntermediateField
open scoped IntermediateField
theorem generated {L : Type*} [Field L] (φ : RatFunc ℂ →+* L) (f : L) (hf : φ RatFunc.X = f) :
    letI := (φ.comp (RatFunc.C : ℂ →+* RatFunc ℂ)).toAlgebra
    Set.range φ = (ℂ⟮f⟯ : Set L) ∧ Nonempty (RatFunc ℂ ≃ₐ[ℂ] ℂ⟮f⟯) := by
  let := (φ.comp (RatFunc.C : ℂ →+* RatFunc ℂ)).toAlgebra
  let a : RatFunc ℂ →ₐ[ℂ] L := {φ with commutes' := fun c => by rw [RatFunc.algebraMap_eq_C]; rfl}
  have eq : a.fieldRange = ℂ⟮f⟯ := by
    rw [AlgHom.fieldRange_eq_map, ← RatFunc.adjoin_X, adjoin_map, Set.image_singleton]
    rw [show a RatFunc.X = f from hf]
  exact ⟨by rw [← eq]; rfl, ⟨a.equivFieldRange.trans (equivOfEq eq)⟩⟩
end Arche.Lessons.Astra.FldParametersLMissingAlgebra1.Base
