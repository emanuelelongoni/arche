import Arche.Lessons.Astra.AbelianInvariantFactors1.Collect
import Arche.Lessons.Astra.AbelianInvariantFactors1.Shared

namespace Arche.Lessons.Astra.AbelianInvariantFactors1.Collection
open Arche.Lessons.CertFour.AbFinite.InvariantFactors

theorem certificate :
    (type_of% (@exists_chain)) ∧ (type_of% (@Collect.unique)) ∧
    (type_of% (@Collect.formulas)) ∧ (type_of% (@Collect.fromElementary)) ∧
    (type_of% (@Shared.consequences)) :=
  ⟨@exists_chain,@Collect.unique,@Collect.formulas,@Collect.fromElementary,@Shared.consequences⟩
end Arche.Lessons.Astra.AbelianInvariantFactors1.Collection
