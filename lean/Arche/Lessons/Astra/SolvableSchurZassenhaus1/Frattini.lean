import Arche.Lessons.Astra.SolvableSchurZassenhaus1.Transversals
import Mathlib.GroupTheory.SemidirectProduct

namespace Arche.Lessons.Astra.SolvableSchurZassenhaus1.Frattini

open Subgroup
open scoped SemidirectProduct
universe u

variable {G : Type u} [Group G] [Finite G]

#check relIndex_comap
#check MonoidHom.comap_bot
#check map_comap_eq_self_of_surjective
#check IsPGroup.map
#check card_subtype
#check Subgroup.card_subgroupOf
#check Subgroup.card_subgroupOf_le
#check Subgroup.card_dvd_of_le
#check Subgroup.card_lt_of_lt
#check Sylow.normalizer_sup_eq_top
#check Subgroup.map_subtype_le
#check Subgroup.Normal.map
#check QuotientGroup.mk'_surjective
#check Subgroup.index_map_eq
#check Subgroup.IsComplement'.QuotientMulEquiv
#check SemidirectProduct.mulEquivSubgroup
#check Subgroup.normalizer_eq_top
end Arche.Lessons.Astra.SolvableSchurZassenhaus1.Frattini
