import Mathlib

namespace Arche.Lessons.Astra.ProductsInternalSemidirectProduct1.Intermediate

open Subgroup
open scoped Pointwise

section
variable {G : Type*} [Group G] {N H : Subgroup G} [N.Normal]

#check Subgroup.isComplement'_of_disjoint_and_mul_eq_univ
#check Subgroup.IsComplement'.mul_eq
#check Subgroup.IsComplement'.mul_eq_univ
#check Subgroup.mul_inf_assoc
#check Subgroup.inf_mul_assoc
#check Subgroup.coe_mul_of_right_le_normalizer_left
#check Subgroup.coe_sup_of_right_le_normalizer_left
#check Subgroup.coe_mul_of_normal
#check Subgroup.coe_mul_of_normal_left
#check Subgroup.coe_bot
#check Subgroup.map_subgroupOf_eq_of_le
#check Subgroup.map_subgroupOf_eq_inf
#check Subgroup.subgroupOf_map_subtype
#check Subgroup.map_inf
#check Subgroup.map_inf_eq
#check Subgroup.map_inf_eq_of_ker_le_left
#check Subgroup.map_eq_bot_iff
#check Subgroup.equivMapOfInjective
#check Subgroup.equivMapOfInjective_apply
#check Subgroup.injOn_iff_map_eq_one
#check Subgroup.map_sup
end
end Arche.Lessons.Astra.ProductsInternalSemidirectProduct1.Intermediate
