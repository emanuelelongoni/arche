import Mathlib

namespace Arche.Lessons.Astra.AbelianGenerators1.Exponents

open Subgroup

noncomputable section

variable {G : Type*} [CommGroup G]

#check Subgroup.mem_sup
#check Subgroup.mem_sup_of_normal_left
#check Subgroup.closure_union
#check Subgroup.closure_singleton
#check Subgroup.closure_eq
#check Group.rank_spec
#check Group.fg_iff
#check Subgroup.fg_closure
#check Subgroup.fg_iff
#check Subgroup.fg_iff_subgroup_fg
#check Subgroup.rank_closure_finite_le_nat_card
#check Cardinal.mk_range_le
#check Nat.card_range_le
#check Finset.equivFinOfCardEq
#check Finset.equivFin
#check Fin.snoc_castSucc
#check Fin.snoc_last
#check Int.mem_zmultiples_iff
#check Int.natCast_natAbs
#check Int.emod_add_mul_ediv
#check Int.emod_eq_zero_of_dvd
#check Int.dvd_of_emod_eq_zero
#check AddSubgroup.zmultiples_eq_of_isLeast_mem_and_pos
#check Nat.find_min'
#check Subgroup.closure_le
#check Subgroup.closure_mono
#check Int.emod_lt_of_pos
#check Int.emod_nonneg
#check Int.natAbs_pos
#check Fin.lastCases
end
end Arche.Lessons.Astra.AbelianGenerators1.Exponents
