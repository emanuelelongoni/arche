import Mathlib
import Arche.Lessons.PGroups.CyclicMaximalSubgroup
import Arche.Lessons.PGroups.HeisenbergRecognition
import Arche.Lessons.PGroups.PSquaredByPRecognition
import Arche.Lessons.PGroups.MaximalSubgroupsHaveIndexP

namespace Arche.Lessons.Astra.PgroupsOrderPCubed1.Extend

open Arche.Lessons.PGroups Subgroup
open scoped commutatorElement
noncomputable section

variable {p : ℕ} [hp : Fact p.Prime] {G : Type*} [Group G]

#check Nat.one_lt_card_iff_nontrivial
#check AddCommGroup.zmodModule
#check AddMonoidHom.toZModLinearMap
#check charP_of_injective_algebraMap
#check sub_pow_char_of_commute
#check Module.card_eq_pow_finrank
#check Nat.pow_right_injective
#check Module.End.ker_pow_le_ker_pow_finrank
#check IsPGroup.isMulCommutative_of_card_eq_prime_sq
#check MaximalSubgroupsHaveIndexP.exists_maximal
#check MaximalSubgroupsHaveIndexP.normaliser_of_a_maximal_subgroup
#check IsCyclic.commGroup
#check isCyclic_of_orderOf_eq_card
#check HeisenbergRecognition.normal_form
#check PSquaredByPRecognition.recognition
end
end Arche.Lessons.Astra.PgroupsOrderPCubed1.Extend
