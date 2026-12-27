import Arche.Lessons.Astra.ExtensionsAllSylowCyclic1.Auto

namespace Arche.Lessons.Astra.ExtensionsAllSylowCyclic1.Quotient
open Subgroup
open scoped IsMulCommutative
variable {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]

#check IsCyclic.unique_subgroup
#check Subgroup.eq_of_le_of_card_ge
#check IsCyclic.subgroup_eq_of_card_eq
#check Subgroup.characteristic_iff_map_eq
#check Subgroup.card_map_of_injective
#check Subgroup.card_map_mul_card_inf_ker_eq
#check Subgroup.card_map_mul_card_ker_eq
#check Nat.ordCompl
#check Nat.not_dvd_ordCompl
#check Nat.ordProj
#check Nat.ordProj_dvd
#check Nat.ordProj_mul_ordCompl_eq_self
#check Nat.factorization_pos_of_dvd
#check Subgroup.eq_top_of_card_eq
#check Subgroup.map_zpowers
#check MonoidHom.map_zpowers
#check orderOf_pow
#check Nat.Coprime.gcd_eq_one
#check Subgroup.map_eq_top_iff
#check Subgroup.comap_map_eq
#check Subgroup.normalizerMonoidHom
#check MulAut.conjNormal
#check Subgroup.normalizer_eq_top
#check Subgroup.centralizer_sup
#check Subgroup.le_centralizer_iff_isMulCommutative
#check Subgroup.commutator_self_eq_bot_iff
#check IsPGroup.le_sylow_of_normal
#check map_commutator_of_surjective
#check QuotientGroup.quotientQuotientEquivQuotient
#check QuotientGroup.map_surjective_of_surjective
#check Nat.Prime.not_coprime_iff_dvd
#check Subgroup.index_eq_card
#check Nat.gcd_eq_right
#check Nat.gcd_eq_left
