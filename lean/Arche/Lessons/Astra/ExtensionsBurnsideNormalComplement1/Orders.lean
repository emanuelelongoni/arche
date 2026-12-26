import Mathlib
namespace Arche.Lessons.Astra.ExtensionsBurnsideNormalComplement1.Orders
open Subgroup
open scoped Pointwise
noncomputable section

variable {G : Type*} [Group G] [Finite G] {p a m : ℕ} [hp : Fact p.Prime]

def Complement (p : ℕ) (K : Subgroup G) [K.Normal] :=
  ¬ p ∣ Nat.card K ∧ IsPGroup p (G ⧸ K)

#check Nat.Prime.coprime_iff_not_dvd
#check Nat.Coprime.dvd_of_dvd_mul_left
#check Nat.Coprime.pow_left
#check Nat.Coprime.pow_right
#check Subgroup.card_eq_card_quotient_mul_card_subgroup
#check Subgroup.card_quotient_mul_card_subgroup
#check Subgroup.isComplement'_of_coprime
#check Subgroup.IsComplement'.QuotientMulEquiv
#check Subgroup.IsComplement'.symm
#check SemidirectProduct.mulEquivSubgroup
#check Subgroup.orderOf_mem_dvd_card
#check orderOf_submonoid
#check orderOf_subgroup
#check orderOf_map_dvd
#check Nat.factorization_mul
#check Nat.Prime.factorization_pow
#check IsPGroup.iff_card
#check Subgroup.characteristic_iff_le_comap
#check Subgroup.card_bot
#check Subgroup.card_top
#check QuotientGroup.quotientBot
#check Subgroup.card_subgroup_dvd_card
#check Subgroup.disjoint_of_coprime_natCard

end
end Arche.Lessons.Astra.ExtensionsBurnsideNormalComplement1.Orders
