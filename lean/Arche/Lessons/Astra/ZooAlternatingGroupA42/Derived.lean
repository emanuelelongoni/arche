import Arche.Lessons.Astra.ZooAlternatingGroupA41.Classes
import Arche.Lessons.Astra.ZooAlternatingGroupA41.Subgroups

namespace Arche.Lessons.Astra.ZooAlternatingGroupA42.Derived
open Arche.Lessons.Astra.ZooAlternatingGroupA41
open Arche.Lessons.Astra.ZooAlternatingGroupA41.Classes
open Arche.Drills.Claims.AlternatingFour (A4 card_a4 order_c)
open Arche.Lessons.CertFour.PermSmall.Shared (VA card_VA)
open scoped commutatorElement Pointwise

#synth VA.Normal
#check isCyclic_of_prime_card
#check IsCyclic.mulEquiv
#check IsCyclic.commGroup
#check commutator_le_ker
#check Abelianization.commutator_subset_ker
#check commutator_le_iff
#check commutator_eq_closure
#check commutatorElement_mem_commutator
#check Subgroup.commutator_mem_commutator
#check QuotientGroup.ker_mk'
#check QuotientGroup.quotientMulEquivOfEq
#check Subgroup.card_quotient_mul_card_subgroup
#check Subgroup.disjoint_of_coprime_natCard
#check Subgroup.isComplement'_of_card_mul_and_disjoint
#check Subgroup.IsComplement.mul_eq
#check Subgroup.card_top
#check Subgroup.card_bot
#check Abelianization
#print Abelianization
