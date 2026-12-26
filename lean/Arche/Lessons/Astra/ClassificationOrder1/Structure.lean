import Mathlib

namespace Arche.Lessons.Astra.ClassificationOrder1.Structure

abbrev C (n : ℕ) := Multiplicative (ZMod n)

#check Equiv.piCongrLeft'
#check Equiv.piCongrLeft
#check Equiv.piFinSucc
#check Equiv.piFinTwo
#check MulEquiv.piUnique
#check MulEquiv.prodCongr
#check MulEquiv.prodComm
#check Fin.prod_univ_two
#check Fin.prod_univ_three
#check Nat.pow_le_pow_iff_right
#check Nat.finite_of_card_ne_zero
#check Finset.prod_le_prod'
#check Finset.prod_le_prod
#check Nat.card_zmod
#check Fintype.equivFin
#check Finset.prod_const
#check Nat.card_pi
