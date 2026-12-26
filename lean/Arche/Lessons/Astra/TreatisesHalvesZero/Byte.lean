import Mathlib
open Polynomial
example {K : Type*} [Field K] [CharP K 2] (a : K)
 (h : a^8+a^4+a^3+a^2+1=0) : a^16 = a^6+a^3+a^2 := by grind
#check Polynomial.Monic.irreducible_iff_lt_natDegree_lt
#check AdjoinRoot.powerBasis
#check AdjoinRoot.powerBasis_dim
#check Module.card_fintype
#check Module.card_fintype_of_finrank
#check AdjoinRoot.mk_self
#check AdjoinRoot.mk_X
#check AdjoinRoot.mk_eq_zero
#check WfDvdMonoid.exists_irreducible_factor
#check Polynomial.isUnit_iff_natDegree_eq_zero
#check IsPrimitiveRoot.of_prime
#check IsPrimitiveRoot.mk_of_lt
#check IsPrimitiveRoot.iff
#check IsPrimitiveRoot.pow_inj
#check IsPrimitiveRoot.pow_inj_mod
#check FiniteField.pow_card_sub_one_eq_one
#check Polynomial.natDegree_le_of_dvd
