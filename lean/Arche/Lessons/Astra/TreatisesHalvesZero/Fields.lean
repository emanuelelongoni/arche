import Mathlib

namespace Arche.Lessons.Astra.TreatisesHalvesZero.Fields

open Polynomial Ideal

#check IsField.mk
#check IsCoprime
#check Irreducible.coprime_iff_not_dvd
#check Irreducible.isCoprime_iff_not_dvd
#check Prime.coprime_iff_not_dvd
#check ZMod.intCast_surjective
#check ZMod.intCast_zmod_eq_zero_iff_dvd
#check IsMaximal.ne_top
#check Ideal.Quotient.nontrivial
#check Ideal.Quotient.mk_eq_mk
#check Ideal.Quotient.eq_zero_iff_mem
#check Ideal.mem_span_singleton
#check Ideal.span_singleton_eq_top
#check Polynomial.dvd_iff_isRoot
#check Polynomial.natDegree_mul
#check Polynomial.card_roots'
#check Polynomial.card_roots
#check Int.prime_ofNat_of_prime
#check IsCoprime.symm
