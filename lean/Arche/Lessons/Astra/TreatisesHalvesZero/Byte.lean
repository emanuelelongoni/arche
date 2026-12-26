import Mathlib
namespace Arche.Lessons.Astra.TreatisesHalvesZero.Byte
open Polynomial
variable {K : Type*} [Field K] [CharP K 2]
private lemma period (a : K) (h : a^8+a^4+a^3+a^2+1=0) :
    a^255 = 1 ∧ a^85 ≠ 1 ∧ a^51 ≠ 1 ∧ a^15 ≠ 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind
#check Polynomial.natDegree_eq_zero_of_isUnit
#check isPrimitiveRoot_iff
#check isPrimitiveRoot_of_orderOf_eq
#check orderOf_dvd_of_pow_eq_one
#check pow_orderOf_eq_one
#check AdjoinRoot.fintype
#check AdjoinRoot.fintypeOfMonic
#check AdjoinRoot.finite
#check Polynomial.monic_X_pow_add

