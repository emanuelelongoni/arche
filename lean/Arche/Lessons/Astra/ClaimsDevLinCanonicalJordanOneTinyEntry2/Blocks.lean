import Arche.Lessons.Operator.Jordan

namespace Arche.Lessons.Astra.ClaimsDevLinCanonicalJordanOneTinyEntry2.Blocks
open Module LinearMap Polynomial Arche.Lessons.Operator.Chains Arche.Lessons.Operator.Jordan
open scoped Classical
noncomputable section

abbrev Mat := Matrix (Fin 6) (Fin 6) ℂ
abbrev V := Fin 6 → ℂ

#check Matrix.toLin'_pow
#check Matrix.toLin'_one
#check Matrix.toLin'_apply'
#check Matrix.finrank_range_mulVecLin
#check Matrix.charpoly_toLin'
#check LinearMap.charpoly_toLin'
#check LinearMap.finrank_maxGenEigenspace_eq
#check Module.End.maxGenEigenspace_eq_genEigenspace_finrank
#check Module.End.genEigenspace_nat
#check Polynomial.rootMultiplicity_mul_X_sub_C_pow
#check Polynomial.rootMultiplicity_eq_zero
#check Finset.single_le_sum
#check Finset.sum_eq_sum_iff_of_le
#check Finset.sum_ite_eq
#check Finset.sum_boole
#check Finset.card_eq_one
#check IsAlgClosed.splits
#check Idx
