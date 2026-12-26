import Arche.Lessons.SingularValues.Consequences
open Arche.Lessons.SingularValues.Existence Arche.Lessons.SingularValues.Consequences
open Matrix LinearMap
open scoped RealInnerProductSpace
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevLinSvdAxesCrossOnRubber1.Turning

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev O (n : ℕ) := E n ≃ₗᵢ[ℝ] E n
abbrev Mat (m n : ℕ) := Matrix (Fin m) (Fin n) ℝ
variable {n m : ℕ}

#check OrthonormalBasis.equiv_apply_basis
#check OrthonormalBasis.mk
#check OrthonormalBasis.coe_mk
#check LinearIndependent.span_eq_top_of_card_eq_finrank
#check LinearIsometryEquiv.ofSurjective
#check LinearIsometryEquiv.ofEq
#check LinearMap.surjective_of_injective
#check Matrix.toLpLin_mul_same
#check Matrix.toLpLin_one
#check LinearMap.adjoint_inner_right
#check Matrix.toEuclideanLin_conjTranspose_eq_adjoint
#check Matrix.transpose_eq_conjTranspose
#check LinearMap.isSymmetric_adjoint_comp_self
#check OrthonormalBasis.sum_repr
#check smul_left_injective
#check smul_right_injective
#check real_inner_smul_left
#check real_inner_self_eq_norm_sq
#check LinearIsometryEquiv.inner_map_map
#check LinearIsometryEquiv.ext
#check norm_eq_one_iff
#check LinearMap.isometry_iff_adjoint_comp_self
#check LinearMap.isometryOfInner
#check Matrix.orthogonalGroup
#check finrank_euclideanSpace_fin
