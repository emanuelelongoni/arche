import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic

namespace Arche.Lessons.Astra.ClaimsDevLinNumericEigenvaluesWhereTheErrorPoints1.QR
open Matrix
#check col_mul_eq_mulVec_col
#check mulVec_eq_sum
#check blockTriangular_inv_of_blockTriangular
#check blockTriangular_one
#check isUnit_iff_isUnit_det
#check Matrix.isUnit_iff_isUnit_det
#check IsUnit.invertible
#check Matrix.mul_inv_of_invertible
#check Submodule.map_span
#check mulVec_single_one
#check Matrix.toLin'
