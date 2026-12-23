import Mathlib
namespace Arche.Lessons.ProjectivePlanes.Quadrilateral
open Matrix
variable {K : Type*} [Field K]
abbrev V (K : Type*) := Fin 3 → K
def bracket (a b c : V K) := a ⬝ᵥ crossProduct b c
def diag (a b c d : V K) := crossProduct (crossProduct a b) (crossProduct c d)

lemma swap (a b c : V K) : bracket b a c = -bracket a b c := by
  unfold bracket
  rw [triple_product_permutation b a c,← cross_anticomm b c,dotProduct_neg]

-- The standard diagonal rows, transported by the adapted basis matrix.
lemma standard (a b c : V K) :
    bracket (a+b) (a+c) (b+c) = -(1+1 : K) * bracket a b c := by
  let T : Matrix (Fin 3) (Fin 3) K := !![1,1,0;1,0,1;0,1,1]
  have det : T.det = -(1+1 : K) := by simp [T,det_fin_three]; ring
  have rows : T * of ![a,b,c] = of ![a+b,a+c,b+c] := by
    ext i j
    fin_cases i <;> simp [T,Matrix.mul_apply,Fin.sum_univ_succ]
  unfold bracket
  rw [triple_product_eq_det,triple_product_eq_det]
  exact (congrArg Matrix.det rows.symm).trans ((det_mul _ _).trans (by rw [det]; rfl))

lemma scale (x y z : K) (a b c : V K) :
    bracket (x • a) (y • b) (z • c) = x*y*z*bracket a b c := by
  simp [bracket,smul_dotProduct,dotProduct_smul]
  ring

/-- geo.projective.quadrilateral.proof. Collinearity is vanishing of the row determinant,
and opposite sides intersect by taking the cross product of their coefficients. -/
theorem certificate (a b c d : V K) (abc : bracket a b c ≠ 0)
    (abd : bracket a b d ≠ 0) (acd : bracket a c d ≠ 0) (bcd : bracket b c d ≠ 0) :
    bracket (diag a b c d) (diag a c b d) (diag b c a d) = 0 ↔ (1:K)+1 = 0 := by
  let A := bracket b c d • a
  let B := (-bracket a c d) • b
  let C := bracket a b d • c
  have basis : bracket A B C ≠ 0 := by
    unfold A B C
    rw [scale]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero bcd (neg_ne_zero.mpr acd)) abd) abc
  have p : diag a b c d = -(A+B) := by
    unfold diag A B bracket
    rw [cross_cross_eq_smul_sub_smul]
    module
  have q : diag a c b d = A+C := by
    rw [diag,cross_cross_eq_smul_sub_smul]
    change bracket a b d • c - bracket c b d • a = _
    rw [swap b c d]
    unfold A C
    module
  have r : diag b c a d = -(B+C) := by
    rw [diag,cross_cross_eq_smul_sub_smul]
    change bracket b a d • c - bracket c a d • b = _
    rw [swap a b d,swap a c d]
    unfold B C
    module
  have signs (x y z : V K) : bracket (-x) y (-z) = bracket x y z := by
    simp only [bracket,map_neg,neg_dotProduct,dotProduct_neg,neg_neg]
  rw [p,q,r,signs,standard]
  rw [mul_eq_zero,or_iff_left basis,neg_eq_zero]
end Arche.Lessons.ProjectivePlanes.Quadrilateral
