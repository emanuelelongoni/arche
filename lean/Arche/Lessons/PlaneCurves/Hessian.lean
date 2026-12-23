import Arche.Lessons.PlaneCurves.Basic

namespace Arche.Lessons.PlaneCurves.Hessian

open MvPolynomial Matrix Basic

variable {k : Type*} [Field k]

/-- The matrix of the second partial derivatives. -/
noncomputable def hessMat (F : MvPolynomial (Fin 3) k) :
    Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) k) :=
  Matrix.of fun i j => pderiv i (pderiv j F)

/-- The determinant `H` of the matrix of the second partial derivatives. -/
noncomputable def hess (F : MvPolynomial (Fin 3) k) : MvPolynomial (Fin 3) k := (hessMat F).det

/-- The quadratic expression `E` in the first and second derivatives. -/
noncomputable def flat (F : MvPolynomial (Fin 3) k) : MvPolynomial (Fin 3) k :=
  pderiv 0 (pderiv 0 F) * pderiv 1 F ^ 2 - 2 * pderiv 0 (pderiv 1 F) * pderiv 0 F * pderiv 1 F
    + pderiv 1 (pderiv 1 F) * pderiv 0 F ^ 2

/-- Step 1. `z² H = 6 F (F_xx F_yy - F_xy²) - 4 E`. -/
lemma hessian_identity {F : MvPolynomial (Fin 3) k} (hF : F.IsHomogeneous 3) :
    X 2 ^ 2 * hess F = 6 * F * (pderiv 0 (pderiv 0 F) * pderiv 1 (pderiv 1 F)
      - pderiv 0 (pderiv 1 F) ^ 2) - 4 * flat F := by
  -- Euler's formula for the form and for its derivatives
  have e := hF.sum_X_mul_pderiv
  have e' (i : Fin 3) := (hF.pderiv (i := i)).sum_X_mul_pderiv
  have e0 := e' 0; have e1 := e' 1; have e2 := e' 2
  simp only [Fin.sum_univ_three, nsmul_eq_mul] at e e0 e1 e2
  norm_num at e e0 e1 e2
  rw [pderiv_comm 1 0] at e0
  rw [pderiv_comm 2 0] at e0
  rw [pderiv_comm 2 1] at e1
  set a := pderiv 0 (pderiv 0 F)
  set b := pderiv 0 (pderiv 1 F)
  set c := pderiv 1 (pderiv 1 F)
  set p := pderiv 0 (pderiv 2 F)
  set q := pderiv 1 (pderiv 2 F)
  set r := pderiv 2 (pderiv 2 F)
  set x : MvPolynomial (Fin 3) k := X 0
  set y : MvPolynomial (Fin 3) k := X 1
  set z : MvPolynomial (Fin 3) k := X 2
  set u := pderiv 0 F
  set v := pderiv 1 F
  set w := pderiv 2 F
  -- the third row, then the third column
  have row : z * (!![a, b, p; b, c, q; p, q, r]).det
      = (!![a, b, p; b, c, q; 2 * u, 2 * v, 2 * w]).det := by
    rw [← e0, ← e1, ← e2]
    simp only [det_fin_three, of_apply, cons_val', cons_val]
    ring
  have col : z * (!![a, b, p; b, c, q; 2 * u, 2 * v, 2 * w]).det
      = (!![a, b, 2 * u; b, c, 2 * v; 2 * u, 2 * v, 6 * F]).det := by
    have : 6 * F = 2 * (x * u + y * v + z * w) := by rw [e]; ring
    rw [this]
    simp only [det_fin_three, of_apply, cons_val', cons_val]
    linear_combination (b * (2 * v) - c * (2 * u)) * e0 - (a * (2 * v) - b * (2 * u)) * e1
  have hm : hessMat F = !![a, b, p; b, c, q; p, q, r] := by
    ext1 i j
    fin_cases i <;> fin_cases j <;> simp [hessMat, a, b, c, p, q, r] <;>
      exact pderiv_comm _ _ _
  rw [hess, hm, sq, mul_assoc, row, col, flat]
  simp only [det_fin_three, of_apply, cons_val', cons_val]
  ring

lemma hess_homogeneous {F : MvPolynomial (Fin 3) k} (hF : F.IsHomogeneous 3) :
    (hess F).IsHomogeneous 3 := by
  rw [hess, det_apply]
  refine IsHomogeneous.sum _ _ _ fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  have h : (∏ i, hessMat F (σ i) i).IsHomogeneous (∑ _i : Fin 3, 1) :=
    IsHomogeneous.prod _ _ _ fun i _ => (hF.pderiv.pderiv : (pderiv (σ i) (pderiv i F)).IsHomogeneous 1)
  have hs : (((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin 3) k)).IsHomogeneous 0 := by
    have := isHomogeneous_C (Fin 3) ((Equiv.Perm.sign σ : ℤ) : k)
    simpa using this
  simpa using hs.mul h

/-! ### Linear changes of coordinates -/

lemma pderiv_subst (A : Matrix (Fin 3) (Fin 3) k) (F : MvPolynomial (Fin 3) k) (j : Fin 3) :
    pderiv j (subst A F) = ∑ i, C (A i j) * subst A (pderiv i F) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [subst, MvPolynomial.algebraMap_eq]
  | add p q hp hq => simp only [map_add, hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p l hp =>
    have hl : pderiv j (subst A (X l)) = C (A l j) := by
      simp [subst, pderiv_X, Pi.single_apply]
    rw [map_mul, Derivation.leibniz, hp, hl]
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, pderiv_X, Pi.single_apply,
      mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    · simp [apply_ite, mul_comm]
    · exact Finset.sum_congr rfl fun i _ => by ring

/-- A linear change of coordinates multiplies `H` by the square of its determinant. -/
lemma hess_subst (A : Matrix (Fin 3) (Fin 3) k) (F : MvPolynomial (Fin 3) k) :
    hess (subst A F) = C (A.det ^ 2) * subst A (hess F) := by
  have hm : hessMat (subst A F) = (A.map C)ᵀ * (subst A).mapMatrix (hessMat F) * A.map C := by
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.mul_apply, transpose_apply, map_apply, AlgHom.mapMatrix_apply]
    simp only [hessMat, of_apply, pderiv_subst, map_sum, Derivation.leibniz, pderiv_C, smul_eq_mul,
      mul_zero, add_zero, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  have hC : (A.map (C : k →+* MvPolynomial (Fin 3) k)).det = C A.det :=
    (RingHom.map_det C A).symm
  rw [hess, hm, det_mul, det_mul, det_transpose, hC, ← AlgHom.map_det, hess, C_pow]
  ring

end Arche.Lessons.PlaneCurves.Hessian
