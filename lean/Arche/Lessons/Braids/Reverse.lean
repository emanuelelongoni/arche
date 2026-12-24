import Arche.Lessons.Braids.Burau
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-! # Braids read backwards

The map `β ↦ β^r` that reads a word from right to left, and the second step of
`grp.braids.link-polynomial.proof`: `P_{β^r} = P_β`. The certificates of
`grp.braids.link-polynomial` and `grp.braids.polynomial-symmetry` use it. -/

namespace Arche.Lessons.Braids.Reverse
open LaurentPolynomial Matrix Burau

variable {n m : ℕ}

/-- Reading backwards, as a homomorphism to the opposite group: Artin's relations read from right to
left are Artin's relations. -/
def revHom (n : ℕ) : Braid n →* (Braid n)ᵐᵒᵖ :=
  lift (fun i => MulOpposite.op (σ i))
    (fun i j h => by rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, σ_far i j h])
    (fun i j h => by
      simp only [← MulOpposite.op_mul, ← mul_assoc]; rw [σ_near i j h])

/-- The braid `β^r`. -/
def rev (b : Braid n) : Braid n := (revHom n b).unop

@[simp] lemma rev_σ (i : Fin (n - 1)) : rev (σ i) = σ i := by simp [rev, revHom]
@[simp] lemma rev_one : rev (1 : Braid n) = 1 := by simp [rev]
@[simp] lemma rev_mul (a b : Braid n) : rev (a * b) = rev b * rev a := by simp [rev]
@[simp] lemma rev_inv (a : Braid n) : rev a⁻¹ = (rev a)⁻¹ := by simp [rev]

lemma rev_rev (b : Braid n) : rev (rev b) = b := by
  induction b using braid_induction with
  | one => simp
  | gen i => simp
  | inv i => simp
  | mul a b ha hb => rw [rev_mul, rev_mul, ha, hb]

/-- For a word `l`, the braid `β^r` is given by the word in the opposite order. -/
lemma rev_ofWord (l : List (Fin (n - 1) × Bool)) :
    rev (Action.ofWord l) = Action.ofWord l.reverse := by
  induction l with
  | nil => simp [Action.ofWord]
  | cons x l ih =>
    have e1 : Action.ofWord (x :: l) = (if x.2 then σ x.1 else (σ x.1)⁻¹) * Action.ofWord l := by
      simp [Action.ofWord]
    have e2 : Action.ofWord (x :: l).reverse =
        Action.ofWord l.reverse * (if x.2 then σ x.1 else (σ x.1)⁻¹) := by
      simp [Action.ofWord]
    rw [e1, e2, rev_mul, ih]
    split_ifs <;> simp

/-! ### The reduced matrix and its characteristic polynomial -/

section Reduced
variable {R : Type*} [CommRing R]

/-- The matrix on `R^{m+1} / R𝟏` in the coordinates of `Burau.diffs`, for a matrix that fixes `𝟏`. -/
def red (M : Matrix (Fin (m + 1)) (Fin (m + 1)) R) : Matrix (Fin m) (Fin m) R :=
  of fun j k => M j.succ k.succ - M 0 k.succ

lemma red_apply (M : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (j k : Fin m) :
    red M j k = M j.succ k.succ - M 0 k.succ := rfl

/-- If the column `𝟏` is an eigenvector with the value `c`, the determinant is `c` times the one of
the reduced matrix. -/
lemma det_red (M : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (c : R) (h : M *ᵥ 1 = c • 1) :
    M.det = c * (red M).det := by
  have h1 : (M.updateCol 0 fun _ => c).det = M.det := by
    have := det_updateCol_sum M 0 (fun _ => (1 : R))
    rw [one_smul] at this
    rw [← this]
    congr 2
    funext a
    have := congrFun h a
    simp [mulVec, dotProduct] at this
    simp [this]
  let A : Matrix (Fin (m + 1)) (Fin (m + 1)) R := of fun a b =>
    (M.updateCol 0 fun _ => c) a b - (if a = 0 then 0 else 1) * (M.updateCol 0 fun _ => c) 0 b
  have h2 : (M.updateCol 0 fun _ => c).det = A.det :=
    det_eq_of_forall_row_eq_smul_add_const (fun a => if a = 0 then 0 else 1) 0 (by simp)
      (fun a b => by simp [A])
  rw [← h1, h2, det_succ_column_zero, Fin.sum_univ_succ, Finset.sum_eq_zero, add_zero]
  · have e : A.submatrix (Fin.succAbove 0) Fin.succ = red M := by
      ext1 a b; simp [A, red_apply, Fin.succ_ne_zero]
    rw [e]; simp [A]
  · intro k _; simp [A, Fin.succ_ne_zero]

lemma red_mul (A M : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (h : A *ᵥ 1 = 1) :
    red (A * M) = red A * red M := by
  ext1 j k
  have r : ∀ a, A a 0 = 1 - ∑ l : Fin m, A a l.succ := fun a => by
    have := congrFun h a
    simp [mulVec, dotProduct, Fin.sum_univ_succ] at this
    linear_combination this
  simp only [red_apply, Matrix.mul_apply, Fin.sum_univ_succ, r]
  simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  ring

lemma red_one : red (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R) = 1 := by
  ext1 j k
  simp [red_apply, Matrix.one_apply, (Fin.succ_ne_zero k).symm]

lemma red_sub (A M : Matrix (Fin (m + 1)) (Fin (m + 1)) R) : red (A - M) = red A - red M := by
  ext1 j k; simp [red_apply]; ring

/-- `det(X - M) = (X - 1) det(X - M̄)`. -/
lemma charpoly_red (M : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (h : M *ᵥ 1 = 1) :
    M.charpoly = (Polynomial.X - 1) * (red M).charpoly := by
  rw [charpoly, det_red _ (Polynomial.X - 1)]
  · congr 1
    rw [charpoly]
    congr 1
    ext1 j k
    simp only [red_apply, charmatrix_apply, map_sub, diagonal_apply, Fin.succ_inj,
      (Fin.succ_ne_zero k).symm, ↓reduceIte]
    ring
  · funext a
    have := congrArg (Polynomial.C (R := R)) (congrFun h a)
    simp only [mulVec, dotProduct, Pi.one_apply, mul_one, map_sum, map_one] at this
    simp [mulVec, dotProduct, charmatrix_apply, Finset.sum_sub_distrib, diagonal_apply, this]

/-- The factor `X - 1` can be cancelled. -/
lemma det_of_charpoly {A M : Matrix (Fin (m + 1)) (Fin (m + 1)) R} (hA : A *ᵥ 1 = 1)
    (hM : M *ᵥ 1 = 1) (h : A.charpoly = M.charpoly) : (1 - red A).det = (1 - red M).det := by
  rw [charpoly_red A hA, charpoly_red M hM] at h
  have h := (Polynomial.monic_X_sub_C (1 : R)).isRegular.left (by simpa using h)
  have := congrArg (Polynomial.eval 1) h
  simpa [eval_charpoly] using this

end Reduced

/-- `det(1 - B̄(β)) = (1 + t + ⋯ + t^{n-1}) P_β` with the reduced matrix. -/
lemma red_P (b : Braid (m + 1)) :
    (1 - red (B (m + 1) b : Mat (m + 1))).det = geom (m + 1) * P b := by
  rw [← P_spec, det_bar, ← red_one, ← red_sub]
  rfl

/-! ### The second step of the proof of `grp.braids.link-polynomial` -/

/-- The diagonal matrix with the entries `1, t, …, t^{n-1}`. -/
noncomputable def dg (n : ℕ) : (Mat n)ˣ where
  val := diagonal fun a => T (a : ℤ)
  inv := diagonal fun a => T (-(a : ℤ))
  val_inv := by
    rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext a
    rw [← T_add, add_neg_cancel, T_zero]
  inv_val := by
    rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext a
    rw [← T_add, neg_add_cancel, T_zero]

lemma mat_apply (i : Fin (n - 1)) (a b : Fin n) : mat i a b =
    if a = lo i then (if b = hi i then 1 else 0)
    else if a = hi i then (if b = lo i then t else 0) + (if b = hi i then 1 - t else 0)
    else if b = a then 1 else 0 := by
  rw [mat]; split_ifs <;> simp_all

lemma matInv_apply (i : Fin (n - 1)) (a b : Fin n) : matInv i a b =
    if a = lo i then (if b = lo i then 1 - T (-1) else 0) + (if b = hi i then T (-1) else 0)
    else if a = hi i then (if b = lo i then 1 else 0)
    else if b = a then 1 else 0 := by
  rw [matInv]; split_ifs <;> simp_all

/-- `T B(σ_i)ᵀ T⁻¹ = B(σ_i)`. -/
lemma mat_transpose (i : Fin (n - 1)) :
    (dg n : Mat n) * (mat i)ᵀ * ((dg n)⁻¹ : (Mat n)ˣ) = mat i := by
  ext1 a b
  have h := lo_ne_hi i
  have e2 : (T ((hi i : Fin n) : ℤ) : Λ) * T (-((hi i : Fin n) : ℤ)) = 1 := by
    rw [← T_add]; simp
  have e3 : (T ((lo i : Fin n) : ℤ) : Λ) * T 1 * T (-((hi i : Fin n) : ℤ)) = 1 := by
    rw [← T_add, ← T_add]; simp
  have e4 : (T ((hi i : Fin n) : ℤ) : Λ) * T (-((lo i : Fin n) : ℤ)) = T 1 := by
    rw [← T_add]; simp
  have e5 : ∀ a : Fin n, (T (a : ℤ) : Λ) * T (-(a : ℤ)) = 1 := fun a => by rw [← T_add]; simp
  change ((diagonal fun a : Fin n => (T (a : ℤ) : Λ)) * (mat i)ᵀ *
    diagonal fun a : Fin n => (T (-(a : ℤ)) : Λ)) a b = _
  rw [mul_diagonal, diagonal_mul, transpose_apply, mat_apply, mat_apply]
  by_cases a1 : a = lo i
  · subst a1
    by_cases b1 : b = lo i
    · subst b1; simp only [h, ↓reduceIte, mul_zero, zero_mul]
    by_cases b2 : b = hi i
    · subst b2; simp only [h, h.symm, ↓reduceIte, add_zero]; exact e3
    simp only [b1, b2, Ne.symm b1, ↓reduceIte, mul_zero, zero_mul]
  by_cases a2 : a = hi i
  · subst a2
    by_cases b1 : b = lo i
    · subst b1; simp only [h, h.symm, ↓reduceIte, add_zero, mul_one]; exact e4
    by_cases b2 : b = hi i
    · subst b2; simp only [h.symm, ↓reduceIte, zero_add]; linear_combination (1 - T 1) * e2
    simp only [b1, b2, Ne.symm b2, h.symm, ↓reduceIte, mul_zero, zero_mul, add_zero]
  by_cases b1 : b = lo i
  · subst b1; simp only [a1, a2, Ne.symm a1, ↓reduceIte, mul_zero, zero_mul]
  by_cases b2 : b = hi i
  · subst b2; simp only [a1, a2, Ne.symm a2, h.symm, ↓reduceIte, mul_zero, zero_mul, add_zero]
  by_cases c : a = b
  · subst c; simp only [a1, a2, ↓reduceIte, mul_one]; exact e5 a
  · simp only [a1, a2, b1, b2, c, Ne.symm c, ↓reduceIte, mul_zero, zero_mul]

/-- `T B(β)ᵀ T⁻¹ = B(β^r)`. -/
lemma B_rev (b : Braid n) :
    (dg n : Mat n) * (B n b : Mat n)ᵀ * ((dg n)⁻¹ : (Mat n)ˣ) = B n (rev b) := by
  have cancel : ∀ A M : Mat n, (dg n : Mat n) * A * ((dg n)⁻¹ : (Mat n)ˣ) *
      ((dg n : Mat n) * M * ((dg n)⁻¹ : (Mat n)ˣ)) =
        (dg n : Mat n) * (A * M) * ((dg n)⁻¹ : (Mat n)ˣ) := fun A M => by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (((dg n)⁻¹ : (Mat n)ˣ) : Mat n) (dg n : Mat n), Units.inv_mul,
      Matrix.one_mul]
  induction b using braid_induction with
  | one => simp
  | gen i => rw [rev_σ, B_σ, mat_transpose]
  | inv i =>
    rw [rev_inv, rev_σ, B_σ_inv]
    refine left_inv_eq_right_inv (a := mat i) ?_ (mat_mul_inv i)
    conv_lhs => rw [← mat_transpose i]
    rw [mat_transpose, ← mat_transpose i, cancel, ← transpose_mul, mat_mul_inv]
    simp
  | mul a b ha hb => rw [rev_mul, B_mul, B_mul, transpose_mul, ← cancel, ha, hb]

/-- `grp.braids.link-polynomial.proof`, step 2: a braid read backwards has the same polynomial. -/
theorem P_rev (b : Braid (m + 1)) : P (rev b) = P b := by
  apply mul_left_cancel₀ (geom_ne_zero (m := m))
  rw [← red_P, ← red_P]
  refine det_of_charpoly (B_one _) (B_one _) ?_
  rw [← B_rev, coe_units_inv, charpoly_units_conj, charpoly_transpose]

end Arche.Lessons.Braids.Reverse
