import Arche.Lessons.Next.LinCanonical.SameRanks
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Tactic

/-! Two integer matrices that are similar over the rational numbers and not over the integers. -/

set_option autoImplicit false

namespace Arche.Lessons.Next.LinCanonical.Integers
open Matrix Polynomial

/-- The two matrices of the text. -/
def A : Matrix (Fin 2) (Fin 2) ℤ := !![0, -5; 1, 0]
def B : Matrix (Fin 2) (Fin 2) ℤ := !![-1, -3; 2, 1]

/-- The matrix with the columns `v` and `w`. -/
def cols {R : Type*} (v w : Fin 2 → R) : Matrix (Fin 2) (Fin 2) R := !![v 0, w 0; v 1, w 1]

/-- The determinant of the matrix with the columns `v` and `Mv`. -/
def area (M : Matrix (Fin 2) (Fin 2) ℤ) (v : Fin 2 → ℤ) : ℤ := (cols v (M *ᵥ v)).det

/-- The rational matrix with the columns `e₁` and `Be₁`. -/
def P : Matrix (Fin 2) (Fin 2) ℚ := cols ![1, 0] (B.map (Int.cast : ℤ → ℚ) *ᵥ ![1, 0])

lemma P_eq : P = !![1, -1; 0, 2] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [P, cols, B, mulVec, dotProduct]

lemma P_det : P.det = 2 := by rw [P_eq, det_fin_two_of]; norm_num

lemma P_inv : P⁻¹ = !![1, 1 / 2; 0, 1 / 2] := by
  apply inv_eq_right_inv
  rw [P_eq]
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]

lemma charpolys : A.charpoly = X ^ 2 + 5 ∧ B.charpoly = X ^ 2 + 5 := by
  constructor <;> rw [charpoly_fin_two] <;> simp [A, B, trace_fin_two, det_fin_two]

lemma squares : A ^ 2 = -5 • (1 : Matrix (Fin 2) (Fin 2) ℤ) ∧ B ^ 2 = -5 • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
  constructor <;> decide

/-- In the basis `e₁, Be₁` the matrix `B` becomes `A`. -/
lemma rational : A.map (Int.cast : ℤ → ℚ) = P⁻¹ * B.map (Int.cast : ℤ → ℚ) * P := by
  have hA : A.map (Int.cast : ℤ → ℚ) = !![0, -5; 1, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hB : B.map (Int.cast : ℤ → ℚ) = !![-1, -3; 2, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B]
  rw [P_inv, P_eq, hA, hB]
  norm_num [Matrix.mul_fin_two]

lemma area_A (x y : ℤ) : area A ![x, y] = x ^ 2 + 5 * y ^ 2 := by
  simp [area, cols, A, mulVec, dotProduct, det_fin_two]; ring

lemma area_B (x y : ℤ) : area B ![x, y] = 2 * x ^ 2 + 2 * x * y + 3 * y ^ 2 := by
  simp [area, cols, B, mulVec, dotProduct, det_fin_two]; ring

lemma cols_mul (Q : Matrix (Fin 2) (Fin 2) ℤ) (v w : Fin 2 → ℤ) :
    cols (Q *ᵥ v) (Q *ᵥ w) = Q * cols v w := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [cols, mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two]

/-- The areas of `B` at `Qv` are the areas of `A` at `v`, multiplied by `det Q`. -/
lemma area_change {Q : Matrix (Fin 2) (Fin 2) ℤ} (h : Q * A = B * Q) (v : Fin 2 → ℤ) :
    area B (Q *ᵥ v) = Q.det * area A v := by
  rw [area, area, mulVec_mulVec, ← h, ← mulVec_mulVec, cols_mul, det_mul]

/-- The areas of `B` are never `1` or `-1`. -/
lemma area_B_ne (v : Fin 2 → ℤ) : area B v ≠ 1 ∧ area B v ≠ -1 := by
  have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  have twice : 2 * area B v = (2 * v 0 + v 1) ^ 2 + 5 * v 1 ^ 2 := by
    rw [hv, area_B]; simp; ring
  have key (h : area B v = 1) : False := by
    rw [h] at twice
    have y0 : v 1 = 0 := by
      by_contra y
      have : 0 < v 1 ^ 2 := by positivity
      nlinarith [sq_nonneg (2 * v 0 + v 1)]
    rw [y0] at twice
    have : 4 * v 0 ^ 2 = 2 := by linarith
    omega
  exact ⟨key, fun h => by nlinarith [sq_nonneg (2 * v 0 + v 1), sq_nonneg (v 1)]⟩

lemma not_integral (Q R : Matrix (Fin 2) (Fin 2) ℤ) (hQ : Q * R = 1) : Q * A ≠ B * Q := by
  intro h
  have unit : Q.det = 1 ∨ Q.det = -1 := by
    apply Int.isUnit_iff.mp
    exact IsUnit.of_mul_eq_one R.det (by rw [← det_mul, hQ, det_one])
  have e := area_change h ![1, 0]
  rw [area_A] at e
  have bad := area_B_ne (Q *ᵥ ![1, 0])
  rcases unit with u | u
  · exact bad.1 (by rw [e, u]; norm_num)
  · exact bad.2 (by rw [e, u]; norm_num)

lemma irreducible : Irreducible (X ^ 2 + 5 : ℚ[X]) := by
  have deg : (X ^ 2 + 5 : ℚ[X]).natDegree = 2 := by
    rw [show (5 : ℚ[X]) = C 5 from rfl]; compute_degree!
  refine (Polynomial.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)).mpr ?_
  apply Multiset.eq_zero_of_forall_notMem
  intro x hx
  have := (mem_roots'.mp hx).2
  simp at this
  nlinarith [sq_nonneg x]

/-- The refuted claim, for matrices of all sizes. An element of `GL (Fin n) ℤ` is an integer matrix
whose inverse also has integer entries. -/
def Claim : Prop := ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℤ),
    (∃ P : GL (Fin n) ℚ, B.map (Int.cast : ℤ → ℚ) = P⁻¹.val * A.map (Int.cast : ℤ → ℚ) * P.val) →
    ∃ P : GL (Fin n) ℤ, B = P⁻¹.val * A * P.val

lemma similar_rational : ∃ Q : GL (Fin 2) ℚ,
    A.map (Int.cast : ℤ → ℚ) = Q⁻¹.val * B.map (Int.cast : ℤ → ℚ) * Q.val :=
  ⟨GeneralLinearGroup.mkOfDetNeZero P (by rw [P_det]; norm_num), by
    rw [coe_units_inv]; exact rational⟩

lemma not_similar_integral : ¬ ∃ Q : GL (Fin 2) ℤ, A = Q⁻¹.val * B * Q.val := by
  rintro ⟨Q, hQ⟩
  apply not_integral Q.val Q⁻¹.val (by rw [← Units.val_mul, mul_inv_cancel, Units.val_one])
  rw [hQ, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one,
    Matrix.one_mul]

/-- The assertions of the witness about `A` and `B`, in the order of the text. -/
def Assertions : Prop :=
    (A.charpoly = X ^ 2 + 5 ∧ B.charpoly = X ^ 2 + 5) ∧
    (A ^ 2 = -5 • (1 : Matrix (Fin 2) (Fin 2) ℤ) ∧ B ^ 2 = -5 • (1 : Matrix (Fin 2) (Fin 2) ℤ)) ∧
    B *ᵥ ![1, 0] = ![-1, 2] ∧ LinearIndependent ℚ ![![(1 : ℚ), 0], ![-1, 2]] ∧
    B *ᵥ (B *ᵥ ![1, 0]) = -5 • ![1, 0] ∧
    (P.det = 2 ∧ P⁻¹ 0 1 = 1 / 2 ∧
      A.map (Int.cast : ℤ → ℚ) = P⁻¹ * B.map (Int.cast : ℤ → ℚ) * P) ∧
    (∀ x y : ℤ, area A ![x, y] = x ^ 2 + 5 * y ^ 2 ∧
      area B ![x, y] = 2 * x ^ 2 + 2 * x * y + 3 * y ^ 2 ∧
      2 * area B ![x, y] = (2 * x + y) ^ 2 + 5 * y ^ 2) ∧
    Irreducible (X ^ 2 + 5 : ℚ[X])

lemma assertions : Assertions := by
  refine ⟨charpolys, squares, by decide, ?_, by decide,
    ⟨P_det, by rw [P_inv]; rfl, rational⟩, fun x y => ⟨area_A x y, area_B x y, ?_⟩,
    irreducible⟩
  · have : LinearIndependent ℚ (!![(1 : ℚ), 0; -1, 2]).row :=
      linearIndependent_rows_of_det_ne_zero (by rw [det_fin_two_of]; norm_num)
    exact this
  · rw [area_B]; ring

/-- What is true: over the rational numbers the ranks of polynomials decide. -/
lemma ranks_decide (n : ℕ) (hn : 1 ≤ n) (A B : Matrix (Fin n) (Fin n) ℤ) :
    (∃ P : GL (Fin n) ℚ, B.map (Int.cast : ℤ → ℚ) = P⁻¹.val * A.map (Int.cast : ℤ → ℚ) * P.val) ↔
      ∀ h : ℚ[X], (aeval (A.map (Int.cast : ℤ → ℚ)) h).rank =
        (aeval (B.map (Int.cast : ℤ → ℚ)) h).rank :=
  (SameRanks.sameRanks hn _ _).out 1 2

/-- lin.canonical.false-integers.witness: the assertions of the text about `A` and `B`, the
similarity over the rational numbers, none over the integers, and so the claim is false;
last, over the rational numbers the ranks of polynomials decide. -/
theorem witness :
    Assertions ∧
    (∃ Q : GL (Fin 2) ℚ, A.map (Int.cast : ℤ → ℚ) =
      Q⁻¹.val * B.map (Int.cast : ℤ → ℚ) * Q.val) ∧
    (¬ ∃ Q : GL (Fin 2) ℤ, A = Q⁻¹.val * B * Q.val) ∧ ¬ Claim ∧
    ∀ (n : ℕ), 1 ≤ n → ∀ A B : Matrix (Fin n) (Fin n) ℤ,
      (∃ P : GL (Fin n) ℚ, B.map (Int.cast : ℤ → ℚ) =
        P⁻¹.val * A.map (Int.cast : ℤ → ℚ) * P.val) ↔
      ∀ h : ℚ[X], (aeval (A.map (Int.cast : ℤ → ℚ)) h).rank =
        (aeval (B.map (Int.cast : ℤ → ℚ)) h).rank :=
  ⟨assertions, similar_rational, not_similar_integral,
    fun claim => not_similar_integral (claim 2 B A similar_rational),
    ranks_decide⟩

end Arche.Lessons.Next.LinCanonical.Integers
