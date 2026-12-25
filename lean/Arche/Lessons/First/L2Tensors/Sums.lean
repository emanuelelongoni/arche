import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! Sums and products of eigenvalues, on Mathlib's tensor product. -/

namespace Arche.Lessons.First.L2Tensors.Sums
open Module TensorProduct
open Matrix hiding map

noncomputable section

section general
variable {K U V : Type*} [Field K] [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]

/-- A square matrix as an operator on the columns. -/
abbrev op {n : Type*} [Fintype n] (A : Matrix n n K) : End K (n → K) := A.mulVecLin

lemma op_eq {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n K) :
    op A = toLin (Pi.basisFun K n) (Pi.basisFun K n) A := by
  rw [toLin_eq_toLin']; rfl

/-- The operator `f ⊗ 1 + 1 ⊗ g`. -/
def sumOp (f : End K U) (g : End K V) : End K (U ⊗[K] V) :=
  map f LinearMap.id + map LinearMap.id g

/-- A step that the prose leaves out: the product of two nonzero vectors is not `0`. -/
lemma product_ne_zero {x : U} {y : V} (hx : x ≠ 0) (hy : y ≠ 0) : x ⊗ₜ[K] y ≠ 0 := by
  intro h
  obtain ⟨φ, hφ⟩ := not_forall.mp (mt (forall_dual_apply_eq_zero_iff K x).mp hx)
  obtain ⟨ψ, hψ⟩ := not_forall.mp (mt (forall_dual_apply_eq_zero_iff K y).mp hy)
  have := congrArg (LinearMap.mul' K K ∘ₗ map φ ψ) h
  simp [hφ, hψ] at this

/-- `(f ⊗ 1 + 1 ⊗ g)(x ⊗ y) = fx ⊗ y + x ⊗ gy = (α + β) x ⊗ y`. -/
lemma sum_vector {f : End K U} {g : End K V} {α β : K} {x : U} {y : V}
    (hx : f.HasEigenvector α x) (hy : g.HasEigenvector β y) :
    (sumOp f g).HasEigenvector (α + β) (x ⊗ₜ y) := by
  refine End.hasEigenvector_iff.mpr ⟨End.mem_eigenspace_iff.mpr ?_, product_ne_zero hx.2 hy.2⟩
  simp [sumOp, hx.apply_eq_smul, hy.apply_eq_smul, add_smul, smul_tmul']

/-- `(f ⊗ g)(x ⊗ y) = αβ x ⊗ y`. -/
lemma product_vector {f : End K U} {g : End K V} {α β : K} {x : U} {y : V}
    (hx : f.HasEigenvector α x) (hy : g.HasEigenvector β y) :
    End.HasEigenvector (map f g : End K (U ⊗[K] V)) (α * β) (x ⊗ₜ y) := by
  refine End.hasEigenvector_iff.mpr ⟨End.mem_eigenspace_iff.mpr ?_, product_ne_zero hx.2 hy.2⟩
  rw [map_tmul, hx.apply_eq_smul, hy.apply_eq_smul, smul_tmul_smul]

/-- An operator and its matrix have the same eigenvalues. -/
lemma of_matrix {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι K U) (T : End K U) {c : K}
    (h : T.HasEigenvalue c) : (op (LinearMap.toMatrix b b T)).HasEigenvalue c := by
  obtain ⟨x, hx⟩ := h.exists_hasEigenvector
  refine End.hasEigenvalue_of_hasEigenvector (x := b.equivFun x)
    (End.hasEigenvector_iff.mpr ⟨End.mem_eigenspace_iff.mpr ?_, by simpa using hx.2⟩)
  rw [mulVecLin_apply]
  have := LinearMap.toMatrix_mulVec_repr b b T x
  rw [hx.apply_eq_smul, map_smul] at this
  exact this

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- The matrix of `A ⊗ 1 + 1 ⊗ B` in the basis of products. -/
def sumMatrix {R : Type*} [CommRing R] (A : Matrix m m R) (B : Matrix n n R) :
    Matrix (m × n) (m × n) R := kronecker A 1 + kronecker 1 B

lemma matrix_product (A : Matrix m m K) (B : Matrix n n K) :
    LinearMap.toMatrix ((Pi.basisFun K m).tensorProduct (Pi.basisFun K n))
      ((Pi.basisFun K m).tensorProduct (Pi.basisFun K n)) (map (op A) (op B)) =
      kronecker A B := by
  rw [TensorProduct.toMatrix_map, op_eq, op_eq, LinearMap.toMatrix_toLin,
    LinearMap.toMatrix_toLin]
  rfl

lemma matrix_sum (A : Matrix m m K) (B : Matrix n n K) :
    LinearMap.toMatrix ((Pi.basisFun K m).tensorProduct (Pi.basisFun K n))
      ((Pi.basisFun K m).tensorProduct (Pi.basisFun K n)) (sumOp (op A) (op B)) =
      sumMatrix A B := by
  rw [sumOp, map_add, ← show op (1 : Matrix n n K) = LinearMap.id from mulVecLin_one,
    ← show op (1 : Matrix m m K) = LinearMap.id from mulVecLin_one,
    matrix_product, matrix_product, sumMatrix]

lemma eigenvalue_sum {A : Matrix m m K} {B : Matrix n n K} {α β : K}
    (hA : (op A).HasEigenvalue α) (hB : (op B).HasEigenvalue β) :
    (sumOp (op A) (op B)).HasEigenvalue (α + β) ∧
      (op (sumMatrix A B)).HasEigenvalue (α + β) := by
  obtain ⟨x, hx⟩ := hA.exists_hasEigenvector
  obtain ⟨y, hy⟩ := hB.exists_hasEigenvector
  have h := End.hasEigenvalue_of_hasEigenvector (sum_vector hx hy)
  exact ⟨h, matrix_sum A B ▸ of_matrix _ _ h⟩

lemma eigenvalue_product {A : Matrix m m K} {B : Matrix n n K} {α β : K}
    (hA : (op A).HasEigenvalue α) (hB : (op B).HasEigenvalue β) :
    End.HasEigenvalue (map (op A) (op B) : End K ((m → K) ⊗[K] (n → K))) (α * β) ∧
      (op (kronecker A B)).HasEigenvalue (α * β) := by
  obtain ⟨x, hx⟩ := hA.exists_hasEigenvector
  obtain ⟨y, hy⟩ := hB.exists_hasEigenvector
  have h := End.hasEigenvalue_of_hasEigenvector (product_vector hx hy)
  exact ⟨h, matrix_product A B ▸ of_matrix _ _ h⟩

end general

section rational
open Polynomial
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- A matrix with rational entries, read over the complex numbers. -/
abbrev cplx (A : Matrix m m ℚ) : Matrix m m ℂ := A.map (algebraMap ℚ ℂ)

omit [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] in
lemma cplx_product (A : Matrix m m ℚ) (B : Matrix n n ℚ) :
    kronecker (cplx A) (cplx B) = cplx (kronecker A B) := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp [kronecker, kroneckerMap_apply]

omit [Fintype m] [Fintype n] in
lemma cplx_sum (A : Matrix m m ℚ) (B : Matrix n n ℚ) :
    sumMatrix (cplx A) (cplx B) = cplx (sumMatrix A B) := by
  ext ⟨i, j⟩ ⟨k, l⟩
  by_cases h : i = k <;> by_cases h' : j = l <;>
    simp [sumMatrix, kronecker, kroneckerMap_apply, h, h']

/-- `c` is a root of a polynomial with rational coefficients that is not `0`. -/
def IsRoot (c : ℂ) : Prop := ∃ p : ℚ[X], p ≠ 0 ∧ aeval c p = 0

/-- An eigenvalue of a rational matrix is a root of its characteristic polynomial. -/
lemma root_of_eigenvalue (A : Matrix m m ℚ) {c : ℂ} (h : (op (cplx A)).HasEigenvalue c) :
    IsRoot c := by
  refine ⟨A.charpoly, A.charpoly_monic.ne_zero, ?_⟩
  have r := (End.hasEigenvalue_iff_isRoot_charpoly _ _).mp h
  rw [← LinearMap.charpoly_toMatrix _ (Pi.basisFun ℂ m), op_eq,
    LinearMap.toMatrix_toLin, charpoly_map, IsRoot.def, eval_map_algebraMap] at r
  exact r

/-- The matrix with ones above the diagonal and `-p_0, …, -p_{n-1}` in the last row. -/
def rows (p : ℚ[X]) : Matrix (Fin p.natDegree) (Fin p.natDegree) ℚ := fun i j =>
  if (i : ℕ) + 1 < p.natDegree then (if (j : ℕ) = i + 1 then 1 else 0) else -p.coeff j

/-- Every root `c` is an eigenvalue of a rational matrix, with the eigenvector
`(1, c, c², …)`. The prose uses this without saying it. -/
lemma eigenvalue_of_root {c : ℂ} (h : IsRoot c) :
    ∃ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℚ), (op (cplx A)).HasEigenvalue c := by
  obtain ⟨q, q0, hq⟩ := h
  let p := q * C q.leadingCoeff⁻¹
  have mon : p.Monic := monic_mul_leadingCoeff_inv q0
  have hp : aeval c p = 0 := by simp [p, hq]
  have pos : 0 < p.natDegree := by
    by_contra no
    have one : p = 1 := mon.natDegree_eq_zero.mp (by omega)
    rw [one, map_one] at hp
    exact one_ne_zero hp
  refine ⟨p.natDegree, rows p, End.hasEigenvalue_of_hasEigenvector (x := fun i => c ^ (i : ℕ))
    (End.hasEigenvector_iff.mpr ⟨End.mem_eigenspace_iff.mpr ?_, fun z => ?_⟩)⟩
  · funext i
    rw [mulVecLin_apply, Pi.smul_apply, smul_eq_mul, ← pow_succ']
    simp only [mulVec, dotProduct, map_apply]
    by_cases hi : (i : ℕ) + 1 < p.natDegree
    · rw [Finset.sum_eq_single ⟨i + 1, hi⟩]
      · simp [rows, hi]
      · intro j _ ne
        have : (j : ℕ) ≠ i + 1 := fun e => ne (Fin.ext e)
        simp [rows, hi, this]
      · simp
    · have top : (i : ℕ) + 1 = p.natDegree := by omega
      rw [aeval_eq_sum_range, Finset.sum_range_succ, mon.coeff_natDegree, one_smul,
        Finset.sum_range] at hp
      rw [top, ← sub_eq_zero, ← neg_eq_zero, ← hp, neg_sub, sub_eq_add_neg, add_comm,
        ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [rows, hi, Algebra.smul_def]
  · have := congrFun z ⟨0, pos⟩
    simp at this

/-- Sums and products of roots of nonzero rational polynomials are such roots. -/
lemma roots {α β : ℂ} (hα : IsRoot α) (hβ : IsRoot β) : IsRoot (α + β) ∧ IsRoot (α * β) := by
  obtain ⟨m, A, hA⟩ := eigenvalue_of_root hα
  obtain ⟨n, B, hB⟩ := eigenvalue_of_root hβ
  exact ⟨root_of_eigenvalue _ (cplx_sum A B ▸ (eigenvalue_sum hA hB).2),
    root_of_eigenvalue _ (cplx_product A B ▸ (eigenvalue_product hA hB).2)⟩

end rational

/-! The two small matrices. -/

def A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 2; 1, 0]
def B : Matrix (Fin 2) (Fin 2) ℝ := !![0, 3; 1, 0]
def x : Fin 2 → ℝ := ![√2, 1]
def y : Fin 2 → ℝ := ![√3, 1]

/-- `M = A ⊗ 1 + 1 ⊗ B` on `ℝ² ⊗ ℝ²`. -/
def M : End ℝ ((Fin 2 → ℝ) ⊗[ℝ] (Fin 2 → ℝ)) := sumOp (op A) (op B)

/-- The operator `A ⊗ B`. -/
def AB : End ℝ ((Fin 2 → ℝ) ⊗[ℝ] (Fin 2 → ℝ)) := map (op A) (op B)

/-- The basis `e₁ ⊗ e₁, e₁ ⊗ e₂, e₂ ⊗ e₁, e₂ ⊗ e₂`. -/
def e : Basis (Fin 4) ℝ ((Fin 2 → ℝ) ⊗[ℝ] (Fin 2 → ℝ)) :=
  ((Pi.basisFun ℝ (Fin 2)).tensorProduct (Pi.basisFun ℝ (Fin 2))).reindex finProdFinEquiv

lemma e_values : e 0 = Pi.single 0 1 ⊗ₜ Pi.single 0 1 ∧ e 1 = Pi.single 0 1 ⊗ₜ Pi.single 1 1 ∧
    e 2 = Pi.single 1 1 ⊗ₜ Pi.single 0 1 ∧ e 3 = Pi.single 1 1 ⊗ₜ Pi.single 1 1 := by
  have h (i j : Fin 2) : e (finProdFinEquiv (i, j)) = Pi.single i 1 ⊗ₜ Pi.single j 1 := by
    simp [e, Basis.tensorProduct_apply]
  exact ⟨h 0 0, h 0 1, h 1 0, h 1 1⟩

lemma squareA : A * A = (2 : ℝ) • 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [A]

lemma squareB : B * B = (3 : ℝ) • 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [B]

lemma vectorA : (op A).HasEigenvector √2 x := by
  refine End.hasEigenvector_iff.mpr ⟨End.mem_eigenspace_iff.mpr ?_, fun z => ?_⟩
  · ext i; fin_cases i <;> simp [A, x, mulVec, dotProduct, Fin.sum_univ_two]
  · simpa [x] using congrFun z 1

lemma vectorB : (op B).HasEigenvector √3 y := by
  refine End.hasEigenvector_iff.mpr ⟨End.mem_eigenspace_iff.mpr ?_, fun z => ?_⟩
  · ext i; fin_cases i <;> simp [B, y, mulVec, dotProduct, Fin.sum_univ_two]
  · simpa [y] using congrFun z 1

lemma matrixM : LinearMap.toMatrix e e M = !![0, 3, 2, 0; 1, 0, 0, 2; 1, 0, 0, 3; 0, 1, 1, 0] := by
  have h : LinearMap.toMatrix e e M =
      (sumMatrix A B).submatrix finProdFinEquiv.symm finProdFinEquiv.symm := by
    rw [← matrix_sum]
    ext i j
    simp [e, M, LinearMap.toMatrix_apply]
  rw [h]
  have r (i j k l : Fin 2) : (sumMatrix A B).submatrix finProdFinEquiv.symm finProdFinEquiv.symm
      (finProdFinEquiv (i, j)) (finProdFinEquiv (k, l)) = A i k * (1 : Matrix _ _ ℝ) j l +
        (1 : Matrix _ _ ℝ) i k * B j l := by
    simp [sumMatrix, kronecker, kroneckerMap_apply]
  ext p q
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective p
  obtain ⟨⟨k, l⟩, rfl⟩ := finProdFinEquiv.surjective q
  rw [r]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [A, B, finProdFinEquiv]

/-- Both products of `A ⊗ 1` and `1 ⊗ B` are `A ⊗ B`. -/
lemma commute : (map (op A) LinearMap.id * map LinearMap.id (op B) : End ℝ _) = AB ∧
    (map LinearMap.id (op B) * map (op A) LinearMap.id : End ℝ _) = AB := by
  constructor <;> exact TensorProduct.ext' fun u v => by simp [AB]

lemma applyA (u : Fin 2 → ℝ) : A *ᵥ A *ᵥ u = (2 : ℝ) • u := by
  rw [mulVec_mulVec, squareA, smul_mulVec, one_mulVec]

lemma applyB (u : Fin 2 → ℝ) : B *ᵥ B *ᵥ u = (3 : ℝ) • u := by
  rw [mulVec_mulVec, squareB, smul_mulVec, one_mulVec]

lemma squareAB : AB ^ 2 = (6 : ℝ) • 1 := by
  rw [pow_two]
  refine TensorProduct.ext' fun u v => ?_
  simp only [AB, mul_apply_eq_comp, map_tmul, mulVecLin_apply, applyA, applyB, smul_tmul_smul,
    LinearMap.smul_apply, one_apply_eq_self]
  norm_num

/-- `M² = A² ⊗ 1 + 2 A ⊗ B + 1 ⊗ B² = 5 + 2 A ⊗ B`. -/
lemma squareM : M ^ 2 = (5 : ℝ) • 1 + (2 : ℝ) • AB := by
  have a : (map (op A) LinearMap.id * map (op A) LinearMap.id :
      End ℝ ((Fin 2 → ℝ) ⊗[ℝ] (Fin 2 → ℝ))) = (2 : ℝ) • 1 :=
    TensorProduct.ext' fun u v => by
      simp only [mul_apply_eq_comp, map_tmul, mulVecLin_apply, applyA, LinearMap.id_apply,
        LinearMap.smul_apply, one_apply_eq_self, smul_tmul']
  have b : (map LinearMap.id (op B) * map LinearMap.id (op B) :
      End ℝ ((Fin 2 → ℝ) ⊗[ℝ] (Fin 2 → ℝ))) = (3 : ℝ) • 1 :=
    TensorProduct.ext' fun u v => by
      simp only [mul_apply_eq_comp, map_tmul, mulVecLin_apply, applyB, LinearMap.id_apply,
        LinearMap.smul_apply, one_apply_eq_self, tmul_smul]
  have exp : M ^ 2 = map (op A) LinearMap.id * map (op A) LinearMap.id +
      map (op A) LinearMap.id * map LinearMap.id (op B) +
      (map LinearMap.id (op B) * map (op A) LinearMap.id +
      map LinearMap.id (op B) * map LinearMap.id (op B)) := by
    rw [pow_two, M, sumOp, add_mul, mul_add, mul_add]
  rw [exp, commute.1, commute.2, a, b]
  module

/-- `(M² - 5)² = 4 (A ⊗ B)² = 24`, in any ring with real multiples. -/
lemma quadratic_step {R : Type*} [Ring R] [Algebra ℝ R] {T S : R}
    (h : T ^ 2 = (5 : ℝ) • 1 + (2 : ℝ) • S) (hS : S ^ 2 = (6 : ℝ) • 1) :
    (T ^ 2 - (5 : ℝ) • 1) ^ 2 = (24 : ℝ) • 1 := by
  rw [h, add_sub_cancel_left, smul_pow, hS, smul_smul]
  norm_num

/-- `(M² - 5)² = 24` is the same as `M⁴ - 10 M² + 1 = 0`. -/
lemma quartic_step {R : Type*} [Ring R] [Algebra ℝ R] {T : R}
    (h : (T ^ 2 - (5 : ℝ) • 1) ^ 2 = (24 : ℝ) • 1) : T ^ 4 - (10 : ℝ) • T ^ 2 + 1 = 0 := by
  have exp : (T ^ 2 - (5 : ℝ) • 1) ^ 2 = T ^ 4 - (10 : ℝ) • T ^ 2 + (25 : ℝ) • 1 := by
    rw [pow_two, sub_mul, mul_sub, mul_sub, ← pow_add, smul_mul_smul_comm, mul_smul_comm,
      smul_mul_assoc]
    simp only [mul_one, one_mul]
    module
  rw [exp] at h
  have shift : T ^ 4 - (10 : ℝ) • T ^ 2 + 1 =
      T ^ 4 - (10 : ℝ) • T ^ 2 + (25 : ℝ) • 1 - (24 : ℝ) • 1 := by module
  rw [shift, h, sub_self]

lemma quadratic : (M ^ 2 - (5 : ℝ) • 1) ^ 2 = (24 : ℝ) • 1 :=
  quadratic_step (R := End ℝ ((Fin 2 → ℝ) ⊗[ℝ] (Fin 2 → ℝ))) (T := M) (S := AB) squareM squareAB

lemma quartic : M ^ 4 - (10 : ℝ) • M ^ 2 + 1 = 0 :=
  quartic_step (R := End ℝ ((Fin 2 → ℝ) ⊗[ℝ] (Fin 2 → ℝ))) (T := M) quadratic

lemma number_step {W : Type*} [AddCommGroup W] [Module ℝ W] {z : W} (hz : z ≠ 0) {a c : ℝ}
    (h : a • z - c • z + z = 0) : a - c + 1 = 0 := by
  have : (a - c + 1) • z = 0 := by rw [← h]; module
  exact (smul_eq_zero.mp this).resolve_right hz

/-- The equation for `M`, applied to `x ⊗ y`. -/
lemma root : (√2 + √3) ^ 4 - 10 * (√2 + √3) ^ 2 + 1 = 0 := by
  have v := sum_vector vectorA vectorB
  have h := DFunLike.congr_fun quartic (x ⊗ₜ[ℝ] y)
  have p (k : ℕ) : (M ^ k) (x ⊗ₜ[ℝ] y) = (√2 + √3) ^ k • x ⊗ₜ[ℝ] y := v.pow_apply k
  rw [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, p, p, one_apply_eq_self,
    LinearMap.zero_apply, smul_smul] at h
  exact number_step v.2 h

/-- lin.bilinear.eg-sums. The two matrices, the operator `M` with its matrix, eigenvector and
equation, the root, and the general remark. -/
theorem sums :
    (A * A = (2 : ℝ) • 1 ∧ B * B = (3 : ℝ) • 1 ∧
      (op A).HasEigenvector √2 ![√2, 1] ∧ (op B).HasEigenvector √3 ![√3, 1]) ∧
    -- the sum
    (M (x ⊗ₜ y) = (A *ᵥ x) ⊗ₜ y + x ⊗ₜ (B *ᵥ y) ∧ M (x ⊗ₜ y) = (√2 + √3) • x ⊗ₜ y ∧
      M.HasEigenvalue (√2 + √3) ∧
      LinearMap.toMatrix e e M = !![0, 3, 2, 0; 1, 0, 0, 2; 1, 0, 0, 3; 0, 1, 1, 0]) ∧
    (e 0 = Pi.single 0 1 ⊗ₜ Pi.single 0 1 ∧ e 1 = Pi.single 0 1 ⊗ₜ Pi.single 1 1 ∧
      e 2 = Pi.single 1 1 ⊗ₜ Pi.single 0 1 ∧ e 3 = Pi.single 1 1 ⊗ₜ Pi.single 1 1) ∧
    -- a polynomial with integer coefficients
    ((map (op A) LinearMap.id * map LinearMap.id (op B) : End ℝ _) = AB ∧
      (map LinearMap.id (op B) * map (op A) LinearMap.id : End ℝ _) = AB ∧
      M ^ 2 = (5 : ℝ) • 1 + (2 : ℝ) • AB ∧ AB ^ 2 = (6 : ℝ) • 1 ∧
      (M ^ 2 - (5 : ℝ) • 1) ^ 2 = (24 : ℝ) • 1 ∧ M ^ 4 - (10 : ℝ) • M ^ 2 + 1 = 0 ∧
      (√2 + √3) ^ 4 - 10 * (√2 + √3) ^ 2 + 1 = 0) ∧
    -- in general: eigenvalues over any field
    (∀ {K : Type*} [Field K] {m n : ℕ} (P : Matrix (Fin m) (Fin m) K) (Q : Matrix (Fin n) (Fin n) K)
      (α β : K), (op P).HasEigenvalue α → (op Q).HasEigenvalue β →
      (sumOp (op P) (op Q)).HasEigenvalue (α + β) ∧
      End.HasEigenvalue (map (op P) (op Q) : End K _) (α * β)) ∧
    -- in general: complex eigenvalues of rational matrices; the new matrices are rational
    (∀ {m n : ℕ} (P : Matrix (Fin m) (Fin m) ℚ) (Q : Matrix (Fin n) (Fin n) ℚ) (α β : ℂ),
      (op (cplx P)).HasEigenvalue α → (op (cplx Q)).HasEigenvalue β →
      (op (cplx (kronecker P 1 + kronecker 1 Q))).HasEigenvalue (α + β) ∧
      (op (cplx (kronecker P Q))).HasEigenvalue (α * β)) ∧
    -- roots of rational polynomials
    ∀ α β : ℂ, (∃ p : Polynomial ℚ, p ≠ 0 ∧ Polynomial.aeval α p = 0) →
      (∃ q : Polynomial ℚ, q ≠ 0 ∧ Polynomial.aeval β q = 0) →
      (∃ r : Polynomial ℚ, r ≠ 0 ∧ Polynomial.aeval (α + β) r = 0) ∧
      ∃ s : Polynomial ℚ, s ≠ 0 ∧ Polynomial.aeval (α * β) s = 0 := by
  have v := sum_vector vectorA vectorB
  refine ⟨⟨squareA, squareB, vectorA, vectorB⟩, ⟨by simp [M, sumOp], v.apply_eq_smul,
    End.hasEigenvalue_of_hasEigenvector v, matrixM⟩, e_values,
    ⟨commute.1, commute.2, squareM, squareAB, quadratic, quartic, root⟩,
    fun P Q α β hP hQ => ⟨(eigenvalue_sum hP hQ).1, (eigenvalue_product hP hQ).1⟩,
    fun P Q α β hP hQ => ⟨?_, ?_⟩, fun α β hα hβ => roots hα hβ⟩
  · exact cplx_sum P Q ▸ (eigenvalue_sum hP hQ).2
  · exact cplx_product P Q ▸ (eigenvalue_product hP hQ).2

end
end Arche.Lessons.First.L2Tensors.Sums
