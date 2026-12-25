import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-! # The matrix equation `AX - XB = C` -/

namespace Arche.Lessons.First.L2Tensors.Equation
open Matrix Module Polynomial TensorProduct

variable {m n : ℕ}

/-- `ν` is an eigenvalue of the square matrix `A`. -/
def IsEigenvalue {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ) (ν : ℂ) : Prop :=
  ∃ v : Fin k → ℂ, v ≠ 0 ∧ A *ᵥ v = ν • v

/-- The operator `S(X) = AX - XB`. -/
def S (A : Matrix (Fin m) (Fin m) ℂ) (B : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin m) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin n) ℂ where
  toFun X := A * X - X * B
  map_add' X Y := by rw [Matrix.mul_add, Matrix.add_mul]; abel
  map_smul' a X := by simp [smul_sub]

@[simp] lemma S_apply (A : Matrix (Fin m) (Fin m) ℂ) (B : Matrix (Fin n) (Fin n) ℂ)
    (X : Matrix (Fin m) (Fin n) ℂ) : S A B X = A * X - X * B := rfl

/-- The eigenvalues are the zeros of the characteristic polynomial. -/
lemma isEigenvalue_iff_root {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ) (ν : ℂ) :
    IsEigenvalue A ν ↔ A.charpoly.IsRoot ν := by
  rw [← Matrix.charpoly_mulVecLin, ← Module.End.hasEigenvalue_iff_isRoot_charpoly]
  constructor
  · rintro ⟨v, hv, h⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector
      (Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr h, hv⟩)
  · intro h
    obtain ⟨v, hv⟩ := h.exists_hasEigenvector
    exact ⟨v, hv.2, hv.apply_eq_smul⟩

/-- `Bᵀ` has the same eigenvalues as `B`: there is a row `wᵀ` with `wᵀB = μwᵀ`. -/
lemma left_eigenvector {B : Matrix (Fin n) (Fin n) ℂ} {μ : ℂ} (h : IsEigenvalue B μ) :
    ∃ w : Fin n → ℂ, w ≠ 0 ∧ w ᵥ* B = μ • w := by
  rw [isEigenvalue_iff_root, ← Matrix.charpoly_transpose, ← isEigenvalue_iff_root] at h
  obtain ⟨w, hw, e⟩ := h
  exact ⟨w, hw, by rwa [Matrix.mulVec_transpose] at e⟩

/-- Step 1: every `λ - μ` is an eigenvalue of `S`, with the eigenvector `vwᵀ`. -/
lemma difference {A : Matrix (Fin m) (Fin m) ℂ} {B : Matrix (Fin n) (Fin n) ℂ} {l μ : ℂ}
    (hl : IsEigenvalue A l) (hμ : IsEigenvalue B μ) : Module.End.HasEigenvalue (S A B) (l - μ) := by
  obtain ⟨v, hv, ev⟩ := hl
  obtain ⟨w, hw, ew⟩ := left_eigenvector hμ
  have ne : vecMulVec v w ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hw
    exact fun h => mul_ne_zero hi hj (congrFun (congrFun h i) j)
  have e : S A B (vecMulVec v w) = (l - μ) • vecMulVec v w := by
    rw [S_apply, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ev, ew, Matrix.smul_vecMulVec,
      Matrix.vecMulVec_smul, sub_smul]
  exact Module.End.hasEigenvalue_of_hasEigenvector
    (Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr e, ne⟩)

/-- Step 2: from `A'X = XB` follows `A'^k X = X B^k`. -/
lemma pow_intertwine {A' : Matrix (Fin m) (Fin m) ℂ} {B : Matrix (Fin n) (Fin n) ℂ}
    {X : Matrix (Fin m) (Fin n) ℂ} (h : A' * X = X * B) (k : ℕ) : A' ^ k * X = X * B ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, Matrix.mul_assoc, h, ← Matrix.mul_assoc, ih, Matrix.mul_assoc,
      ← pow_succ]

/-- Step 2: and `p(A')X = Xp(B)` for every polynomial `p`. -/
lemma poly_intertwine {A' : Matrix (Fin m) (Fin m) ℂ} {B : Matrix (Fin n) (Fin n) ℂ}
    {X : Matrix (Fin m) (Fin n) ℂ} (h : A' * X = X * B) (p : ℂ[X]) :
    aeval A' p * X = X * aeval B p := by
  simp only [aeval_eq_sum_range, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
    pow_intertwine h]

/-- Step 2: there are no other eigenvalues. -/
lemma no_others {A : Matrix (Fin m) (Fin m) ℂ} {B : Matrix (Fin n) (Fin n) ℂ} {ν : ℂ}
    (h : Module.End.HasEigenvalue (S A B) ν) :
    ∃ l μ, IsEigenvalue A l ∧ IsEigenvalue B μ ∧ ν = l - μ := by
  obtain ⟨X, hX⟩ := h.exists_hasEigenvector
  have e : A * X - X * B = ν • X := hX.apply_eq_smul
  let A' := A - ν • (1 : Matrix (Fin m) (Fin m) ℂ)
  have h' : A' * X = X * B := by
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, ← e, sub_sub_cancel]
  -- the characteristic polynomial of `B` is a product of factors `t - μ_i`
  have split : B.charpoly = (B.charpoly.roots.map fun μ => Polynomial.X - C μ).prod :=
    (IsAlgClosed.splits B.charpoly).eq_prod_roots_of_monic B.charpoly_monic
  have zero : aeval A' B.charpoly * X = 0 := by
    rw [poly_intertwine h', Matrix.aeval_self_charpoly, Matrix.mul_zero]
  -- `p(A')` is not invertible, since `X ≠ 0`
  have singular : ¬ IsUnit (aeval A' B.charpoly) := by
    rintro ⟨u, hu⟩
    apply hX.2
    rw [← Matrix.one_mul X, ← u.inv_mul, Matrix.mul_assoc, hu, zero, Matrix.mul_zero]
  -- so one of the factors is not invertible
  obtain ⟨μ, hμ, hf⟩ : ∃ μ ∈ B.charpoly.roots, ¬ IsUnit (aeval A' (Polynomial.X - C μ)) := by
    by_contra! all
    apply singular
    rw [split]
    generalize B.charpoly.roots = s at all
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, map_mul]
      exact (all a (Multiset.mem_cons_self a s)).mul
        (ih fun μ hμ => all μ (Multiset.mem_cons_of_mem hμ))
  have factor : aeval A' (Polynomial.X - C μ) = A - (ν + μ) • (1 : Matrix (Fin m) (Fin m) ℂ) := by
    rw [map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one, add_smul, ← sub_sub]
  -- a matrix that is not invertible kills a vector different from 0
  obtain ⟨v, hv, hv'⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr
    (show (A - (ν + μ) • (1 : Matrix (Fin m) (Fin m) ℂ)).det = 0 by
      rwa [factor, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hf)
  refine ⟨ν + μ, μ, ⟨v, hv, ?_⟩, ?_, by ring⟩
  · rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hv'
    exact sub_eq_zero.mp hv'
  · exact (isEigenvalue_iff_root B μ).mpr (isRoot_of_mem_roots hμ)

/-- Part (a). -/
lemma eigenvalues (A : Matrix (Fin m) (Fin m) ℂ) (B : Matrix (Fin n) (Fin n) ℂ) (ν : ℂ) :
    Module.End.HasEigenvalue (S A B) ν ↔ ∃ l μ, IsEigenvalue A l ∧ IsEigenvalue B μ ∧ ν = l - μ :=
  ⟨no_others, fun ⟨_, _, hl, hμ, e⟩ => e ▸ difference hl hμ⟩

/-- Step 3: `S` is bijective exactly if 0 is not an eigenvalue, that is, if no `λ` equals a `μ`. -/
lemma bijective_iff (A : Matrix (Fin m) (Fin m) ℂ) (B : Matrix (Fin n) (Fin n) ℂ) :
    Function.Bijective (S A B) ↔ ¬ ∃ l, IsEigenvalue A l ∧ IsEigenvalue B l := by
  have inj : Function.Bijective (S A B) ↔ Function.Injective (S A B) :=
    ⟨fun h => h.1, fun h => ⟨h, LinearMap.injective_iff_surjective.mp h⟩⟩
  have zero : Function.Injective (S A B) ↔ ¬ Module.End.HasEigenvalue (S A B) 0 := by
    rw [Module.End.hasEigenvalue_iff, Module.End.eigenspace_zero, not_not, LinearMap.ker_eq_bot]
  rw [inj, zero, eigenvalues]
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨l, μ, hl, hμ, e⟩
    exact ⟨l, hl, sub_eq_zero.mp e.symm ▸ hμ⟩
  · rintro ⟨l, hl, hμ⟩
    exact ⟨l, l, hl, hμ, (sub_self l).symm⟩

/-- Step 4: the displayed product, and the first factor is the inverse of the third. -/
lemma blocks (A : Matrix (Fin m) (Fin m) ℂ) (B : Matrix (Fin n) (Fin n) ℂ)
    (X : Matrix (Fin m) (Fin n) ℂ) :
    fromBlocks (1 : Matrix (Fin m) (Fin m) ℂ) (-X) 0 (1 : Matrix (Fin n) (Fin n) ℂ) *
        fromBlocks A 0 0 B * fromBlocks 1 X 0 1 = fromBlocks A (A * X - X * B) 0 B ∧
    fromBlocks (1 : Matrix (Fin m) (Fin m) ℂ) (-X) 0 (1 : Matrix (Fin n) (Fin n) ℂ) *
        fromBlocks 1 X 0 1 = 1 ∧
    fromBlocks (1 : Matrix (Fin m) (Fin m) ℂ) X 0 (1 : Matrix (Fin n) (Fin n) ℂ) *
        fromBlocks 1 (-X) 0 1 = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [fromBlocks_multiply, sub_eq_add_neg]
  · simp [fromBlocks_multiply]
  · simp [fromBlocks_multiply]

/-- Part (c): with an invertible `P` and its inverse. -/
lemma similar {A : Matrix (Fin m) (Fin m) ℂ} {B : Matrix (Fin n) (Fin n) ℂ}
    (h : ¬ ∃ l, IsEigenvalue A l ∧ IsEigenvalue B l) (C : Matrix (Fin m) (Fin n) ℂ) :
    ∃ P : (Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℂ)ˣ,
      fromBlocks A C 0 B = P.val * fromBlocks A 0 0 B * P.inv := by
  obtain ⟨X, hX⟩ := ((bijective_iff A B).mpr h).2 C
  obtain ⟨h₁, h₂, h₃⟩ := blocks A B X
  refine ⟨⟨_, _, h₂, h₃⟩, ?_⟩
  rw [h₁, ← S_apply, hX]

/-- The idea: a tensor in `ℂ^m ⊗ ℂ^n` is the matrix of its coefficients. -/
noncomputable def toMatrix :
    (Fin m → ℂ) ⊗[ℂ] (Fin n → ℂ) ≃ₗ[ℂ] Matrix (Fin m) (Fin n) ℂ :=
  ((Pi.basisFun ℂ (Fin m)).tensorProduct (Pi.basisFun ℂ (Fin n))).equivFun ≪≫ₗ
    LinearEquiv.curry ℂ ℂ (Fin m) (Fin n) ≪≫ₗ Matrix.ofLinearEquiv ℂ

/-- The column `v` times the row `wᵀ` is `v ⊗ w`. -/
lemma toMatrix_tmul (v : Fin m → ℂ) (w : Fin n → ℂ) :
    toMatrix (v ⊗ₜ[ℂ] w) = vecMulVec v w := by
  ext i j
  simp [toMatrix, vecMulVec_apply, mul_comm]

/-- The operator `A ⊗ 1 - 1 ⊗ Bᵀ` on `ℂ^m ⊗ ℂ^n`. -/
noncomputable def onTensors (A : Matrix (Fin m) (Fin m) ℂ) (B : Matrix (Fin n) (Fin n) ℂ) :
    (Fin m → ℂ) ⊗[ℂ] (Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ) ⊗[ℂ] (Fin n → ℂ) :=
  TensorProduct.map A.mulVecLin LinearMap.id - TensorProduct.map LinearMap.id Bᵀ.mulVecLin

/-- On tensors `S` is the operator `A ⊗ 1 - 1 ⊗ Bᵀ`. -/
lemma toMatrix_S (A : Matrix (Fin m) (Fin m) ℂ) (B : Matrix (Fin n) (Fin n) ℂ)
    (t : (Fin m → ℂ) ⊗[ℂ] (Fin n → ℂ)) :
    toMatrix (onTensors A B t) = S A B (toMatrix t) := by
  induction t with
  | tmul v w =>
    rw [onTensors, LinearMap.sub_apply, map_sub, TensorProduct.map_tmul, TensorProduct.map_tmul,
      toMatrix_tmul, toMatrix_tmul, toMatrix_tmul, S_apply, Matrix.mul_vecMulVec,
      Matrix.vecMulVec_mul, LinearMap.id_apply, LinearMap.id_apply, Matrix.mulVecLin_apply,
      Matrix.mulVecLin_apply, Matrix.mulVec_transpose]
  | add s t hs ht => simp only [map_add, hs, ht]

/-- x.lin.bilinear.equation.solution. The idea, `S = A ⊗ 1 - 1 ⊗ Bᵀ`, and the three parts:
(a) the eigenvalues of `S(X) = AX - XB` are exactly the differences `λ - μ`; (b) `AX - XB = C` has
exactly one solution for every `C` exactly if `A` and `B` have no common eigenvalue; (c) then the
two block matrices are similar. -/
theorem solution (m n : ℕ) (A : Matrix (Fin m) (Fin m) ℂ) (B : Matrix (Fin n) (Fin n) ℂ) :
    ((∀ (v : Fin m → ℂ) (w : Fin n → ℂ), toMatrix (v ⊗ₜ[ℂ] w) = vecMulVec v w) ∧
      ∀ t : (Fin m → ℂ) ⊗[ℂ] (Fin n → ℂ), toMatrix (onTensors A B t) =
        S A B (toMatrix t)) ∧
    (∀ ν : ℂ, (∃ X : Matrix (Fin m) (Fin n) ℂ, X ≠ 0 ∧ A * X - X * B = ν • X) ↔
      ∃ l μ, IsEigenvalue A l ∧ IsEigenvalue B μ ∧ ν = l - μ) ∧
    ((∀ C : Matrix (Fin m) (Fin n) ℂ, ∃! X : Matrix (Fin m) (Fin n) ℂ, A * X - X * B = C) ↔
      ¬ ∃ l, IsEigenvalue A l ∧ IsEigenvalue B l) ∧
    ((¬ ∃ l, IsEigenvalue A l ∧ IsEigenvalue B l) → ∀ C : Matrix (Fin m) (Fin n) ℂ,
      ∃ P : (Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℂ)ˣ,
        fromBlocks A C 0 B = P.val * fromBlocks A 0 0 B * P.inv) := by
  refine ⟨⟨toMatrix_tmul, toMatrix_S A B⟩, fun ν => ?_, ?_, similar⟩
  · rw [← eigenvalues]
    constructor
    · rintro ⟨X, hX, h⟩
      exact Module.End.hasEigenvalue_of_hasEigenvector
        (Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr h, hX⟩)
    · intro h
      obtain ⟨X, hX⟩ := h.exists_hasEigenvector
      exact ⟨X, hX.2, hX.apply_eq_smul⟩
  · rw [← bijective_iff, Function.bijective_iff_existsUnique]
    rfl

end Arche.Lessons.First.L2Tensors.Equation
