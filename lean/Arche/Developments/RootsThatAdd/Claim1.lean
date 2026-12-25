import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.RootsThatAdd.Claim1

open Matrix Polynomial Module.End
open scoped Kronecker TensorProduct

/-!
Certificate for the claim `m1` of `dev.lin.tensors.side.roots-that-add`: the numbers of the opening,
of the section "Side by side" and of the remark after the recalled guess.
-/

/-- The matrix `A` of the page, with entries in any commutative ring. -/
def A (R : Type*) [CommRing R] : Matrix (Fin 2) (Fin 2) R := !![0, 2; 1, 0]

/-- The matrix `B` of the page, with entries in any commutative ring. -/
def B (R : Type*) [CommRing R] : Matrix (Fin 2) (Fin 2) R := !![0, 3; 1, 0]

/-- The matrix of the note, for the cube root of 3. -/
def C₃ (R : Type*) [CommRing R] : Matrix (Fin 3) (Fin 3) R := !![0, 0, 3; 1, 0, 0; 0, 1, 0]

/-- The four by four matrix that is printed on the page. -/
def M (R : Type*) [CommRing R] : Matrix (Fin 4) (Fin 4) R :=
  !![0, 3, 2, 0; 1, 0, 0, 2; 1, 0, 0, 3; 0, 1, 1, 0]

/-- A vector `v ≠ 0` with `N v = l v` shows that `l` is an eigenvalue of `N`. -/
theorem hasEigenvalue_of {n : Type*} [Fintype n] [DecidableEq n] {N : Matrix n n ℝ} {l : ℝ}
    {v : n → ℝ} (h : N *ᵥ v = l • v) (i : n) (hi : v i ≠ 0) : HasEigenvalue (toLin' N) l := by
  refine hasEigenvalue_of_hasEigenvector (x := v) ⟨mem_eigenspace_iff.2 ?_, ?_⟩
  · simpa using h
  · rintro rfl
    exact hi rfl

/-- The operator `A ⊗ 1 + 1 ⊗ B` on the tensor product of two real planes. -/
noncomputable def T : Module.End ℝ ((Fin 2 → ℝ) ⊗[ℝ] (Fin 2 → ℝ)) :=
  TensorProduct.map (toLin' (A ℝ)) LinearMap.id + TensorProduct.map LinearMap.id (toLin' (B ℝ))

/-- The basis `e₁ ⊗ e₁, e₁ ⊗ e₂, e₂ ⊗ e₁, e₂ ⊗ e₂`, in this order. -/
noncomputable def e : Module.Basis (Fin 4) ℝ ((Fin 2 → ℝ) ⊗[ℝ] (Fin 2 → ℝ)) :=
  ((Pi.basisFun ℝ (Fin 2)).tensorProduct (Pi.basisFun ℝ (Fin 2))).reindex finProdFinEquiv

/-- The Kronecker form of `A ⊗ 1 + 1 ⊗ B`, with the pairs in their usual order, is `M`. -/
theorem reindex_eq (R : Type*) [CommRing R] :
    reindex finProdFinEquiv finProdFinEquiv (A R ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) R) +
      (1 : Matrix (Fin 2) (Fin 2) R) ⊗ₖ B R) = M R := by
  rw [← Equiv.eq_symm_apply]
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [A, B, M, finProdFinEquiv]

/-- In the basis of the page the operator `A ⊗ 1 + 1 ⊗ B` has the matrix `M`. -/
theorem toMatrix_T : LinearMap.toMatrix e e T = M ℝ := by
  rw [← reindex_eq]
  have h : LinearMap.toMatrix ((Pi.basisFun ℝ (Fin 2)).tensorProduct (Pi.basisFun ℝ (Fin 2)))
      ((Pi.basisFun ℝ (Fin 2)).tensorProduct (Pi.basisFun ℝ (Fin 2))) T =
      A ℝ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ) + (1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ B ℝ := by
    rw [T, map_add, TensorProduct.toMatrix_map, TensorProduct.toMatrix_map]
    simp [LinearMap.toMatrix_eq_toMatrix']
  rw [← h]
  ext i j
  simp [e, LinearMap.toMatrix_apply]

/-- The characteristic polynomial of the matrix of size six, over any commutative ring. -/
theorem charpoly_six (R : Type*) [CommRing R] :
    (A R ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) R) + (1 : Matrix (Fin 2) (Fin 2) R) ⊗ₖ C₃ R).charpoly =
      X ^ 6 - 6 * X ^ 4 - 6 * X ^ 3 + 12 * X ^ 2 - 36 * X + 1 := by
  have h : reindex finProdFinEquiv finProdFinEquiv (A R ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) R) +
      (1 : Matrix (Fin 2) (Fin 2) R) ⊗ₖ C₃ R) =
      !![0, 0, 3, 2, 0, 0; 1, 0, 0, 0, 2, 0; 0, 1, 0, 0, 0, 2;
        1, 0, 0, 0, 0, 3; 0, 1, 0, 1, 0, 0; 0, 0, 1, 0, 1, 0] := by
    rw [← Equiv.eq_symm_apply]
    ext ⟨i, j⟩ ⟨k, l⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      simp [A, C₃, finProdFinEquiv]
  rw [← charpoly_reindex finProdFinEquiv, h, charpoly]
  have h' : charmatrix (!![0, 0, 3, 2, 0, 0; 1, 0, 0, 0, 2, 0; 0, 1, 0, 0, 0, 2;
        1, 0, 0, 0, 0, 3; 0, 1, 0, 1, 0, 0; 0, 0, 1, 0, 1, 0] : Matrix (Fin 6) (Fin 6) R) =
      !![X, 0, -3, -2, 0, 0; -1, X, 0, 0, -2, 0; 0, -1, X, 0, 0, -2;
        -1, 0, 0, X, 0, -3; 0, -1, 0, -1, X, 0; 0, 0, -1, 0, -1, X] := by
    ext1 i j
    fin_cases i <;> fin_cases j <;> simp <;> exact map_ofNat C _
  rw [h']
  simp [det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

/-- The claim `m1`. -/
theorem certificate :
    -- `√2` is an eigenvalue of `A`, and `√3` of `B`, with the vectors of the page
    (A ℝ *ᵥ ![√2, 1] = √2 • ![√2, 1] ∧ HasEigenvalue (toLin' (A ℝ)) (√2)) ∧
    (B ℝ *ᵥ ![√3, 1] = √3 • ![√3, 1] ∧ HasEigenvalue (toLin' (B ℝ)) (√3)) ∧
    -- the real eigenvalues of `A + B` are `√10` and `-√10`, and `√2 + √3` is neither
    (∀ l : ℝ, HasEigenvalue (toLin' (A ℝ + B ℝ)) l ↔ l = √10 ∨ l = -√10) ∧
    (¬ HasEigenvalue (toLin' (A ℝ + B ℝ)) (√2 + √3)) ∧
    -- `M` is the matrix of `A ⊗ 1 + 1 ⊗ B` in the basis of the page
    LinearMap.toMatrix e e T = M ℝ ∧
    (∀ i j : Fin 2, e (finProdFinEquiv (i, j)) = Pi.single i 1 ⊗ₜ[ℝ] Pi.single j 1) ∧
    -- `√2 + √3` is an eigenvalue of the operator and of the matrix
    HasEigenvalue T (√2 + √3) ∧ HasEigenvalue (toLin' (M ℝ)) (√2 + √3) ∧
    -- the equation of `M`, already for whole numbers, and of the number
    M ℤ ^ 4 - 10 • M ℤ ^ 2 + 1 = 0 ∧ M ℝ ^ 4 - 10 • M ℝ ^ 2 + 1 = 0 ∧
    (√2 + √3) ^ 4 - 10 * (√2 + √3) ^ 2 + 1 = 0 ∧
    -- the polynomial of the note, with its root and as a characteristic polynomial
    (∀ c : ℝ, c ^ 3 = 3 → (√2 + c) ^ 6 - 6 * (√2 + c) ^ 4 - 6 * (√2 + c) ^ 3
      + 12 * (√2 + c) ^ 2 - 36 * (√2 + c) + 1 = 0) ∧
    (((3 : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = 3) ∧
    (A ℤ ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℤ) + (1 : Matrix (Fin 2) (Fin 2) ℤ) ⊗ₖ C₃ ℤ).charpoly =
      X ^ 6 - 6 * X ^ 4 - 6 * X ^ 3 + 12 * X ^ 2 - 36 * X + 1 := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h10 : √10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have hA : A ℝ *ᵥ ![√2, 1] = √2 • ![√2, 1] := by
    ext i; fin_cases i
    · simp [A, mulVec, dotProduct, Fin.sum_univ_two]
    · simp [A, mulVec, dotProduct, Fin.sum_univ_two]
  have hB : B ℝ *ᵥ ![√3, 1] = √3 • ![√3, 1] := by
    ext i; fin_cases i
    · simp [B, mulVec, dotProduct, Fin.sum_univ_two]
    · simp [B, mulVec, dotProduct, Fin.sum_univ_two]
  have hAB (l : ℝ) : HasEigenvalue (toLin' (A ℝ + B ℝ)) l ↔ l = √10 ∨ l = -√10 := by
    rw [← sq_eq_sq_iff_eq_or_eq_neg, h10]
    constructor
    · intro h
      obtain ⟨v, hv, hv0⟩ := h.exists_hasEigenvector
      have hv := mem_eigenspace_iff.1 hv
      have e0 := congrFun hv 0
      have e1 := congrFun hv 1
      simp [A, B, mulVec, dotProduct, Fin.sum_univ_two] at e0 e1
      have k0 : (l ^ 2 - 10) * v 0 = 0 := by linear_combination -l * e0 - 5 * e1
      have k1 : (l ^ 2 - 10) * v 1 = 0 := by linear_combination -l * e1 - 2 * e0
      by_contra hl
      have hl : l ^ 2 - 10 ≠ 0 := sub_ne_zero.2 hl
      refine hv0 (funext fun i => ?_)
      fin_cases i
      · exact (mul_eq_zero.1 k0).resolve_left hl
      · exact (mul_eq_zero.1 k1).resolve_left hl
    · intro h
      refine hasEigenvalue_of (v := ![l, 2]) ?_ 1 (by simp)
      ext i; fin_cases i
      · simp [A, B, mulVec, dotProduct, Fin.sum_univ_two]; linarith
      · simp [A, B, mulVec, dotProduct, Fin.sum_univ_two]; ring
  have hM : M ℝ *ᵥ ![√2 * √3, √2, √3, 1] = (√2 + √3) • ![√2 * √3, √2, √3, 1] := by
    ext i; fin_cases i <;> simp [M, mulVec, dotProduct, Fin.sum_univ_succ]
    · linear_combination -√3 * h2 - √2 * h3
    · linear_combination -h2
    · linear_combination -h3
  have hM' := hasEigenvalue_of hM 3 (by simp)
  have hT : HasEigenvalue T (√2 + √3) := by
    rw [hasEigenvalue_iff_isRoot_charpoly] at hM' ⊢
    rwa [← LinearMap.charpoly_toMatrix T e, toMatrix_T, ← charpoly_mulVecLin]
  refine ⟨⟨hA, hasEigenvalue_of hA 1 (by simp)⟩, ⟨hB, hasEigenvalue_of hB 1 (by simp)⟩, hAB, ?_,
    toMatrix_T, fun i j => by simp [e], hT, hM', ?_, ?_, ?_, ?_, ?_, charpoly_six ℤ⟩
  · rw [hAB, ← sq_eq_sq_iff_eq_or_eq_neg, h10]
    intro h
    have h6 : √2 * √3 = 5 / 2 := by linear_combination (h - h2 - h3) / 2
    have : (√2 * √3) ^ 2 = 6 := by rw [mul_pow, h2, h3]; norm_num
    rw [h6] at this
    norm_num at this
  · decide
  · have : M ℤ ^ 4 - 10 • M ℤ ^ 2 + 1 = 0 := by decide
    have h := congrArg (Int.castRingHom ℝ).mapMatrix this
    have hc : (Int.castRingHom ℝ).mapMatrix (M ℤ) = M ℝ := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [M]
    simpa only [map_add, map_sub, map_pow, map_nsmul, map_one, map_zero, hc] using h
  · linear_combination (√2 ^ 2 + 4 * √2 * √3 + 6 * √3 ^ 2 - 8) * h2 +
      (√3 ^ 2 + 4 * √2 * √3 + 5) * h3
  · intro c hc
    have k : (√2 + c) ^ 3 + 6 * (√2 + c) - 3 = √2 * (3 * (√2 + c) ^ 2 + 2) := by
      linear_combination hc + (-2 * √2 - 3 * c) * h2
    linear_combination ((√2 + c) ^ 3 + 6 * (√2 + c) - 3 + √2 * (3 * (√2 + c) ^ 2 + 2)) * k +
      (3 * (√2 + c) ^ 2 + 2) ^ 2 * h2
  · rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num

end Arche.Developments.RootsThatAdd.Claim1
