import Arche.Lessons.First.L2Spectral.Normal

/-! The squares of the eigenvalues of a complex matrix add up to at most the squares of its entries,
with equality exactly for normal matrices. -/

namespace Arche.Lessons.First.L2Spectral.Squares
open Matrix Module
variable {n : ℕ}

/-- The sum of the squares of the absolute values of the entries. -/
noncomputable def entries (A : Matrix (Fin n) (Fin n) ℂ) : ℝ := ∑ i, ∑ j, ‖A i j‖ ^ 2

/-- The sum of the squares is the trace of `A^*A`. -/
lemma entries_eq_trace (A : Matrix (Fin n) (Fin n) ℂ) : (entries A : ℂ) = (Aᴴ * A).trace := by
  simp only [entries, trace, diag_apply, Matrix.mul_apply, conjTranspose_apply]
  rw [Finset.sum_comm]
  push_cast
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
    (Complex.conj_mul' (A i j)).symm

/-- Step 1: Schur's triangular form, with the vectors of the basis as the columns of `U`. -/
lemma triangular (A : Matrix (Fin n) (Fin n) ℂ) :
    ∃ U : Matrix (Fin n) (Fin n) ℂ, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      ∀ i j, j < i → (Uᴴ * A * U) i j = 0 := by
  obtain ⟨b, hb⟩ := Spectral.Schur.schur (V := EuclideanSpace ℂ (Fin n)) (toEuclideanLin A)
  let e : Fin n ≃o Fin (finrank ℂ (EuclideanSpace ℂ (Fin n))) :=
    Fin.castOrderIso (finrank_euclideanSpace_fin (𝕜 := ℂ)).symm
  let U : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => b (e j) i
  have o : Uᴴ * U = 1 := by
    ext i j
    have h := b.inner_eq_ite (e i) (e j)
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h
    simpa [U, Matrix.mul_apply, dotProduct, Matrix.one_apply, mul_comm] using h
  refine ⟨U, o, mul_eq_one_comm.mp o, fun i j hij => ?_⟩
  have h := hb (e i) (e j) (e.lt_iff_lt.mpr hij)
  rw [LinearMap.toMatrix_apply, b.coe_toBasis_repr_apply, b.coe_toBasis, b.repr_apply_apply,
    EuclideanSpace.inner_eq_star_dotProduct] at h
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  simpa [U, Matrix.mul_apply, dotProduct, mulVec, mul_comm] using h

/-- Step 1: `B^*B = U^*(A^*A)U` has the same trace as `A^*A`. -/
lemma entries_change {A U : Matrix (Fin n) (Fin n) ℂ} (o : U * Uᴴ = 1) :
    entries (Uᴴ * A * U) = entries A := by
  have e : (Uᴴ * A * U)ᴴ * (Uᴴ * A * U) = Uᴴ * (Aᴴ * A) * U := by
    calc (Uᴴ * A * U)ᴴ * (Uᴴ * A * U) = Uᴴ * Aᴴ * (U * Uᴴ) * A * U := by
          simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = _ := by rw [o, mul_one]; simp only [Matrix.mul_assoc]
  apply Complex.ofReal_injective
  rw [entries_eq_trace, entries_eq_trace, e, trace_mul_comm, ← Matrix.mul_assoc, o, one_mul]

/-- Step 2: the diagonal entries of `B` are the roots of the characteristic polynomial of `A`. -/
lemma roots_eq {A U : Matrix (Fin n) (Fin n) ℂ} (o : U * Uᴴ = 1)
    (t : ∀ i j, j < i → (Uᴴ * A * U) i j = 0) :
    A.charpoly.roots = Finset.univ.val.map fun i => (Uᴴ * A * U) i i := by
  have same : (Uᴴ * A * U).charpoly = A.charpoly := by
    rw [charpoly_mul_comm, ← Matrix.mul_assoc, o, one_mul]
  rw [← same, charpoly_of_isUpperTriangular _ (fun i j h => t i j h)]
  have h := Polynomial.roots_multiset_prod_X_sub_C
    (Finset.univ.val.map fun i => (Uᴴ * A * U) i i)
  rw [Multiset.map_map] at h
  exact h

/-- Diagonal part and the rest. -/
lemma entries_split (B : Matrix (Fin n) (Fin n) ℂ) :
    entries B = ∑ i, ‖B i i‖ ^ 2 + ∑ i, ∑ j ∈ Finset.univ.erase i, ‖B i j‖ ^ 2 := by
  rw [entries, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm

lemma rest_nonneg (B : Matrix (Fin n) (Fin n) ℂ) :
    0 ≤ ∑ i, ∑ j ∈ Finset.univ.erase i, ‖B i j‖ ^ 2 :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Step 3: equality says that all entries outside the diagonal are `0`. -/
lemma equality_iff (B : Matrix (Fin n) (Fin n) ℂ) :
    ∑ i, ‖B i i‖ ^ 2 = entries B ↔ ∀ i j, i ≠ j → B i j = 0 := by
  rw [entries_split, left_eq_add,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _]
  constructor
  · intro h i j hij
    have := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp (h i (Finset.mem_univ i)) j
      (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)
    simpa using this
  · intro h i _
    exact Finset.sum_eq_zero fun j hj => by simp [h i j (Finset.ne_of_mem_erase hj).symm]

/-- Cited from `lin.spectral.normal`: a normal upper triangular matrix is diagonal. It is the matrix
of an operator in the standard orthonormal basis. -/
lemma normal_triangular {B : Matrix (Fin n) (Fin n) ℂ} (hB : Bᴴ * B = B * Bᴴ)
    (t : ∀ i j, j < i → B i j = 0) : ∀ i j, i ≠ j → B i j = 0 := by
  let e := EuclideanSpace.basisFun (Fin n) ℂ
  let L (M : Matrix (Fin n) (Fin n) ℂ) : Module.End ℂ (EuclideanSpace ℂ (Fin n)) :=
    toEuclideanLin M
  have mat (M : Matrix (Fin n) (Fin n) ℂ) : Normal.mat e (L M) = M := by
    change LinearMap.toMatrix e.toBasis e.toBasis (toEuclideanLin M) = M
    rw [toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin]
  have normal : Normal.IsNormal (L B) := by
    apply (LinearMap.toMatrix e.toBasis e.toBasis).injective
    rw [LinearMap.toMatrix_mul, LinearMap.toMatrix_mul]
    change Normal.mat e (L B).adjoint * Normal.mat e (L B) =
      Normal.mat e (L B) * Normal.mat e (L B).adjoint
    rw [Normal.adjoint_mat, mat, hB]
  have d := (Normal.normal (n := n) finrank_euclideanSpace_fin (L B)).2.2.1.mpr normal e
  rw [mat] at d
  exact d t

/-- `A` is normal if and only if `U^*AU` is. -/
lemma normal_change {A U : Matrix (Fin n) (Fin n) ℂ} (o : U * Uᴴ = 1) :
    (Uᴴ * A * U)ᴴ * (Uᴴ * A * U) = (Uᴴ * A * U) * (Uᴴ * A * U)ᴴ ↔ Aᴴ * A = A * Aᴴ := by
  have e1 : (Uᴴ * A * U)ᴴ * (Uᴴ * A * U) = Uᴴ * (Aᴴ * A) * U := by
    calc (Uᴴ * A * U)ᴴ * (Uᴴ * A * U) = Uᴴ * Aᴴ * (U * Uᴴ) * A * U := by
          simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = _ := by rw [o, mul_one]; simp only [Matrix.mul_assoc]
  have e2 : (Uᴴ * A * U) * (Uᴴ * A * U)ᴴ = Uᴴ * (A * Aᴴ) * U := by
    calc (Uᴴ * A * U) * (Uᴴ * A * U)ᴴ = Uᴴ * A * (U * Uᴴ) * Aᴴ * U := by
          simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = _ := by rw [o, mul_one]; simp only [Matrix.mul_assoc]
  have back (M : Matrix (Fin n) (Fin n) ℂ) : U * (Uᴴ * M * U) * Uᴴ = M := by
    calc U * (Uᴴ * M * U) * Uᴴ = (U * Uᴴ) * M * (U * Uᴴ) := by simp only [Matrix.mul_assoc]
      _ = M := by rw [o, one_mul, mul_one]
  rw [e1, e2]
  exact ⟨fun h => by rw [← back (Aᴴ * A), h, back], fun h => by rw [h]⟩

/-- Diagonal matrices commute, so a diagonal matrix is normal. -/
lemma normal_of_diagonal {B : Matrix (Fin n) (Fin n) ℂ} (h : ∀ i j, i ≠ j → B i j = 0) :
    Bᴴ * B = B * Bᴴ := by
  have e : B = diagonal fun i => B i i := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, h i j hij]
  rw [e, diagonal_conjTranspose, diagonal_mul_diagonal, diagonal_mul_diagonal]
  simp only [mul_comm]

/-- Step 4: an eigenvalue `z` of a matrix with `N^k = 0` is `0`, because `N^k v = z^k v`. -/
lemma eigenvalue_zero {N : Matrix (Fin n) (Fin n) ℂ} {k : ℕ} (hN : N ^ k = 0)
    {v : Fin n → ℂ} (hv : v ≠ 0) {z : ℂ} (e : N *ᵥ v = z • v) : z = 0 := by
  have pow (l : ℕ) : N ^ l *ᵥ v = z ^ l • v := by
    induction l with
    | zero => simp
    | succ l ih => rw [pow_succ, ← mulVec_mulVec, e, mulVec_smul, ih, smul_smul, ← pow_succ']
  have h := pow k
  rw [hN, zero_mulVec] at h
  exact eq_zero_of_pow_eq_zero ((smul_eq_zero.mp h.symm).resolve_right hv)

/-- Step 4: the columns of `U` are eigenvectors, and all of them lie in the kernel. -/
lemma normal_nilpotent {N : Matrix (Fin n) (Fin n) ℂ} (hn : Nᴴ * N = N * Nᴴ) {k : ℕ}
    (hN : N ^ k = 0) : N = 0 := by
  obtain ⟨U, o', o, t⟩ := triangular N
  have d := normal_triangular ((normal_change o).mpr hn) t
  have col (j) : N *ᵥ (fun i => U i j) = (Uᴴ * N * U) j j • fun i => U i j := by
    have e : N * U = U * (Uᴴ * N * U) := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, o, one_mul]
    funext i
    refine (congrFun (congrFun e i) j).trans ?_
    rw [Matrix.mul_apply, Finset.sum_eq_single j (fun l _ hl => by rw [d l j hl, mul_zero])
      (by simp)]
    exact mul_comm _ _
  have ne (j) : (fun i => U i j) ≠ 0 := by
    intro h
    have h1 := congrFun (congrFun o' j) j
    rw [Matrix.mul_apply, one_apply_eq] at h1
    simp [fun i => congrFun h i] at h1
  have NU : N * U = 0 := by
    ext i j
    have h := col j
    rw [eigenvalue_zero hN (ne j) h, zero_smul] at h
    exact congrFun h i
  rw [← mul_one N, ← o, ← Matrix.mul_assoc, NU, Matrix.zero_mul]

/-- x.lin.spectral.squares.solution: parts (a), (b), (c). The numbers `λ₁, …, λₙ` are the multiset
of the roots of the characteristic polynomial. -/
theorem squares (A : Matrix (Fin n) (Fin n) ℂ) :
    A.charpoly.roots.card = n ∧
    -- (a)
    (A.charpoly.roots.map fun z => ‖z‖ ^ 2).sum ≤ ∑ i, ∑ j, ‖A i j‖ ^ 2 ∧
    -- (b)
    ((A.charpoly.roots.map fun z => ‖z‖ ^ 2).sum = ∑ i, ∑ j, ‖A i j‖ ^ 2 ↔ Aᴴ * A = A * Aᴴ) ∧
    -- (c)
    ∀ N : Matrix (Fin n) (Fin n) ℂ, Nᴴ * N = N * Nᴴ → ∀ k, 1 ≤ k → N ^ k = 0 → N = 0 := by
  obtain ⟨U, o', o, t⟩ := triangular A
  have r := roots_eq o t
  have sum : (A.charpoly.roots.map fun z => ‖z‖ ^ 2).sum = ∑ i, ‖(Uᴴ * A * U) i i‖ ^ 2 := by
    rw [r, Multiset.map_map]; rfl
  change _ ∧ _ ≤ entries A ∧ (_ = entries A ↔ _) ∧ _
  rw [sum, ← entries_change (A := A) o]
  refine ⟨by simp [r], ?_, ?_, fun N hn k _ hN => normal_nilpotent hn hN⟩
  · rw [entries_split]
    exact le_add_of_nonneg_right (rest_nonneg _)
  · rw [equality_iff, ← normal_change o]
    exact ⟨normal_of_diagonal, fun h => normal_triangular h t⟩

end Arche.Lessons.First.L2Spectral.Squares
