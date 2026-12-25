import Arche.Lessons.Linear.NormalEigenvectors
import Arche.Lessons.Spectral.Schur

/-! The spectral theorem for normal operators, from Schur's triangular form and the equal lengths
of `T v` and `T* v`. The entry `a i j` of a matrix is the coefficient of `e i` in `T (e j)`. -/

noncomputable section
namespace Arche.Lessons.First.L2Spectral.Normal
open Module

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable {n : ℕ}

/-- The matrix of `T` in an orthonormal basis. -/
abbrev mat (e : OrthonormalBasis (Fin n) ℂ V) (T : Module.End ℂ V) : Matrix (Fin n) (Fin n) ℂ :=
  LinearMap.toMatrix e.toBasis e.toBasis T

/-- (a) `T` commutes with its adjoint. -/
def IsNormal (T : Module.End ℂ V) : Prop := T.adjoint * T = T * T.adjoint

/-- (b) An orthonormal basis of eigenvectors. -/
def HasEigenbasis (n : ℕ) (T : Module.End ℂ V) : Prop :=
  ∃ e : OrthonormalBasis (Fin n) ℂ V, ∀ i, ∃ c : ℂ, T.HasEigenvector c (e i)

/-- (c) In every orthonormal basis in which the matrix is upper triangular, it is diagonal. -/
def TriangularIsDiagonal (n : ℕ) (T : Module.End ℂ V) : Prop :=
  ∀ e : OrthonormalBasis (Fin n) ℂ V, (∀ i j, j < i → mat e T i j = 0) →
    ∀ i j, i ≠ j → mat e T i j = 0

omit [FiniteDimensional ℂ V] in
/-- Column `k` holds the coefficients of `T (e k)`. -/
lemma column (e : OrthonormalBasis (Fin n) ℂ V) (T : Module.End ℂ V) (k : Fin n) :
    T (e k) = ∑ i, mat e T i k • e i := by
  have h := e.toBasis.sum_repr (T (e k))
  simpa only [mat, LinearMap.toMatrix_apply, e.coe_toBasis] using h.symm

/-- The matrix of the adjoint is the conjugate transpose. -/
lemma adjoint_mat (e : OrthonormalBasis (Fin n) ℂ V) (T : Module.End ℂ V) :
    mat e T.adjoint = (mat e T).conjTranspose := by
  ext i j
  simp only [mat, Matrix.conjTranspose_apply, LinearMap.toMatrix_apply, e.coe_toBasis_repr_apply,
    e.repr_apply_apply, e.coe_toBasis, LinearMap.adjoint_inner_right, ← starRingEnd_apply,
    inner_conj_symm]

omit [FiniteDimensional ℂ V] in
/-- The square of a length is the sum of the squares of the coefficients. -/
lemma length (e : OrthonormalBasis (Fin n) ℂ V) (c : Fin n → ℂ) :
    ‖∑ i, c i • e i‖ ^ 2 = ∑ i, ‖c i‖ ^ 2 := by
  rw [← e.sum_sq_norm_inner_right]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [e.orthonormal.inner_right_fintype]

omit [FiniteDimensional ℂ V] in
/-- A column with no entry off the diagonal says that the basis vector is an eigenvector. -/
lemma column_diagonal (e : OrthonormalBasis (Fin n) ℂ V) (T : Module.End ℂ V) (k : Fin n)
    (h : ∀ i, i ≠ k → mat e T i k = 0) : T (e k) = mat e T k k • e k := by
  rw [column, Finset.sum_eq_single k (fun i _ hi => by rw [h i hi, zero_smul])
    fun hk => (hk (Finset.mem_univ k)).elim]

/-- Step 1. The first condition implies the third. -/
lemma step1 (T : Module.End ℂ V) (normal : IsNormal T) : TriangularIsDiagonal n T := by
  intro e upper
  -- induction on the number `k` of the row
  have rows : ∀ m : ℕ, ∀ k : Fin n, (k : ℕ) = m → ∀ j, k < j → mat e T k j = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
    intro k hk
    -- column `k` is empty above the diagonal by induction, and below it as well
    have col : T (e k) = mat e T k k • e k := column_diagonal e T k fun i hi => by
      rcases lt_or_gt_of_ne hi with h | h
      · exact ih i (hk ▸ h) i rfl k h
      · exact upper i k h
    have lenT : ‖T (e k)‖ ^ 2 = ‖mat e T k k‖ ^ 2 := by
      rw [col, norm_smul, e.orthonormal.1 k, mul_one]
    -- the adjoint has the conjugate row as its column
    have lenA : ‖T.adjoint (e k)‖ ^ 2 = ∑ j, ‖mat e T k j‖ ^ 2 := by
      rw [column e T.adjoint, length]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [adjoint_mat, Matrix.conjTranspose_apply, norm_star]
    have split : ‖mat e T k k‖ ^ 2 + ∑ j ∈ Finset.univ.erase k, ‖mat e T k j‖ ^ 2 =
        ∑ j, ‖mat e T k j‖ ^ 2 := Finset.add_sum_erase Finset.univ (fun j => ‖mat e T k j‖ ^ 2)
      (Finset.mem_univ k)
    have equal := (Arche.Lessons.Linear.NormalEigenvectors.equalNorms T normal).2.1 (e k)
    have rest : ∑ j ∈ Finset.univ.erase k, ‖mat e T k j‖ ^ 2 = 0 := by
      rw [equal, lenA] at lenT
      linarith
    intro j hj
    have := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp rest j
      (Finset.mem_erase.mpr ⟨hj.ne', Finset.mem_univ j⟩)
    exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this)
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact rows i i rfl j h
  · exact upper i j h

/-- Step 2. The third condition implies the second. -/
lemma step2 (hn : finrank ℂ V = n) (T : Module.End ℂ V) (h : TriangularIsDiagonal n T) :
    HasEigenbasis n T := by
  subst hn
  obtain ⟨e, upper⟩ := Arche.Lessons.Spectral.Schur.schur T
  exact ⟨e, fun k => ⟨mat e T k k, Module.End.mem_eigenspace_iff.mpr
    (column_diagonal e T k fun i hi => h e upper i k hi), e.orthonormal.ne_zero k⟩⟩

/-- Step 3. The second condition implies the first. -/
lemma step3 (T : Module.End ℂ V) (h : HasEigenbasis n T) : IsNormal T := by
  obtain ⟨e, he⟩ := h
  choose c hc using he
  have diag : mat e T = Matrix.diagonal c := by
    ext i j
    rw [mat, LinearMap.toMatrix_apply, e.coe_toBasis, (hc j).apply_eq_smul,
      e.coe_toBasis_repr_apply, e.repr_apply_apply, inner_smul_right, e.inner_eq_ite,
      Matrix.diagonal_apply]
    by_cases hij : i = j <;> simp [hij]
  have diagA : mat e T.adjoint = Matrix.diagonal (star c) := by
    rw [adjoint_mat, diag, Matrix.diagonal_conjTranspose]
  apply (LinearMap.toMatrix e.toBasis e.toBasis).injective
  rw [LinearMap.toMatrix_mul, LinearMap.toMatrix_mul]
  change mat e T.adjoint * mat e T = mat e T * mat e T.adjoint
  rw [diag, diagA, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  exact congrArg _ (funext fun i => mul_comm _ _)

/-- Step 4, self-adjoint operators: both products are `T²`. -/
lemma selfAdjoint (T : Module.End ℂ V) (h : T.adjoint = T) : IsNormal T := by
  rw [IsNormal, h]

/-- Step 4, operators with `T* T = 1`: `T` is injective, so it is invertible, and `T* = T⁻¹`. -/
lemma isometry (T : Module.End ℂ V) (h : T.adjoint * T = 1) :
    T * T.adjoint = 1 ∧ IsNormal T := by
  have inj : Function.Injective T := fun x y hxy => by
    have := congrArg T.adjoint hxy
    rwa [← mul_apply_eq_comp, ← mul_apply_eq_comp, h] at this
  have surj : Function.Surjective T := LinearMap.injective_iff_surjective.mp inj
  have back : T * T.adjoint = 1 := by
    ext y
    obtain ⟨x, rfl⟩ := surj y
    rw [mul_apply_eq_comp, ← mul_apply_eq_comp T.adjoint, h]
    rfl
  exact ⟨back, h.trans back.symm⟩

/-- lin.spectral.normal.proof -/
theorem normal (hn : finrank ℂ V = n) (T : Module.End ℂ V) :
    (IsNormal T ↔ HasEigenbasis n T) ∧
    (HasEigenbasis n T ↔ TriangularIsDiagonal n T) ∧
    (TriangularIsDiagonal n T ↔ IsNormal T) ∧
    (T.adjoint = T → IsNormal T ∧ HasEigenbasis n T ∧ TriangularIsDiagonal n T) ∧
    (T.adjoint * T = 1 → IsNormal T ∧ HasEigenbasis n T ∧ TriangularIsDiagonal n T) := by
  have ac := step1 (n := n) T
  have cb := step2 hn T
  have ba := step3 (n := n) T
  have all (h : IsNormal T) : IsNormal T ∧ HasEigenbasis n T ∧ TriangularIsDiagonal n T :=
    ⟨h, cb (ac h), ac h⟩
  exact ⟨⟨cb ∘ ac, ba⟩, ⟨ac ∘ ba, cb⟩, ⟨ba ∘ cb, ac⟩,
    fun h => all (selfAdjoint T h), fun h => all (isometry T h).2⟩

end Arche.Lessons.First.L2Spectral.Normal
