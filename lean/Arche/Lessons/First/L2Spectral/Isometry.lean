import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Arche.Lessons.First.L2Nearest.Projection

/-! Operators that keep lengths, on a space of finite dimension over `ℝ` or `ℂ`.
The bracket `br` is linear in the first argument, as in the prose. -/

namespace Arche.Lessons.First.L2Spectral.Isometry
open Module Submodule
open Arche.Lessons.First.L2Nearest.Projection
variable {K V : Type*} [RCLike K] [NormedAddCommGroup V] [InnerProductSpace K V]

/-- Step 1: the inner product is a fixed combination of squares of lengths (polarisation), and `T`
does not change these lengths. -/
lemma inner_of_length (T : End K V) (h : ∀ v, ‖T v‖ = ‖v‖) (v w : V) :
    br K (T v) (T w) = br K v w := by
  unfold br
  rw [inner_eq_sum_norm_sq_div_four (𝕜 := K) (T w) (T v),
    inner_eq_sum_norm_sq_div_four (𝕜 := K) w v]
  simp only [← map_smul, ← map_add, ← map_sub, h]

/-- The defining equation of the adjoint in the bracket of the prose. -/
lemma br_adjoint [FiniteDimensional K V] (T : End K V) (v w : V) :
    br K (T v) w = br K v (LinearMap.adjoint T w) :=
  (LinearMap.adjoint_inner_left T v w).symm

/-- Step 2: `T*Tw - w` is orthogonal to every `v`. -/
lemma adjoint_of_inner [FiniteDimensional K V] (T : End K V)
    (h : ∀ v w, br K (T v) (T w) = br K v w) : LinearMap.adjoint T * T = 1 := by
  refine LinearMap.ext fun w => sub_eq_zero.mp (br_self (𝕜 := K) ?_)
  have key (v : V) : br K v (LinearMap.adjoint T (T w) - w) = 0 := by
    rw [br_sub_right, ← br_adjoint, h, sub_self]
  exact key _

lemma orthonormal {k : ℕ} {e : Fin k → V}
    (h : ∀ i j, br K (e i) (e j) = if i = j then 1 else 0) : Orthonormal K e :=
  orthonormal_iff_ite.mpr fun i j => by simpa only [br, eq_comm] using h j i

/-- Step 3: the images are orthonormal, hence independent, and there are enough of them. -/
lemma basis_of_adjoint [FiniteDimensional K V] (T : End K V) (h : LinearMap.adjoint T * T = 1)
    {k : ℕ} (e : Fin k → V) (he : IsOrthonormalBasis (𝕜 := K) ⊤ e) :
    IsOrthonormalBasis (𝕜 := K) ⊤ (T ∘ e) := by
  have pairs (i j) : br K ((T ∘ e) i) ((T ∘ e) j) = if i = j then 1 else 0 := by
    calc br K (T (e i)) (T (e j)) = br K (e i) ((LinearMap.adjoint T * T) (e j)) := br_adjoint ..
      _ = _ := by rw [h, one_apply_eq_self, he.pairs]
  refine ⟨pairs, ?_⟩
  have count : k = finrank K V := by
    simpa using (finrank_eq_card_basis
      (Basis.mk (orthonormal he.pairs).linearIndependent he.spans.ge)).symm
  exact (orthonormal pairs).linearIndependent.span_eq_top_of_card_eq_finrank' (by simpa using count)

/-- Step 4: by orthonormality the square of the length of `∑ x_i f_i` is `∑ |x_i|²`. -/
lemma length_of_combination {k : ℕ} {f : Fin k → V}
    (h : ∀ i j, br K (f i) (f j) = if i = j then 1 else 0) (x : Fin k → K) :
    ‖∑ i, x i • f i‖ ^ 2 = ∑ i, ‖x i‖ ^ 2 := by
  have h1 := (orthonormal h).inner_sum x x Finset.univ
  rw [inner_self_eq_norm_sq_to_K] at h1
  simp only [RCLike.conj_mul] at h1
  exact_mod_cast h1

/-- Step 4: lengths can be tested on one basis. -/
lemma length_of_basis (T : End K V) {k : ℕ} (e : Fin k → V)
    (he : IsOrthonormalBasis (𝕜 := K) ⊤ e) (hT : IsOrthonormalBasis (𝕜 := K) ⊤ (T ∘ e)) (v : V) :
    ‖T v‖ = ‖v‖ := by
  obtain ⟨x, rfl⟩ := (mem_span_range_iff_exists_fun K).mp (he.spans ▸ mem_top : v ∈ span K _)
  have h1 : T (∑ i, x i • e i) = ∑ i, x i • (T ∘ e) i := by simp
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), h1, length_of_combination hT.pairs,
    length_of_combination he.pairs]

/-- Step 5: `‖v‖ = ‖Tv‖ = |z| ‖v‖`. -/
lemma eigenvalue_abs (T : End K V) (h : ∀ v, ‖T v‖ = ‖v‖) {z : K} (hz : T.HasEigenvalue z) :
    ‖z‖ = 1 := by
  obtain ⟨v, hv, hv0⟩ := hz.exists_hasEigenvector
  have h1 := h v
  rw [End.mem_eigenspace_iff.mp hv, norm_smul] at h1
  exact mul_right_cancel₀ (norm_ne_zero_iff.mpr hv0) (h1.trans (one_mul _).symm)

/-- Step 5: `A*A = I` for the matrix `A` of `T` in an orthonormal basis, so `|det A|² = 1`. -/
lemma det_abs [FiniteDimensional K V] (T : End K V) (h : LinearMap.adjoint T * T = 1) :
    ‖LinearMap.det T‖ = 1 := by
  let b := stdOrthonormalBasis K V
  let A := LinearMap.toMatrix b.toBasis b.toBasis T
  have h1 : A.conjTranspose * A = 1 := by
    rw [← LinearMap.toMatrix_adjoint b b T, ← LinearMap.toMatrix_mul, h, LinearMap.toMatrix_one]
  have h2 : star A.det * A.det = 1 := by
    rw [← Matrix.det_conjTranspose, ← Matrix.det_mul, h1, Matrix.det_one]
  have h3 : ‖A.det‖ * ‖A.det‖ = 1 := by
    simpa using congrArg norm h2
  rw [← LinearMap.det_toMatrix b.toBasis T]
  exact (mul_self_eq_one_iff.mp h3).resolve_right fun h => by
    linarith [norm_nonneg A.det]

/-- lin.spectral.isometry.proof: the conditions (a) to (e) are equivalent, and they imply that all
eigenvalues and the determinant have absolute value `1`. An orthonormal basis of `V` is a list
`e₁, …, e_k` that is orthonormal and spans `V`. -/
theorem isometry [FiniteDimensional K V] (T : End K V) :
    List.TFAE [
      ∀ v, ‖T v‖ = ‖v‖,
      ∀ v w, br K (T v) (T w) = br K v w,
      LinearMap.adjoint T * T = 1,
      ∀ (k : ℕ) (e : Fin k → V), IsOrthonormalBasis (𝕜 := K) ⊤ e →
        IsOrthonormalBasis (𝕜 := K) ⊤ (T ∘ e),
      ∃ (k : ℕ) (e : Fin k → V), IsOrthonormalBasis (𝕜 := K) ⊤ e ∧
        IsOrthonormalBasis (𝕜 := K) ⊤ (T ∘ e)] ∧
    ((∀ v, ‖T v‖ = ‖v‖) → (∀ z, T.HasEigenvalue z → ‖z‖ = 1) ∧ ‖LinearMap.det T‖ = 1) := by
  constructor
  · tfae_have 1 → 2 := inner_of_length T
    tfae_have 2 → 3 := adjoint_of_inner T
    tfae_have 3 → 4 := fun h _ e he => basis_of_adjoint T h e he
    tfae_have 4 → 5 := fun h => by
      obtain ⟨e, he⟩ := exists_basis (𝕜 := K) (⊤ : Submodule K V)
      exact ⟨_, e, he, h _ e he⟩
    tfae_have 5 → 1 := fun ⟨_, e, he, hT⟩ => length_of_basis T e he hT
    tfae_finish
  · exact fun h => ⟨fun _ => eigenvalue_abs T h,
      det_abs T (adjoint_of_inner T (inner_of_length T h))⟩

end Arche.Lessons.First.L2Spectral.Isometry
